import Project.RustHashMap.AllocatorContracts
import Project.RustHashMap.AlignPow2
import Project.RustHashMap.ImportProofs

/-!
# Proof of the hash map bump allocator

This module proves local `func55` (absolute index 58) against
`Func55SpecPow2`, which is `Func55Spec` without the alignment disjunct.
The body is the same compiled code as the mergesort allocator, so the proof
is a port of `Project.Mergesort.Func5Proof` with the hash map constants.
It covers the successful bump allocation result and the exact `talos.oom`
outcome when an arithmetic check or `memory.grow` fails.

`Project.RustHashMap.AlignPow2` carries the two arithmetic steps that were
per alignment before: `classifyBump_success_pow2` and `negOne_add_pred`.
The compiled allocator always served every power of two; the restriction
was in this proof.  `func55_correct : Func55Spec` stays as a corollary, so
no caller changes.
-/

namespace Project.RustHashMap.Func55Proof

open Wasm
open Iris Iris.ProgramLogic Language.Notation Std
open Wasm.SepLogic Wasm.SmallStep
open Project.RustHashMap.Contracts
open Project.RustHashMap.Allocator Project.RustHashMap.AllocatorContracts
open Project.RustHashMap.AlignPow2
open scoped Wasm.SmallStep.Outcome

-- Unfold the definitionally equal generic/outcome Iris instances when matching WPs.
set_option backward.isDefEq.respectTransparency false

private theorem func55_index :
    Project.RustHashMap.«module».funcs[55]? =
      some Project.RustHashMap.func55Def := by rfl

private abbrev func55ArithmeticPrefix : Program :=
  [.localGet 1, .const 0xFFFFFFFF, .add, .localTee 2,
    .const 0, .load32 allocatorCursor, .localTee 3,
    .const heapBase, .localGet 3, .select, .add, .localTee 3,
    .localGet 2, .ltU, .br_if 0,
    .localGet 3, .const 0, .localGet 1, .sub, .and, .localTee 2,
    .localGet 0, .add, .localTee 1,
    .localGet 2, .ltU, .br_if 0,
    .localGet 1, .const 0, .ltS, .br_if 0]

private abbrev func55GrowthTail : Program :=
  [.localGet 1, .const 65535, .add, .const 16, .shrU,
    .localTee 3, .memorySize, .localTee 0, .leU, .br_if 1,
    .localGet 3, .localGet 0, .sub, .memoryGrow,
    .const 0xFFFFFFFF, .ne, .br_if 1]

private abbrev func55InnerBody : Program :=
  func55ArithmeticPrefix ++ func55GrowthTail

private abbrev func55OuterBody : Program :=
  [.block 0 0 func55InnerBody, .call 59, .unreachable]

private abbrev func55CommitTail : Program :=
  [.const 0, .localGet 1, .store32 1049496, .localGet 2]

private abbrev func55Locals
    (first finish base requiredPages : UInt32)
    (values : List Value := []) : Locals :=
  { params := [.i32 first, .i32 finish]
    locals := [.i32 base, .i32 requiredPages]
    values := values }

/-- Commit a physically claimed range and return the fresh block unchanged. -/
private theorem twp_func55_commit_and_return
    [WasmSmallStepGS hlc Universal.State]
    (currentPages finish base requiredPages storedCursor : UInt32)
    (layout : AllocLayout) (heapId : GName)
    (bytes : List UInt8) (frontier ownedPages : Nat)
    (history : AllocationHistory)
    (input output : List UInt8) (raised : Bool)
    (callerLocals : Locals) (stack : List Value)
    (code : Program) (arity : Nat) (remainder : List Value)
    (controls : List ControlFrame) (calls : List CallFrame)
    (s : Stuckness) (E : CoPset)
    (Φ : ObservableOutcome → HeapIProp)
    (hfrontierLow : heapBase.toNat ≤ frontier)
    (hwf : HistoryWellFormed frontier history)
    (hvalid : layout.Valid)
    (hclassify : classifyBump frontier layout = .success base finish)
    (hbytesLength : bytes.length = layout.size)
    (hphysical : finish.toNat ≤ ownedPages * 65536) :
    iprop(
      RuntimeContext ∗
      pointsTo_u32 0 allocatorCursor storedCursor ∗
      heapFrontierOwn finish.toNat ∗
      AllocMetaAuth heapId history ∗
      RetiredBytes heapId history ∗
      memoryPagesOwn ownedPages ∗
      Slices.ByteSlice 0 base bytes ∗
      Streams input output raised ∗
      (∀ resultBytes : List UInt8,
        RuntimeContext -∗
        BumpHeap heapId finish finish.toNat (history.allocate base layout) -∗
        LiveBlock heapId history.nextId base layout resultBytes -∗
        Streams input output raised -∗
        ResumeWP [.i32 base] callerLocals stack code arity remainder controls
          calls s E Φ)) ⊢
      WP (.running
        ⟨func55Locals currentPages finish base requiredPages [.i32 0],
          [.localGet 1, .store32 1049496, .localGet 2],
          1, [], [],
          { locals := { callerLocals with values := stack }
            continuation := code
            resultArity := arity
            callerRemainder := remainder
            control := controls
            returningInstance := ⟨0⟩ } :: calls⟩ : Expr Universal.State)
        @ s; E [{ Φ }] := by
  iintro ⟨Hruntime, Hcursor, Hfrontier, Hauth, Hretired, Hpages, Hbytes,
    Hstreams, Hcont⟩
  wasm_twp_pures [twp_localGet]
  ihave HcursorAt : pointsTo_u32 0 ((0 : UInt32) + 1049496)
      storedCursor $$ [Hcursor]
  · irw_exact [show (0 : UInt32) + 1049496 = allocatorCursor by decide] with Hcursor
  wasm_twp_bind twp_store32 (address := 0) (offset := 1049496) (value := finish)
      storedCursor (by decide) (by decide) (by decide) (by decide) with HcursorAt => Hcursor
  ihave Hcursor' : pointsTo_u32 0 allocatorCursor finish $$ [Hcursor]
  · irw_exact [← show (0 : UInt32) + 1049496 = allocatorCursor by decide] with Hcursor
  imod BumpHeap_commit_pow2 heapId frontier history base finish layout bytes
      ownedPages hfrontierLow hwf hvalid hclassify hbytesLength
      hphysical $$ [Hcursor' Hfrontier Hauth Hretired Hpages Hbytes] with
      ⟨Hbump, Hblock⟩
  · iframe
  wasm_twp_pures [twp_localGet]
  iopen_map_runtime Hruntime with ⟨Hmodule, Henv⟩
  wasm_twp_rebind twp_returnFromCallFallthrough with Hmodule
  simp only [List.take_succ_cons, List.take_zero, List.cons_append,
    List.nil_append]
  ispecialize Hcont $$ %bytes
  isimp only [RuntimeContext, ResumeWP, resumeExpr, List.cons_append,
    List.nil_append] at Hcont
  iapply Hcont $$ [Hmodule Henv] Hbump Hblock Hstreams
  · isplitl_exact Hmodule
    · iexact Henv

/-- Claim the checked physical range, then commit and return it. -/
private theorem twp_func55_claim_commit_and_return
    [WasmSmallStepGS hlc Universal.State]
    (currentPages finish base requiredPages storedCursor : UInt32)
    (layout : AllocLayout) (heapId : GName)
    (frontier ownedPages : Nat) (history : AllocationHistory)
    (input output : List UInt8) (raised : Bool)
    (callerLocals : Locals) (stack : List Value)
    (code : Program) (arity : Nat) (remainder : List Value)
    (controls : List ControlFrame) (calls : List CallFrame)
    (s : Stuckness) (E : CoPset)
    (Φ : ObservableOutcome → HeapIProp)
    (hfrontierLow : heapBase.toNat ≤ frontier)
    (hwf : HistoryWellFormed frontier history)
    (hvalid : layout.Valid)
    (hclassify : classifyBump frontier layout = .success base finish)
    (hbaseFresh : frontier ≤ base.toNat)
    (hallocWord : base.toNat + layout.size < UInt32.size)
    (hfinishExact : finish.toNat = base.toNat + layout.size)
    (hphysical : finish.toNat ≤ ownedPages * 65536) :
    iprop(
      RuntimeContext ∗
      pointsTo_u32 0 allocatorCursor storedCursor ∗
      heapFrontierOwn frontier ∗
      AllocMetaAuth heapId history ∗
      RetiredBytes heapId history ∗
      memoryPagesOwn ownedPages ∗
      Streams input output raised ∗
      (∀ resultBytes : List UInt8,
        RuntimeContext -∗
        BumpHeap heapId finish finish.toNat (history.allocate base layout) -∗
        LiveBlock heapId history.nextId base layout resultBytes -∗
        Streams input output raised -∗
        ResumeWP [.i32 base] callerLocals stack code arity remainder controls
          calls s E Φ)) ⊢
      WP (.running
        ⟨func55Locals currentPages finish base requiredPages,
          func55CommitTail, 1, [], [],
          { locals := { callerLocals with values := stack }
            continuation := code
            resultArity := arity
            callerRemainder := remainder
            control := controls
            returningInstance := ⟨0⟩ } :: calls⟩ : Expr Universal.State)
        @ s; E [{ Φ }] := by
  iintro ⟨Hruntime, Hcursor, Hfrontier, Hauth, Hretired, Hpages, Hstreams,
    Hcont⟩
  have hphysicalBase : base.toNat + layout.size ≤ ownedPages * 65536 := by
    simpa only [← hfinishExact] using hphysical
  ihave HclaimFrame : iprop(
      RuntimeContext ∗ pointsTo_u32 0 allocatorCursor storedCursor ∗
      AllocMetaAuth heapId history ∗ RetiredBytes heapId history ∗
      Streams input output raised ∗
      (∀ resultBytes : List UInt8,
        RuntimeContext -∗
        BumpHeap heapId finish finish.toNat (history.allocate base layout) -∗
        LiveBlock heapId history.nextId base layout resultBytes -∗
        Streams input output raised -∗
        ResumeWP [.i32 base] callerLocals stack code arity remainder controls
          calls s E Φ)) $$ [Hruntime Hcursor Hauth Hretired Hstreams Hcont]
  · iframe
  iapply Project.RustHashMap.Allocator.twp_const_alloc_freshRange_owned
      frontier ownedPages base layout.size hbaseFresh hphysicalBase hallocWord
      $$ HclaimFrame Hfrontier Hpages
  iintro %bytes %hbytes Hfrontier Hpages Hbytes HclaimFrame
  icases HclaimFrame with
    ⟨Hruntime, Hcursor, Hauth, Hretired, Hstreams, Hcont⟩
  ihave Hfrontier' : heapFrontierOwn finish.toNat $$ [Hfrontier]
  · irw_exact [hfinishExact] with Hfrontier
  iapply twp_func55_commit_and_return currentPages finish base requiredPages
      storedCursor layout heapId bytes frontier ownedPages history input output
      raised callerLocals stack code arity remainder controls calls s E Φ
      hfrontierLow hwf hvalid hclassify hbytes hphysical
  iframe Hruntime Hcursor Hfrontier' Hauth Hretired Hpages Hbytes Hstreams Hcont

/-- Delegate the generated failure tail to the proved `talos.oom` shim. -/
private theorem twp_func55_oom
    [WasmSmallStepGS hlc Universal.State]
    (first finish base requiredPages : UInt32)
    (heapId : GName) (storedCursor : UInt32) (frontier : Nat)
    (history : AllocationHistory)
    (input output : List UInt8) (raised : Bool)
    (callerLocals : Locals) (stack : List Value)
    (code : Program) (arity : Nat) (remainder : List Value)
    (functionControls controls : List ControlFrame) (calls : List CallFrame)
    (s : Stuckness) (E : CoPset)
    (Φ : ObservableOutcome → HeapIProp) :
    iprop(
      RuntimeContext ∗
      BumpHeap heapId storedCursor frontier history ∗
      Streams input output raised ∗
      (BumpHeap heapId storedCursor frontier history -∗
        Streams input output true -∗
        Φ (.trapped (.host OOM.trapMessage)))) ⊢
      WP (.running
        ⟨func55Locals first finish base requiredPages,
          [.call 59, .unreachable], 1, [], functionControls,
          { locals := { callerLocals with values := stack }
            continuation := code
            resultArity := arity
            callerRemainder := remainder
            control := controls
            returningInstance := ⟨0⟩ } :: calls⟩ : Expr Universal.State)
        @ s; E [{ Φ }] := by
  iintro ⟨Hruntime, Hbump, Hstreams, Hcont⟩
  have Hoom := Project.RustHashMap.ImportProofs.func56_correct (hlc := hlc)
      (input := input) (output := output) (raised := raised)
      (callerLocals := func55Locals first finish base requiredPages)
      (stack := []) (code := [.unreachable]) (arity := 1)
      (remainder := []) (controls := functionControls)
      (calls :=
        { locals := { callerLocals with values := stack }
          continuation := code
          resultArity := arity
          callerRemainder := remainder
          control := controls
          returningInstance := ⟨0⟩ } :: calls)
      (s := s) (E := E) (Φ := Φ)
  unfold Func56Spec CallContract callExpr at Hoom
  simp only [List.nil_append] at Hoom ⊢
  iapply_splitl_exact Hoom with Hruntime
  iframe; iintro Hstreams
  iapply Hcont $$ Hbump Hstreams

theorem func55_correct_pow2 [WasmSmallStepGS hlc Universal.State] [WasmMemoryPagesLegacy Universal.State] :
    Func55SpecPow2 (hlc := hlc) := by
  unfold Func55SpecPow2 CallContract callExpr
  intro size alignment layout heapId storedCursor frontier history input output
    raised callerLocals stack code arity remainder controls calls s E Φ
  iintro ⟨Hruntime, Hbump, Hstreams, %hlayout, Hcont⟩
  iopen_map_runtime Hruntime with ⟨Hmodule, Henv⟩
  simp only [List.cons_append, List.nil_append]
  wasm_twp_rebind Wasm.SmallStep.twp_call Project.RustHashMap.«module» 58
      Project.RustHashMap.func55Def (by decide) func55_index with Hmodule
  simp [Project.RustHashMap.func55Def, Project.RustHashMap.func55,
    Function.toLocals, Function.numParams]
  have hvalid : layout.Valid := hlayout.2
  have halignmentLe : layout.alignment ≤ 2147483648 := hvalid.2.2.2.1
  have halignmentPos : 0 < layout.alignment := hvalid.2.1
  have hsizeNat : size.toNat = layout.size := hlayout.1.1
  have halignmentNat : alignment.toNat = layout.alignment := hlayout.1.2
  have halignmentWord : alignment = UInt32.ofNat layout.alignment :=
    UInt32.toNat_inj.mp <| by
      simpa only [UInt32.toNat_ofNat_of_lt' hvalid.2.2.2.2.2.2] using halignmentNat
  have hpadSmall : layout.alignment - 1 ≤ 2147483647 := by omega
  isimp only [BumpHeap] at Hbump
  icases Hbump with ⟨Hcursor, Hfrontier, Hauth, Hretired, Hheap⟩
  icases Hheap with ⟨%ownedPages, #Hpages, %hheap⟩
  rcases hheap with
    ⟨hfrontierLow, hfrontierSigned, hcursorZero, hcursorNat, hwf,
      hfrontierPhysical⟩
  have hfrontierWord :
      (if storedCursor ≠ 0 then storedCursor else heapBase) =
        UInt32.ofNat frontier := by
    split
    · rename_i hnonzero
      apply UInt32.toNat_inj.mp
      rw [hcursorNat hnonzero,
        UInt32.toNat_ofNat_of_lt' (by
          norm_num [UInt32.size] at hfrontierSigned ⊢; omega)]
    · rename_i hzero
      simp only [ne_eq, Decidable.not_not] at hzero
      have hfrontierEq := (hcursorZero.mp hzero).2
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat_of_lt' (by
        norm_num [UInt32.size] at hfrontierSigned ⊢; omega)]
      exact hfrontierEq.symm
  have hsumBound :
      frontier + (layout.alignment - 1) < UInt32.size := by
    norm_num [UInt32.size] at hfrontierSigned ⊢; omega
  have hpadWord :
      (0xFFFFFFFF : UInt32) + alignment =
        UInt32.ofNat (layout.alignment - 1) :=
    negOne_add_pred alignment layout.alignment halignmentNat halignmentPos
      halignmentLe
  have hsumWord :
      UInt32.ofNat frontier + UInt32.ofNat (layout.alignment - 1) =
        UInt32.ofNat (frontier + (layout.alignment - 1)) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by
        norm_num [UInt32.size] at hfrontierSigned ⊢; omega),
      UInt32.toNat_ofNat_of_lt' (by
        exact Nat.lt_of_le_of_lt hpadSmall (by decide)),
      UInt32.toNat_ofNat_of_lt' hsumBound,
      Nat.mod_eq_of_lt hsumBound]
  wasm_twp_pures [twp_block twp_block twp_localGet twp_const twp_add] rewriting [hpadWord]
  wasm_twp_localTee [List.length]
  wasm_twp_pures [twp_const]
  ihave HcursorAt : pointsTo_u32 0 ((0 : UInt32) + 1049496)
      storedCursor $$ [Hcursor]
  · irw_exact [show (0 : UInt32) + 1049496 = allocatorCursor by decide] with Hcursor
  wasm_twp_bind twp_load32 (address := 0) (offset := 1049496) storedCursor
      (by decide) (by decide) (by decide) (by decide) with HcursorAt => Hcursor
  wasm_twp_localTee [List.length]
  wasm_twp_pures [twp_const twp_localGet]
  iapply twp_select
      (selected := .i32 (UInt32.ofNat frontier)) (by
        split
        · rename_i hnonzero
          rw [ite_eq_left hnonzero] at hfrontierWord
          simpa only [ite_eq_left hnonzero] using
            congrArg Value.i32 hfrontierWord.symm
        · rename_i hzero
          rw [ite_eq_right hzero] at hfrontierWord
          simpa only [ite_eq_right hzero, heapBase] using
            congrArg Value.i32 hfrontierWord.symm)
  wasm_twp_pures [twp_add] rewriting [hsumWord]
  wasm_twp_localTee [List.length]
  wasm_twp_pures [twp_localGet]
  have hsumNotLt :
      ¬ UInt32.ofNat (frontier + (layout.alignment - 1)) <
        UInt32.ofNat (layout.alignment - 1) := by
    rw [UInt32.not_lt, UInt32.le_iff_toNat_le_toNat,
      UInt32.toNat_ofNat_of_lt' hsumBound,
      UInt32.toNat_ofNat_of_lt' (by
        exact Nat.lt_of_le_of_lt hpadSmall (by decide))]
    omega
  iapply twp_ltU (result := 0) (by rw [ite_eq_right hsumNotLt])
  wasm_twp_pures [twp_brIfZero]
  let base : UInt32 :=
    UInt32.ofNat (frontier + (layout.alignment - 1)) &&&
      (0 - UInt32.ofNat layout.alignment)
  let finishNat := base.toNat + layout.size
  let finish : UInt32 := UInt32.ofNat finishNat
  have hbaseBound :
      base.toNat ≤ frontier + (layout.alignment - 1) := by
    dsimp only [base]
    simpa only [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hsumBound] using Nat.and_le_left
  have hfinishWordBound : finishNat < UInt32.size := by
    dsimp only [finishNat]
    have hsizeBound := hvalid.2.2.2.2.1
    norm_num [UInt32.size] at hfrontierSigned hsizeBound ⊢; omega
  have hfinishWord : base + size = finish := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, hsizeNat, Nat.mod_eq_of_lt hfinishWordBound]
    exact (UInt32.toNat_ofNat_of_lt' hfinishWordBound).symm
  have hfinishWord' : size + base = finish := by simpa only [UInt32.add_comm] using hfinishWord
  have hbaseRaw :
      UInt32.ofNat (frontier + (layout.alignment - 1)) &&&
          (0 - alignment) = base := by
    rw [halignmentWord]
  have hfinishRaw :
      size +
          (UInt32.ofNat (frontier + (layout.alignment - 1)) &&&
            (0 - alignment)) = finish := by simpa only [hbaseRaw] using hfinishWord'
  have hbaseLeFinish : base ≤ finish := by
    rw [UInt32.le_iff_toNat_le_toNat,
      UInt32.toNat_ofNat_of_lt' hfinishWordBound]
    dsimp only [finishNat]; omega
  have hfinishNatEq : finish.toNat = finishNat :=
    UInt32.toNat_ofNat_of_lt' hfinishWordBound
  have hfinishWordBoundNumeric : finishNat < 4294967296 := by
    simpa [UInt32.size] using hfinishWordBound
  ihave HcursorAlloc : pointsTo_u32 0 allocatorCursor storedCursor $$ [Hcursor]
  · irw_exact [← show (0 : UInt32) + 1049496 = allocatorCursor by decide] with Hcursor
  wasm_twp_pures [twp_localGet twp_const twp_localGet twp_sub twp_and] rewriting [hbaseRaw]
  wasm_twp_localTee [List.length]
  wasm_twp_pures [twp_localGet twp_add] rewriting [hfinishWord']
  wasm_twp_localTee [List.set]
  wasm_twp_pures [twp_localGet]
  iapply twp_ltU (result := 0) (by
    rw [ite_eq_right (UInt32.not_lt.mpr hbaseLeFinish)])
  wasm_twp_pures [twp_brIfZero twp_localGet twp_const]
  by_cases hfinishFails : ¬ finishNat < 2147483648
  · have hfinishHigh : 2147483648 ≤ finishNat := by omega
    have hfinishNegative : finish.toInt32 < (0 : UInt32).toInt32 := by
      simp only [UInt32.toInt32, LT.lt, Int32.lt, Int32.toBitVec]
      rw [BitVec.slt_iff_toInt_lt]
      simp only [BitVec.toInt, Nat.reducePow]
      change (if 2 * finish.toNat < 4294967296 then
        (finish.toNat : Int) else (finish.toNat : Int) - 4294967296) < 0
      omega
    iapply twp_ltS (result := 1) (by rw [ite_eq_left hfinishNegative])
    iapply twp_brIf (by decide) (by rfl)
    simp only [List.take_zero, List.nil_append]
    simp [ValueType.zero]
    rw [hsumWord]
    have hclassify : classifyBump frontier layout = .oom := by
      unfold classifyBump
      rw [dite_eq_left hsumBound]
      simp only
      rw [ite_eq_right]
      intro hsuccess
      exact hfinishFails hsuccess.2
    isimp only [AllocContinuation, hclassify] at Hcont
    ihave Hbump : BumpHeap heapId storedCursor frontier history $$
        [HcursorAlloc Hfrontier Hauth Hretired Hpages]
    · unfold BumpHeap
      iframe HcursorAlloc Hfrontier Hauth Hretired
      iexists ownedPages
      iframe Hpages
      ipureexact ⟨hfrontierLow, hfrontierSigned, hcursorZero, hcursorNat, hwf,
        hfrontierPhysical⟩
    iclose_map_runtime Hruntime with Hmodule Henv
    have Hfailure := twp_func55_oom size finish base
        (UInt32.ofNat (frontier + (layout.alignment - 1))) heapId storedCursor
        frontier history input output raised callerLocals stack code arity
        remainder
        [{ kind := .block
           paramArity := 0
           resultArity := 0
           body := func55OuterBody
           continuation := func55CommitTail
           belowStack := [] }]
        controls calls s E Φ
    simp only [func55Locals, func55OuterBody, func55InnerBody,
      func55ArithmeticPrefix, func55GrowthTail, func55CommitTail,
      allocatorCursor, heapBase, List.cons_append, List.nil_append] at Hfailure
    iapply_frame Hfailure using [Hruntime Hbump Hstreams Hcont]
  · have hfinishSigned : finishNat < 2147483648 := by omega
    have hfinishNonnegative : ¬ finish.toInt32 < (0 : UInt32).toInt32 := by
      simp only [UInt32.toInt32, LT.lt, Int32.lt, Int32.toBitVec]
      rw [BitVec.slt_iff_toInt_lt]
      simp only [BitVec.toInt, Nat.reducePow]
      change ¬ (if 2 * finish.toNat < 4294967296 then
        (finish.toNat : Int) else (finish.toNat : Int) - 4294967296) < 0
      omega
    iapply twp_ltS (result := 0) (by rw [ite_eq_right hfinishNonnegative])
    wasm_twp_pures [twp_brIfZero]
    have hclassify :
        classifyBump frontier layout = .success base finish := by
      unfold classifyBump
      rw [dite_eq_left hsumBound]
      simp only
      rw [ite_eq_left ⟨hfinishWordBound, hfinishSigned⟩]
    isimp only [AllocContinuation, hclassify] at Hcont
    wasm_twp_pures [twp_localGet twp_const twp_add]
    rw [UInt32.add_comm (65535 : UInt32) finish]
    wasm_twp_pures [twp_const twp_shrU] rewriting [show (16 : UInt32) % 32 = 16 by decide]
    rw [show (finish + 65535) >>> (16 : UInt32) =
      allocatorRequiredPages finish by rfl]
    wasm_twp_localTee [List.length]
    have hfinishSignedWord : finish.toNat < 2147483648 := by
      simpa only [hfinishNatEq] using hfinishSigned
    have hrequiredCovers :=
      allocatorRequiredPages_covers finish hfinishSignedWord
    rcases classifyBump_success_pow2 frontier layout base finish
        hfrontierLow hvalid hclassify with
      ⟨hbaseFresh, hbaseNonzero, hbaseAligned, hallocWord, hallocSigned,
        hfinishExact, hmeta⟩
    ihave HsizeFrame : iprop(
        hostEnvOwn 0 (Universal.envFor Project.RustHashMap.«module») ∗
        pointsTo_u32 0 allocatorCursor storedCursor ∗
        heapFrontierOwn frontier ∗ AllocMetaAuth heapId history ∗
        RetiredBytes heapId history ∗ memoryPagesOwn ownedPages ∗
        Streams input output raised ∗
        ((∀ resultBytes : List UInt8,
            RuntimeContext -∗
            BumpHeap heapId finish finish.toNat
              (history.allocate base layout) -∗
            LiveBlock heapId history.nextId base layout resultBytes -∗
            Streams input output raised -∗
            ResumeWP [.i32 base] callerLocals stack code arity remainder
              controls calls s E Φ) ∧
          (BumpHeap heapId storedCursor frontier history -∗
            Streams input output true -∗
            Φ (.trapped (.host OOM.trapMessage))))) $$
        [Henv HcursorAlloc Hfrontier Hauth Hretired Hpages Hstreams Hcont]
    · iframe
      iexact Hpages
    iapply twp_memorySize_tracked Project.RustHashMap.«module» ⟨0⟩
        $$ HsizeFrame Hmodule
    iintro %pages HsizeFrame Hmodule Hmeasured
    icases HsizeFrame with
      ⟨Henv, Hcursor, Hfrontier, Hauth, Hretired, Hpages, Hstreams, Hcont⟩
    simp only [show Project.RustHashMap.«module».memIs64 = false by rfl,
      sizeValue, Bool.false_eq_true, ↓reduceIte]
    wasm_twp_pures [twp_localTee]
    simp
    by_cases hfits : allocatorRequiredPages finish ≤ pages.toUInt32
    · iapply twp_leU (result := 1) (by rw [ite_eq_left hfits])
      iapply twp_brIf (by decide) (by rfl)
      simp only [List.take_zero, List.nil_append]
      have hpagesWord : pages.toUInt32.toNat ≤ pages := by
        unfold Nat.toUInt32 UInt32.toNat UInt32.ofNat
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
      have hphysical : finish.toNat ≤ pages * 65536 :=
        _root_.le_trans hrequiredCovers (Nat.mul_le_mul_right 65536
          (_root_.le_trans
            (UInt32.le_iff_toNat_le_toNat.mp hfits) hpagesWord))
      ihave Hnormal := BI.and_elim_l $$ Hcont
      iclose_map_runtime Hruntime with Hmodule Henv
      iapply twp_func55_claim_commit_and_return pages.toUInt32 finish base
          (allocatorRequiredPages finish) storedCursor layout heapId frontier
          pages history input output raised callerLocals stack code arity
          remainder controls calls s E Φ hfrontierLow hwf hvalid
          hclassify hbaseFresh hallocWord hfinishExact hphysical
      iframe Hruntime Hcursor Hfrontier Hauth Hretired Hmeasured Hstreams Hnormal
    · iapply twp_leU (result := 0) (by rw [ite_eq_right hfits])
      wasm_twp_pures [twp_brIfZero twp_localGet twp_localGet twp_sub]
      let delta := allocatorRequiredPages finish - pages.toUInt32
      ihave HgrowFrame : iprop(
          hostEnvOwn 0 (Universal.envFor Project.RustHashMap.«module») ∗
          pointsTo_u32 0 allocatorCursor storedCursor ∗
          heapFrontierOwn frontier ∗ AllocMetaAuth heapId history ∗
          RetiredBytes heapId history ∗ memoryPagesOwn ownedPages ∗
          Streams input output raised ∗
          ((∀ resultBytes : List UInt8,
              RuntimeContext -∗
              BumpHeap heapId finish finish.toNat
                (history.allocate base layout) -∗
              LiveBlock heapId history.nextId base layout resultBytes -∗
              Streams input output raised -∗
              ResumeWP [.i32 base] callerLocals stack code arity remainder
                controls calls s E Φ) ∧
            (BumpHeap heapId storedCursor frontier history -∗
              Streams input output true -∗
              Φ (.trapped (.host OOM.trapMessage))))) $$
          [Henv Hcursor Hfrontier Hauth Hretired Hpages Hstreams Hcont]
      · iframe
      iapply twp_memoryGrow_tracked Project.RustHashMap.«module» ⟨0⟩ pages
          (fun actualPages hmeasured => by
            iintro HgrowFrame Hmodule HMeasured
            icases HgrowFrame with
              ⟨Henv, Hcursor, Hfrontier, Hauth, Hretired, HoldPages,
                Hstreams, Hcont⟩
            wasm_twp_pures [twp_const]
            iapply twp_ne (result := 0) (by simp)
            wasm_twp_pures [twp_brIfZero twp_exitControl] using [List.take_zero, List.nil_append]
            ihave Hbump : BumpHeap heapId storedCursor frontier history $$
                [Hcursor Hfrontier Hauth Hretired HoldPages]
            · unfold BumpHeap
              iframe_pureexact ⟨hfrontierLow, hfrontierSigned, hcursorZero, hcursorNat,
                hwf, hfrontierPhysical⟩
            iclose_map_runtime Hruntime with Hmodule Henv
            ihave Hoom := BI.and_elim_r $$ Hcont
            have Hfailure := twp_func55_oom pages.toUInt32 finish base
                (allocatorRequiredPages finish) heapId storedCursor frontier
                history input output raised callerLocals stack code arity
                remainder
                [{ kind := .block
                   paramArity := 0
                   resultArity := 0
                   body := func55OuterBody
                   continuation := func55CommitTail
                   belowStack := [] }]
                controls calls s E Φ
            simp only [func55Locals, func55OuterBody, func55InnerBody,
              func55ArithmeticPrefix, func55GrowthTail, func55CommitTail,
              allocatorCursor, heapBase, Nat.toUInt32, List.cons_append,
              List.nil_append] at Hfailure
            iapply_frame Hfailure using [Hruntime Hbump Hstreams Hoom])
          (fun oldPages previousPages newPages hfacts hmeasured => by
            iintro HgrowFrame Hmodule HMeasured HnewPages
            icases HgrowFrame with
              ⟨Henv, Hcursor, Hfrontier, Hauth, Hretired, HoldPages,
                Hstreams, Hcont⟩
            wasm_twp_pures [twp_const]
            by_cases hsentinel : previousPages.toUInt32 =
                (0xFFFFFFFF : UInt32)
            · iapply twp_ne (result := 0) (by simp [hsentinel])
              wasm_twp_pures [twp_brIfZero twp_exitControl] using [List.take_zero, List.nil_append]
              ihave Hbump : BumpHeap heapId storedCursor frontier history $$
                  [Hcursor Hfrontier Hauth Hretired HoldPages]
              · unfold BumpHeap
                iframe_pureexact ⟨hfrontierLow, hfrontierSigned, hcursorZero, hcursorNat,
                  hwf, hfrontierPhysical⟩
              iclose_map_runtime Hruntime with Hmodule Henv
              ihave Hoom := BI.and_elim_r $$ Hcont
              have Hfailure := twp_func55_oom pages.toUInt32 finish base
                  (allocatorRequiredPages finish) heapId storedCursor frontier
                  history input output raised callerLocals stack code arity
                  remainder
                  [{ kind := .block
                     paramArity := 0
                     resultArity := 0
                     body := func55OuterBody
                     continuation := func55CommitTail
                     belowStack := [] }]
                  controls calls s E Φ
              simp only [func55Locals, func55OuterBody, func55InnerBody,
                func55ArithmeticPrefix, func55GrowthTail, func55CommitTail,
                allocatorCursor, heapBase, Nat.toUInt32, List.cons_append,
                List.nil_append] at Hfailure
              iapply_frame Hfailure using [Hruntime Hbump Hstreams Hoom]
            · iapply twp_ne (result := 1) (by simp [hsentinel])
              iapply twp_brIf (by decide) (by rfl)
              simp only [List.take_zero, List.nil_append]
              have hphysical : finish.toNat ≤ newPages * 65536 := by
                by_cases hpagesLow : pages < UInt32.size
                · have hpagesWord : pages.toUInt32.toNat = pages := by
                    unfold Nat.toUInt32
                    exact UInt32.toNat_ofNat_of_lt' hpagesLow
                  have hpagesLtRequired :
                      pages < (allocatorRequiredPages finish).toNat := by
                    rw [← hpagesWord]; exact UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp hfits)
                  have hdeltaNat : delta.toNat =
                      (allocatorRequiredPages finish).toNat - pages := by
                    dsimp only [delta]
                    rw [UInt32.toNat_sub_of_le]
                    · rw [hpagesWord]
                    · rw [UInt32.le_iff_toNat_le_toNat, hpagesWord]; omega
                  have hrequiredLeNew :
                      (allocatorRequiredPages finish).toNat ≤ newPages := by
                    rw [hfacts.2, hdeltaNat]; omega
                  exact hrequiredCovers.trans
                    (Nat.mul_le_mul_right 65536 hrequiredLeNew)
                · have hpagesHigh : UInt32.size ≤ pages := by omega
                  have hfinishLeNew : finish.toNat ≤ newPages := by
                    rw [hfacts.2]
                    norm_num [UInt32.size] at hpagesHigh; omega
                  exact hfinishLeNew.trans (by omega)
              ihave Hnormal := BI.and_elim_l $$ Hcont
              iclose_map_runtime Hruntime with Hmodule Henv
              iapply twp_func55_claim_commit_and_return pages.toUInt32 finish
                  base (allocatorRequiredPages finish) storedCursor layout
                  heapId frontier newPages history input output raised
                  callerLocals stack code arity remainder controls calls s E Φ
                  hfrontierLow hwf hvalid hclassify hbaseFresh
                  hallocWord hfinishExact hphysical
              iframe Hruntime Hcursor Hfrontier Hauth Hretired HnewPages
                Hstreams Hnormal)
          $$ HgrowFrame Hmodule Hmeasured

/-- `Func55Spec` is `Func55SpecPow2` with one more hypothesis, so the
alignment disjunct drops out.  Every caller of `func55_correct` keeps
working. -/
theorem func55_correct [WasmSmallStepGS hlc Universal.State] [WasmMemoryPagesLegacy Universal.State] :
    Func55Spec (hlc := hlc) := by
  unfold Func55Spec CallContract callExpr
  intro size alignment layout heapId storedCursor frontier history input output
    raised callerLocals stack code arity remainder controls calls s E Φ
  have Hpow2 := func55_correct_pow2 (hlc := hlc) size alignment layout heapId
    storedCursor frontier history input output raised
    (callerLocals := callerLocals) (stack := stack) (code := code)
    (arity := arity) (remainder := remainder) (controls := controls)
    (calls := calls) (s := s) (E := E) (Φ := Φ)
  unfold Func55SpecPow2 CallContract callExpr at Hpow2
  iintro ⟨Hruntime, Hbump, Hstreams, %hlayout, Hcont⟩
  iapply Hpow2
  iframe
  ipureexact ⟨hlayout.1, hlayout.2.1⟩

end Project.RustHashMap.Func55Proof
