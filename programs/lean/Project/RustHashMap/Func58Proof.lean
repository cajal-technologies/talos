import Project.RustHashMap.AllocatorContracts
import Project.RustHashMap.ImportProofs

/-!
# Proof of the hash map reallocator

This module proves local `func58` (absolute index 61) against `Func58Spec`.
The body repeats the bump allocation sequence, copies the shorter prefix of
the old and new sizes, and retires the old allocation.  The proof is a port
of `Project.Mergesort.Func8Proof` with the hash map constants.
-/

namespace Project.RustHashMap.Func58Proof

open Wasm
open Iris Iris.ProgramLogic Language.Notation Std
open Wasm.SepLogic Wasm.SmallStep
open Project.RustHashMap.Contracts
open Project.RustHashMap.Allocator Project.RustHashMap.AllocatorContracts
open scoped Wasm.SmallStep.Outcome

-- Unfold the definitionally equal generic/outcome Iris instances when matching WPs.
set_option backward.isDefEq.respectTransparency false

private theorem func58_index :
    Project.RustHashMap.«module».funcs[58]? =
      some Project.RustHashMap.func58Def := by rfl

private abbrev func58CopyBody : Program :=
  [.localGet 2, .eqz, .br_if 0,
    .localGet 3, .localGet 1, .localGet 3, .localGet 1, .ltU,
    .select, .localTee 4, .eqz, .br_if 0,
    .localGet 2, .localGet 0, .localGet 4, .memoryCopy]

private abbrev func58Locals
    (oldPtr oldSize newPtr newSize temp requiredPages currentPages : UInt32)
    (values : List Value := []) : Locals :=
  { params := [.i32 oldPtr, .i32 oldSize, .i32 newPtr, .i32 newSize]
    locals := [.i32 temp, .i32 requiredPages, .i32 currentPages]
    values := values }

private abbrev func58ArithmeticPrefix : Program :=
  [.localGet 2, .const 0xFFFFFFFF, .add, .localTee 4,
    .const 0, .load32 allocatorCursor, .localTee 5,
    .const heapBase, .localGet 5, .select, .add, .localTee 5,
    .localGet 4, .ltU, .br_if 0,
    .localGet 5, .const 0, .localGet 2, .sub, .and, .localTee 2,
    .localGet 3, .add, .localTee 4,
    .localGet 2, .ltU, .br_if 0,
    .localGet 4, .const 0, .ltS, .br_if 0]

private abbrev func58GrowthBody : Program :=
  [.localGet 4, .const 65535, .add, .const 16, .shrU,
    .localTee 5, .memorySize, .localTee 6, .leU, .br_if 0,
    .localGet 5, .localGet 6, .sub, .memoryGrow,
    .const 0xFFFFFFFF, .eq, .br_if 1]

private abbrev func58PostArithmetic : Program :=
  [.block 0 0 func58GrowthBody,
    .const 0, .localGet 4, .store32 allocatorCursor,
    .block 0 0 func58CopyBody, .localGet 2, .ret]

private theorem func58_shape :
    Project.RustHashMap.func58 =
      [.block 0 0 (func58ArithmeticPrefix ++ func58PostArithmetic),
        .call 59, .unreachable] := by rfl

/-- A failed classification whose padding sum does not overflow must have
failed on the checked end.  This is the exact converse the generated body
needs on its out-of-memory path. -/
private theorem classifyBump_oom_end
    (frontier : Nat) (layout : AllocLayout)
    (hsum : frontier + (layout.alignment - 1) < UInt32.size)
    (hoom : classifyBump frontier layout = .oom) :
    ¬ ((UInt32.ofNat (frontier + (layout.alignment - 1)) &&&
          ((0 : UInt32) - UInt32.ofNat layout.alignment)).toNat + layout.size <
            UInt32.size ∧
        (UInt32.ofNat (frontier + (layout.alignment - 1)) &&&
          ((0 : UInt32) - UInt32.ofNat layout.alignment)).toNat + layout.size <
            2147483648) := by
  intro hend
  unfold classifyBump at hoom
  rw [dite_eq_left hsum, ite_eq_left hend] at hoom
  exact BumpDecision.noConfusion hoom

/-- The post-commit tail copies the whole old allocation, retires it, and
returns the new pointer.  All allocation arithmetic and memory growth have
already completed before this lemma starts. -/
private theorem twp_func58_copy_and_return
    [WasmSmallStepGS hlc Universal.State]
    (oldPtr oldSize newPtr newSize : UInt32)
    (oldLayout newLayout : AllocLayout)
    (heapId : GName) (oldId : Nat)
    (oldBytes newBytes : List UInt8)
    (finish : UInt32) (history : AllocationHistory)
    (input output : List UInt8) (raised : Bool)
    (temp requiredPages currentPages : UInt32)
    (currentControls : List ControlFrame)
    (callerLocals : Locals) (stack : List Value)
    (code : Program) (arity : Nat) (remainder : List Value)
    (controls : List ControlFrame) (calls : List CallFrame)
    (s : Stuckness) (E : CoPset)
    (Φ : ObservableOutcome → HeapIProp)
    (hlayout : oldSize.toNat = oldLayout.size ∧
      newSize.toNat = newLayout.size ∧
      oldLayout.Valid ∧ newLayout.Valid ∧
      (newLayout.alignment = 1 ∨ newLayout.alignment = 4) ∧
      oldLayout.size < newLayout.size) :
    iprop(
      RuntimeContext ∗
      BumpHeap heapId finish finish.toNat
        (history.allocate newPtr newLayout) ∗
      LiveBlock heapId oldId oldPtr oldLayout oldBytes ∗
      LiveBlock heapId history.nextId newPtr newLayout newBytes ∗
      Streams input output raised ∗
      (∀ finalBytes : List UInt8,
        RuntimeContext -∗
        BumpHeap heapId finish finish.toNat
          (history.reallocate oldId oldPtr oldLayout newPtr newLayout) -∗
        LiveBlock heapId history.nextId newPtr newLayout finalBytes -∗
        ⌜finalBytes.take (min oldLayout.size newLayout.size) =
          oldBytes.take (min oldLayout.size newLayout.size)⌝ -∗
        Streams input output raised -∗
        ResumeWP [.i32 newPtr] callerLocals stack code arity remainder controls
          calls s E Φ)) ⊢
      WP (.running
        ⟨func58Locals oldPtr oldSize newPtr newSize temp requiredPages currentPages,
          [.block 0 0 func58CopyBody, .localGet 2, .ret], 1, [],
          currentControls,
          { locals := { callerLocals with values := stack }
            continuation := code
            resultArity := arity
            callerRemainder := remainder
            control := controls
            returningInstance := ⟨0⟩ } :: calls⟩ : Expr Universal.State)
        @ s; E [{ Φ }] := by
  have holdSize : oldSize.toNat = oldLayout.size := hlayout.1
  have hnewSize : newSize.toNat = newLayout.size := hlayout.2.1
  have holdLt : oldSize < newSize := by
    simpa only [UInt32.lt_iff_toNat_lt, holdSize, hnewSize] using hlayout.2.2.2.2.2
  have holdPositive : 0 < oldSize.toNat := by simpa only [holdSize] using hlayout.2.2.1.1
  have holdNonzero : oldSize ≠ 0 := by
    intro hzero
    have := congrArg UInt32.toNat hzero; simp only [UInt32.toNat_zero] at this
    omega
  iintro ⟨Hruntime, Hbump, HoldBlock, HnewBlock, Hstreams, Hcont⟩
  isimp only [LiveBlock] at HoldBlock HnewBlock
  icases HoldBlock with ⟨HoldToken, HoldSlice, %holdFacts⟩
  icases HnewBlock with ⟨HnewToken, HnewSlice, %hnewFacts⟩
  have hnewNonzero : newPtr ≠ 0 := hnewFacts.2.1
  have holdLength : oldBytes.length = oldSize.toNat := by simpa only [holdSize] using holdFacts.1
  have hnewLength : newBytes.length = newSize.toNat := by simpa only [hnewSize] using hnewFacts.1
  have hprefixLength : (newBytes.take oldSize.toNat).length = oldSize.toNat := by
    simp [List.length_take, hnewLength]; omega
  have htailLength : (newBytes.drop oldSize.toNat).length =
      newLayout.size - oldLayout.size := by
    simp [hnewFacts.1, holdSize]
  ihave HnewSlice' : Slices.ByteSlice 0 newPtr
      (newBytes.take oldSize.toNat ++ newBytes.drop oldSize.toNat) $$ [HnewSlice]
  · irw_exact [List.take_append_drop] with HnewSlice
  icases (Slices.ByteSlice_append 0 newPtr (newBytes.take oldSize.toNat)
      (newBytes.drop oldSize.toNat)).mp $$ HnewSlice' with
    ⟨HnewPrefix, HnewTail⟩
  isimp only [Slices.ByteSlice] at
    HoldSlice HnewPrefix
  icases HoldSlice with ⟨%holdNowrap, HoldBytes⟩
  icases HnewPrefix with ⟨%hnewPrefixNowrap, HnewPrefixBytes⟩
  wasm_twp_pures [twp_block] using [func58CopyBody, func58Locals]
  wasm_twp_pures [twp_localGet]
  iapply twp_eqz (result := 0) (by simp [hnewNonzero])
  wasm_twp_pures [twp_brIfZero twp_localGet twp_localGet twp_localGet twp_localGet]
  iapply twp_ltU (result := 0) (by simp [UInt32.not_lt.mpr (UInt32.le_of_lt holdLt)])
  iapply twp_select (selected := .i32 oldSize) (by simp)
  iapply twp_localTee
      (locals' := func58Locals oldPtr oldSize newPtr newSize oldSize requiredPages
        currentPages
        [.i32 oldSize]) (by rfl)
  simp only [func58Locals]
  iapply twp_eqz (result := 0) (by simp [holdNonzero])
  wasm_twp_pures [twp_brIfZero twp_localGet twp_localGet twp_localGet]
  iapply twp_memoryCopy32 (newBytes.take oldSize.toNat) oldBytes
      hprefixLength holdLength holdPositive
      (by simpa only [hprefixLength, UInt32.size] using hnewPrefixNowrap)
      (by simpa only [holdLength, UInt32.size] using holdNowrap) $$
      HoldBytes HnewPrefixBytes
  iintro HoldBytes HnewPrefixBytes
  ihave HoldSlice : Slices.ByteSlice 0 oldPtr oldBytes $$
      [HoldBytes]
  · unfold Slices.ByteSlice
    iframe_pureexact holdNowrap
  ihave HoldBlock : LiveBlock heapId oldId oldPtr oldLayout oldBytes $$
      [HoldToken HoldSlice]
  · unfold LiveBlock
    iframe_pureexact holdFacts
  let finalBytes := oldBytes ++ newBytes.drop oldSize.toNat
  have hfinalLength : finalBytes.length = newLayout.size := by
    dsimp only [finalBytes]
    rw [List.length_append, holdFacts.1, htailLength]; omega
  ihave HnewPrefix : Slices.ByteSlice 0 newPtr oldBytes $$
      [HnewPrefixBytes]
  · unfold Slices.ByteSlice
    iframe_pureexact (by simpa only [hprefixLength, holdLength] using hnewPrefixNowrap)
  ihave HnewSlice : Slices.ByteSlice 0 newPtr finalBytes $$
      [HnewPrefix HnewTail]
  · dsimp only [finalBytes]
    iapply (Slices.ByteSlice_append 0 newPtr oldBytes
      (newBytes.drop oldSize.toNat)).mpr
    have hprefixLayoutLength :
        (newBytes.take oldLayout.size).length = oldLayout.size := by
      simpa only [← holdSize] using hprefixLength
    simp only [holdSize, hprefixLayoutLength, holdFacts.1]
    iframe
  ihave HnewBlock : LiveBlock heapId history.nextId newPtr newLayout
      finalBytes $$ [HnewToken HnewSlice]
  · unfold LiveBlock
    iframe_pureexact ⟨hfinalLength, hnewFacts.2⟩
  imod BumpHeap_retire heapId finish finish.toNat
      (history.allocate newPtr newLayout) oldId oldPtr oldLayout oldBytes $$
      [Hbump HoldBlock] with Hbump
  · iframe
  ihave Hbump' : BumpHeap heapId finish finish.toNat
      (history.reallocate oldId oldPtr oldLayout newPtr newLayout) $$ [Hbump]
  · unfold AllocationHistory.reallocate
    iexact Hbump
  wasm_twp_pures [twp_exitControl] using [List.take_zero, List.nil_append]
  wasm_twp_pures [twp_localGet]
  iopen_map_runtime Hruntime with ⟨Hmodule, Henv⟩
  wasm_twp_return_from_call Hmodule [List.take_succ_cons, List.take_zero, List.cons_append,
    List.nil_append]
  have hcopy : finalBytes.take (min oldLayout.size newLayout.size) =
      oldBytes.take (min oldLayout.size newLayout.size) := by
    have hmin : min oldLayout.size newLayout.size = oldLayout.size :=
      min_eq_left (Nat.le_of_lt hlayout.2.2.2.2.2)
    rw [hmin]
    dsimp only [finalBytes]
    simp only [List.take_append]
    rw [holdFacts.1]
    simp
  isimp only [ResumeWP, resumeExpr, RuntimeContext, List.cons_append,
    List.nil_append] at Hcont
  iapply Hcont $$ [Hmodule Henv] Hbump' HnewBlock
  · isplitl_exact Hmodule
    · iexact Henv
  · ipureexact hcopy
  · iexact Hstreams

/-- Commit the cursor and metadata after the fresh physical range has been
claimed, then run the generated copy/return tail. -/
private theorem twp_func58_commit_copy_and_return
    [WasmSmallStepGS hlc Universal.State]
    (oldPtr oldSize newPtr newSize finish requiredPages currentPages
      storedCursor : UInt32)
    (oldLayout newLayout : AllocLayout)
    (heapId : GName) (oldId : Nat)
    (oldBytes newBytes : List UInt8)
    (frontier ownedPages : Nat) (history : AllocationHistory)
    (input output : List UInt8) (raised : Bool)
    (currentControls : List ControlFrame)
    (callerLocals : Locals) (stack : List Value)
    (code : Program) (arity : Nat) (remainder : List Value)
    (controls : List ControlFrame) (calls : List CallFrame)
    (s : Stuckness) (E : CoPset)
    (Φ : ObservableOutcome → HeapIProp)
    (hfrontierLow : heapBase.toNat ≤ frontier)
    (hwf : HistoryWellFormed frontier history)
    (hlayout : oldSize.toNat = oldLayout.size ∧
      newSize.toNat = newLayout.size ∧
      oldLayout.Valid ∧ newLayout.Valid ∧
      (newLayout.alignment = 1 ∨ newLayout.alignment = 4) ∧
      oldLayout.size < newLayout.size)
    (hclassify : classifyBump frontier newLayout = .success newPtr finish)
    (hbytesLength : newBytes.length = newLayout.size)
    (hphysical : finish.toNat ≤ ownedPages * 65536) :
    iprop(
      RuntimeContext ∗
      pointsTo_u32 0 allocatorCursor storedCursor ∗
      heapFrontierOwn finish.toNat ∗
      AllocMetaAuth heapId history ∗
      RetiredBytes heapId history ∗
      memoryPagesOwn ownedPages ∗
      Slices.ByteSlice 0 newPtr newBytes ∗
      LiveBlock heapId oldId oldPtr oldLayout oldBytes ∗
      Streams input output raised ∗
      (∀ finalBytes : List UInt8,
        RuntimeContext -∗
        BumpHeap heapId finish finish.toNat
          (history.reallocate oldId oldPtr oldLayout newPtr newLayout) -∗
        LiveBlock heapId history.nextId newPtr newLayout finalBytes -∗
        ⌜finalBytes.take (min oldLayout.size newLayout.size) =
          oldBytes.take (min oldLayout.size newLayout.size)⌝ -∗
        Streams input output raised -∗
        ResumeWP [.i32 newPtr] callerLocals stack code arity remainder controls
          calls s E Φ)) ⊢
      WP (.running
        ⟨func58Locals oldPtr oldSize newPtr newSize finish requiredPages
            currentPages [.i32 0],
          [.localGet 4, .store32 allocatorCursor,
            .block 0 0 func58CopyBody, .localGet 2, .ret],
          1, [], currentControls,
          { locals := { callerLocals with values := stack }
            continuation := code
            resultArity := arity
            callerRemainder := remainder
            control := controls
            returningInstance := ⟨0⟩ } :: calls⟩ : Expr Universal.State)
        @ s; E [{ Φ }] := by
  iintro ⟨Hruntime, Hcursor, Hfrontier, Hauth, Hretired, Hpages, Hbytes,
    HoldBlock, Hstreams, Hcont⟩
  simp only [func58Locals]
  wasm_twp_pures [twp_localGet]
  ihave HcursorAt : pointsTo_u32 0 ((0 : UInt32) + allocatorCursor)
      storedCursor $$ [Hcursor]
  · irw_exact [UInt32.zero_add] with Hcursor
  wasm_twp_bind twp_store32 (address := 0) (offset := allocatorCursor) storedCursor
      (by decide) (by decide) (by decide) (by decide) with HcursorAt => Hcursor
  isimp only [UInt32.zero_add] at Hcursor
  have hnewAlignment : newLayout.alignment = 1 ∨ newLayout.alignment = 4 :=
    hlayout.2.2.2.2.1
  imod BumpHeap_commit heapId frontier history newPtr finish newLayout newBytes
      ownedPages hfrontierLow hwf hlayout.2.2.2.1 hnewAlignment
      hclassify hbytesLength hphysical $$
      [Hcursor Hfrontier Hauth Hretired Hpages Hbytes] with
      ⟨Hbump, HnewBlock⟩
  · iframe
  iapply twp_func58_copy_and_return oldPtr oldSize newPtr newSize oldLayout
      newLayout heapId oldId oldBytes newBytes finish
      history input output raised finish requiredPages currentPages
      currentControls callerLocals stack code arity remainder
      controls calls s E Φ hlayout
  iframe Hruntime Hbump HoldBlock HnewBlock Hstreams Hcont

/-- Claim the fresh bytes at a page count known to cover the classified end,
then commit and finish the reallocation. -/
private theorem twp_func58_claim_commit_copy_and_return
    [WasmSmallStepGS hlc Universal.State]
    (oldPtr oldSize newPtr newSize finish requiredPages currentPages
      storedCursor : UInt32)
    (oldLayout newLayout : AllocLayout)
    (heapId : GName) (oldId : Nat) (oldBytes : List UInt8)
    (frontier ownedPages : Nat) (history : AllocationHistory)
    (input output : List UInt8) (raised : Bool)
    {currentControls : List ControlFrame}
    (callerLocals : Locals) (stack : List Value)
    (code : Program) (arity : Nat) (remainder : List Value)
    (controls : List ControlFrame) (calls : List CallFrame)
    (s : Stuckness) (E : CoPset)
    (Φ : ObservableOutcome → HeapIProp)
    (hfrontierLow : heapBase.toNat ≤ frontier)
    (hwf : HistoryWellFormed frontier history)
    (hlayout : oldSize.toNat = oldLayout.size ∧
      newSize.toNat = newLayout.size ∧
      oldLayout.Valid ∧ newLayout.Valid ∧
      (newLayout.alignment = 1 ∨ newLayout.alignment = 4) ∧
      oldLayout.size < newLayout.size)
    (hclassify : classifyBump frontier newLayout = .success newPtr finish)
    (hstart : frontier ≤ newPtr.toNat)
    (hendWord : newPtr.toNat + newLayout.size < UInt32.size)
    (hfinishNat : finish.toNat = newPtr.toNat + newLayout.size)
    (hphysical : finish.toNat ≤ ownedPages * 65536) :
    iprop(
      RuntimeContext ∗
      pointsTo_u32 0 allocatorCursor storedCursor ∗
      heapFrontierOwn frontier ∗
      AllocMetaAuth heapId history ∗
      RetiredBytes heapId history ∗
      memoryPagesOwn ownedPages ∗
      LiveBlock heapId oldId oldPtr oldLayout oldBytes ∗
      Streams input output raised ∗
      (∀ finalBytes : List UInt8,
        RuntimeContext -∗
        BumpHeap heapId finish finish.toNat
          (history.reallocate oldId oldPtr oldLayout newPtr newLayout) -∗
        LiveBlock heapId history.nextId newPtr newLayout finalBytes -∗
        ⌜finalBytes.take (min oldLayout.size newLayout.size) =
          oldBytes.take (min oldLayout.size newLayout.size)⌝ -∗
        Streams input output raised -∗
        ResumeWP [.i32 newPtr] callerLocals stack code arity remainder controls
          calls s E Φ)) ⊢
      WP (.running
        ⟨func58Locals oldPtr oldSize newPtr newSize finish requiredPages
            currentPages,
          [.const 0, .localGet 4, .store32 allocatorCursor,
            .block 0 0 func58CopyBody, .localGet 2, .ret],
          1, [], currentControls,
          { locals := { callerLocals with values := stack }
            continuation := code
            resultArity := arity
            callerRemainder := remainder
            control := controls
            returningInstance := ⟨0⟩ } :: calls⟩ : Expr Universal.State)
        @ s; E [{ Φ }] := by
  iintro ⟨Hruntime, Hcursor, Hfrontier, Hauth, Hretired, Hpages, HoldBlock,
    Hstreams, Hcont⟩
  have hbound : newPtr.toNat + newLayout.size ≤ ownedPages * 65536 := by
    simpa only [← hfinishNat] using hphysical
  ihave Hframe : iprop(
      RuntimeContext ∗ pointsTo_u32 0 allocatorCursor storedCursor ∗
      AllocMetaAuth heapId history ∗ RetiredBytes heapId history ∗
      LiveBlock heapId oldId oldPtr oldLayout oldBytes ∗
      Streams input output raised ∗
      (∀ finalBytes : List UInt8,
        RuntimeContext -∗
        BumpHeap heapId finish finish.toNat
          (history.reallocate oldId oldPtr oldLayout newPtr newLayout) -∗
        LiveBlock heapId history.nextId newPtr newLayout finalBytes -∗
        ⌜finalBytes.take (min oldLayout.size newLayout.size) =
          oldBytes.take (min oldLayout.size newLayout.size)⌝ -∗
        Streams input output raised -∗
        ResumeWP [.i32 newPtr] callerLocals stack code arity remainder controls
          calls s E Φ)) $$
      [Hruntime Hcursor Hauth Hretired HoldBlock Hstreams Hcont]
  · iframe
  iapply Project.RustHashMap.Allocator.twp_const_alloc_freshRange_owned
      frontier ownedPages newPtr newLayout.size hstart hbound hendWord $$
      Hframe Hfrontier Hpages
  iintro %newBytes %hbytesLength Hfrontier Hpages Hbytes Hframe
  icases Hframe with
    ⟨Hruntime, Hcursor, Hauth, Hretired, HoldBlock, Hstreams, Hcont⟩
  ihave Hfrontier' : heapFrontierOwn finish.toNat $$ [Hfrontier]
  · irw_exact [hfinishNat] with Hfrontier
  iapply twp_func58_commit_copy_and_return oldPtr oldSize newPtr newSize finish
      requiredPages currentPages storedCursor oldLayout newLayout heapId oldId
      oldBytes newBytes frontier ownedPages history input output raised
      currentControls callerLocals stack code arity remainder controls calls
      s E Φ
      hfrontierLow hwf hlayout hclassify hbytesLength hphysical
  iframe Hruntime Hcursor Hfrontier' Hauth Hretired Hpages Hbytes HoldBlock
    Hstreams Hcont

/-- Once either checked end computation or physical growth fails, the
generated tail delegates to the proved `talos.oom` shim.  The old allocation
and pre-commit bump state are preserved exactly. -/
private theorem twp_func58_oom
    [WasmSmallStepGS hlc Universal.State]
    (oldPtr oldSize newPtr newSize : UInt32)
    (heapId : GName) (oldId : Nat) (oldLayout : AllocLayout)
    (oldBytes : List UInt8)
    (storedCursor : UInt32) (frontier : Nat)
    (history : AllocationHistory)
    (input output : List UInt8) (raised : Bool)
    (temp requiredPages currentPages : UInt32)
    (callerLocals : Locals) (stack : List Value)
    (code : Program) (arity : Nat) (remainder : List Value)
    (controls : List ControlFrame) (calls : List CallFrame)
    (s : Stuckness) (E : CoPset)
    (Φ : ObservableOutcome → HeapIProp) :
    iprop(
      RuntimeContext ∗
      BumpHeap heapId storedCursor frontier history ∗
      LiveBlock heapId oldId oldPtr oldLayout oldBytes ∗
      Streams input output raised ∗
      (BumpHeap heapId storedCursor frontier history -∗
        LiveBlock heapId oldId oldPtr oldLayout oldBytes -∗
        Streams input output true -∗
        Φ (.trapped (.host OOM.trapMessage)))) ⊢
      WP (.running
        ⟨func58Locals oldPtr oldSize newPtr newSize temp requiredPages currentPages,
          [.call 59, .unreachable], 1, [], [],
          { locals := { callerLocals with values := stack }
            continuation := code
            resultArity := arity
            callerRemainder := remainder
            control := controls
            returningInstance := ⟨0⟩ } :: calls⟩ : Expr Universal.State)
        @ s; E [{ Φ }] := by
  iintro ⟨Hruntime, Hbump, Hblock, Hstreams, Hcont⟩
  have Hoom := Project.RustHashMap.ImportProofs.func56_correct (hlc := hlc)
      (input := input) (output := output) (raised := raised)
      (callerLocals := func58Locals oldPtr oldSize newPtr newSize temp
        requiredPages currentPages)
      (stack := []) (code := [.unreachable]) (arity := 1)
      (remainder := []) (controls := [])
      (calls :=
        { locals := { callerLocals with values := stack }
          continuation := code
          resultArity := arity
          callerRemainder := remainder
          control := controls
          returningInstance := ⟨0⟩ } :: calls)
      (s := s) (E := E) (Φ := Φ)
  unfold Func56Spec CallContract callExpr at Hoom
  simp only [List.nil_append, func58Locals] at Hoom ⊢
  iapply_splitl_exact Hoom with Hruntime
  iframe; iintro Hstreams
  iapply Hcont $$ Hbump Hblock Hstreams

/-- Generated reallocation satisfies its frozen success/OOM contract. -/
theorem func58_correct [WasmSmallStepGS hlc Universal.State] [WasmMemoryPagesLegacy Universal.State] :
    Func58Spec (hlc := hlc) := by
  unfold Func58Spec CallContract callExpr
  intro oldPtr oldSize alignment newSize oldLayout newLayout heapId oldId
    oldBytes storedCursor frontier history input output raised callerLocals
    stack code arity remainder controls calls s E Φ
  iintro ⟨Hruntime, Hbump, Hblock, Hstreams, %hlayout, Hcont⟩
  iopen_map_runtime Hruntime with ⟨Hmodule, Henv⟩
  simp only [List.cons_append, List.nil_append]
  wasm_twp_rebind Wasm.SmallStep.twp_call Project.RustHashMap.«module» 61
      Project.RustHashMap.func58Def (by decide) func58_index with Hmodule
  simp [Project.RustHashMap.func58Def, func58_shape,
    Function.toLocals, Function.numParams]
  cases hdecision : classifyBump frontier newLayout with
  | success newPtr finish =>
      isimp only [ReallocContinuation, hdecision] at Hcont
      have hsizeLit : UInt32.size = 4294967296 := by norm_num [UInt32.size]
      have halignNat : alignment.toNat = newLayout.alignment := hlayout.2.1.2
      have hnewAlignment :
          newLayout.alignment = 1 ∨ newLayout.alignment = 4 := by
        rw [← hlayout.2.1.2, hlayout.1.2]; exact hlayout.2.2.2.2.1
      have haRange : 1 ≤ newLayout.alignment ∧ newLayout.alignment ≤ 4 := by
        rcases hnewAlignment with h | h <;> omega
      have hlayout' : oldSize.toNat = oldLayout.size ∧
          newSize.toNat = newLayout.size ∧
          oldLayout.Valid ∧ newLayout.Valid ∧
          (newLayout.alignment = 1 ∨ newLayout.alignment = 4) ∧
          oldLayout.size < newLayout.size :=
        ⟨hlayout.1.1, hlayout.2.1.1, hlayout.2.2.1, hlayout.2.2.2.1,
          hnewAlignment, hlayout.2.2.2.2.2⟩
      have halignWord : UInt32.ofNat newLayout.alignment = alignment := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat_of_lt' (by omega), halignNat]
      have halignMinus :
          (0xFFFFFFFF : UInt32) + alignment =
            UInt32.ofNat (newLayout.alignment - 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), halignNat,
          show (0xFFFFFFFF : UInt32).toNat = 4294967295 from rfl]
        omega
      have hraw :=
        classifyBump_success_facts frontier newLayout newPtr finish hdecision
      dsimp only at hraw
      rcases hraw with ⟨hsumBound, hbase, hendWord, hendSigned, hfinishNat⟩
      have hfrontierBound : frontier < UInt32.size := by omega
      have hpadBound : newLayout.alignment - 1 < UInt32.size := by omega
      have hsumNat :
          (UInt32.ofNat (frontier + (newLayout.alignment - 1))).toNat =
            frontier + (newLayout.alignment - 1) :=
        UInt32.toNat_ofNat_of_lt' hsumBound
      have hbaseEq :
          UInt32.ofNat (frontier + (newLayout.alignment - 1)) &&&
              ((0 : UInt32) - alignment) = newPtr := by
        rw [← halignWord]; exact hbase.symm
      have hsumWordEq :
          UInt32.ofNat frontier + UInt32.ofNat (newLayout.alignment - 1) =
            UInt32.ofNat (frontier + (newLayout.alignment - 1)) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hfrontierBound,
          UInt32.toNat_ofNat_of_lt' hpadBound, hsumNat]
        omega
      have hnoUnderflow :
          ¬ (UInt32.ofNat (frontier + (newLayout.alignment - 1)) <
              UInt32.ofNat (newLayout.alignment - 1)) := by
        rw [UInt32.not_lt, UInt32.le_iff_toNat_le_toNat, hsumNat,
          UInt32.toNat_ofNat_of_lt' hpadBound]
        omega
      have hfinishPtrNat :
          finish.toNat = newPtr.toNat + newLayout.size := hfinishNat
      have hnewSizeNat : newSize.toNat = newLayout.size := hlayout.2.1.1
      have hfinishWord : newPtr + newSize = finish := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, hnewSizeNat]
        norm_num [UInt32.size] at hendWord ⊢
        rw [Nat.mod_eq_of_lt hendWord, hfinishNat]
      have hbaseLeFinish : newPtr ≤ finish := by
        rw [UInt32.le_iff_toNat_le_toNat, hfinishNat]; omega
      have hfinishSigned : finish.toNat < 2147483648 := by
        simpa only [hfinishPtrNat] using hendSigned
      isimp only [BumpHeap] at Hbump
      icases Hbump with
        ⟨Hcursor, Hfrontier, Hauth, Hretired, %oldOwnedPages, HoldPages,
          %hheap⟩
      rcases hheap with
        ⟨hfrontierLow, hfrontierSigned, hcursorZero, hcursorNat, hwf,
          hphysicalFrontier⟩
      have hstart : frontier ≤ newPtr.toNat :=
        (classifyBump_success_reachable frontier newLayout newPtr finish
          hfrontierLow hlayout.2.2.2.1 hnewAlignment hdecision).1
      have hfrontierWord :
          (if storedCursor ≠ 0 then storedCursor else heapBase) =
            UInt32.ofNat frontier := by
        split
        · rename_i hnonzero
          apply UInt32.toNat_inj.mp
          rw [hcursorNat hnonzero,
            UInt32.toNat_ofNat_of_lt' hfrontierBound]
        · rename_i hzero
          simp only [ne_eq, Decidable.not_not] at hzero
          have hfrontierEq := (hcursorZero.mp hzero).2
          apply UInt32.toNat_inj.mp
          simpa only [UInt32.toNat_ofNat_of_lt' hfrontierBound] using hfrontierEq.symm
      wasm_twp_pures [twp_block] using [func58PostArithmetic, func58GrowthBody, func58CopyBody,
        List.drop_zero]
      wasm_twp_pures [twp_localGet twp_const twp_add]
      rw [halignMinus]
      wasm_twp_localTee [List.length]
      wasm_twp_pures [twp_const]
      ihave HcursorAt : pointsTo_u32 0 (0 + allocatorCursor) storedCursor $$
          [Hcursor]
      · simp only [UInt32.zero_add]
        iframe
      wasm_twp_bind twp_load32 (address := 0) (offset := allocatorCursor) storedCursor
          (by decide) (by decide) (by decide) (by decide) with HcursorAt => Hcursor
      isimp only [UInt32.zero_add] at Hcursor
      wasm_twp_localTee [List.length]
      wasm_twp_pures [twp_const twp_localGet]
      iapply twp_select (selected := .i32 (UInt32.ofNat frontier)) (by
        by_cases hzero : storedCursor = 0
        · simp [hzero] at hfrontierWord ⊢; exact hfrontierWord.symm
        · simp [hzero] at hfrontierWord ⊢; exact hfrontierWord.symm)
      wasm_twp_pures [twp_add]
      rw [hsumWordEq]
      wasm_twp_localTee [List.length]
      wasm_twp_pures [twp_localGet]
      iapply twp_ltU (result := 0) (by rw [ite_eq_right hnoUnderflow])
      wasm_twp_pures [twp_brIfZero twp_localGet twp_const twp_localGet twp_sub]
      wasm_twp_pures [twp_and]
      rw [hbaseEq]
      wasm_twp_localTee [List.set]
      wasm_twp_pures [twp_localGet twp_add] rewriting [UInt32.add_comm newSize newPtr, hfinishWord]
      wasm_twp_localTee [List.length]
      wasm_twp_pures [twp_localGet]
      iapply twp_ltU (result := 0) (by
        simp [UInt32.not_lt.mpr hbaseLeFinish])
      wasm_twp_pures [twp_brIfZero twp_localGet twp_const]
      have hfinishNonnegative :
          ¬ finish.toInt32 < (0 : UInt32).toInt32 := by
        simp only [UInt32.toInt32, LT.lt, Int32.lt, Int32.toBitVec]
        rw [BitVec.slt_iff_toInt_lt]
        simp only [BitVec.toInt, Nat.reducePow]
        change ¬ (if 2 * finish.toNat < 4294967296 then
          (finish.toNat : Int) else (finish.toNat : Int) - 4294967296) < 0
        omega
      iapply twp_ltS (result := 0) (by rw [ite_eq_right hfinishNonnegative])
      wasm_twp_pures [twp_brIfZero twp_block twp_localGet twp_const twp_add]
      rw [UInt32.add_comm (65535 : UInt32) finish]
      wasm_twp_pures [twp_const twp_shrU] rewriting [show (16 : UInt32) % 32 = 16 by decide]
      rw [show (finish + 65535) >>> (16 : UInt32) =
        allocatorRequiredPages finish by rfl]
      wasm_twp_localTee [List.length]
      ihave HsizeFrame : iprop(
          hostEnvOwn 0 (Universal.envFor Project.RustHashMap.«module») ∗
          pointsTo_u32 0 allocatorCursor storedCursor ∗
          heapFrontierOwn frontier ∗ AllocMetaAuth heapId history ∗
          RetiredBytes heapId history ∗ memoryPagesOwn oldOwnedPages ∗
          LiveBlock heapId oldId oldPtr oldLayout oldBytes ∗
          Streams input output raised ∗
          ((∀ newBytes : List UInt8,
              RuntimeContext -∗
              BumpHeap heapId finish finish.toNat
                (history.reallocate oldId oldPtr oldLayout newPtr newLayout) -∗
              LiveBlock heapId history.nextId newPtr newLayout newBytes -∗
              ⌜newBytes.take (min oldLayout.size newLayout.size) =
                oldBytes.take (min oldLayout.size newLayout.size)⌝ -∗
              Streams input output raised -∗
              ResumeWP [.i32 newPtr] callerLocals stack code arity remainder
                controls calls s E Φ) ∧
            (BumpHeap heapId storedCursor frontier history -∗
              LiveBlock heapId oldId oldPtr oldLayout oldBytes -∗
              Streams input output true -∗
              Φ (.trapped (.host OOM.trapMessage))))) $$
          [Henv Hcursor Hfrontier Hauth Hretired HoldPages Hblock Hstreams
            Hcont]
      · iframe
      iapply twp_memorySize_tracked Project.RustHashMap.«module» ⟨0⟩ $$
          HsizeFrame Hmodule
      iintro %pages HsizeFrame Hmodule Hpages
      icases HsizeFrame with
        ⟨Henv, Hcursor, Hfrontier, Hauth, Hretired, HoldPages, Hblock,
          Hstreams, Hcont⟩
      rw [show Project.RustHashMap.«module».memIs64 = false by rfl]
      simp only [sizeValue_false]
      wasm_twp_localTee [List.length]
      iapply twp_leU (result := if allocatorRequiredPages finish ≤
        UInt32.ofNat pages then 1 else 0) rfl
      by_cases hcapacity : allocatorRequiredPages finish ≤ UInt32.ofNat pages
      · rw [ite_eq_left hcapacity]
        iapply twp_brIf (by decide) (by rfl)
        simp only [List.take_zero, List.nil_append, Nat.reduceAdd, Nat.reduceSub,
          List.set, List.drop_zero]
        have hphysical : finish.toNat ≤ pages * 65536 := by
          have hcover := allocatorRequiredPages_covers finish hfinishSigned
          by_cases hpages : pages < UInt32.size
          · have hpagesWord : (UInt32.ofNat pages).toNat = pages :=
              UInt32.toNat_ofNat_of_lt' hpages
            have hrequiredLe :
                (allocatorRequiredPages finish).toNat ≤ pages := by
              rw [← hpagesWord, ← UInt32.le_iff_toNat_le_toNat]; exact hcapacity
            exact hcover.trans (Nat.mul_le_mul_right 65536 hrequiredLe)
          · have hpagesHigh : UInt32.size ≤ pages := by omega
            have hfinishLePages : finish.toNat ≤ pages := by
              norm_num [UInt32.size] at hpagesHigh; omega
            have hpagesLeMul : pages ≤ pages * 65536 := by omega
            exact hfinishLePages.trans hpagesLeMul
        iclose_map_runtime Hruntime with Hmodule Henv
        ihave Hnormal := BI.and_elim_l $$ Hcont
        iapply twp_func58_claim_commit_copy_and_return oldPtr oldSize newPtr
            newSize finish (allocatorRequiredPages finish)
            (UInt32.ofNat pages) storedCursor oldLayout newLayout heapId oldId
            oldBytes frontier pages history input output raised
            callerLocals stack code arity remainder controls calls s E Φ
            hfrontierLow hwf hlayout' hdecision hstart hendWord hfinishPtrNat
            hphysical
        iframe Hruntime Hcursor Hfrontier Hauth Hretired Hpages Hblock Hstreams
          Hnormal
      · rw [ite_eq_right hcapacity]
        wasm_twp_pures [twp_brIfZero twp_localGet twp_localGet twp_sub]
        let delta := allocatorRequiredPages finish - UInt32.ofNat pages
        ihave HgrowFrame : iprop(
            hostEnvOwn 0 (Universal.envFor Project.RustHashMap.«module») ∗
            pointsTo_u32 0 allocatorCursor storedCursor ∗
            heapFrontierOwn frontier ∗ AllocMetaAuth heapId history ∗
            RetiredBytes heapId history ∗ memoryPagesOwn oldOwnedPages ∗
            LiveBlock heapId oldId oldPtr oldLayout oldBytes ∗
            Streams input output raised ∗
            ((∀ newBytes : List UInt8,
                RuntimeContext -∗
                BumpHeap heapId finish finish.toNat
                  (history.reallocate oldId oldPtr oldLayout newPtr newLayout) -∗
                LiveBlock heapId history.nextId newPtr newLayout newBytes -∗
                ⌜newBytes.take (min oldLayout.size newLayout.size) =
                  oldBytes.take (min oldLayout.size newLayout.size)⌝ -∗
                Streams input output raised -∗
                ResumeWP [.i32 newPtr] callerLocals stack code arity remainder
                  controls calls s E Φ) ∧
              (BumpHeap heapId storedCursor frontier history -∗
                LiveBlock heapId oldId oldPtr oldLayout oldBytes -∗
                Streams input output true -∗
                Φ (.trapped (.host OOM.trapMessage))))) $$
            [Henv Hcursor Hfrontier Hauth Hretired HoldPages Hblock Hstreams
              Hcont]
        · iframe
        iapply twp_memoryGrow_tracked Project.RustHashMap.«module» ⟨0⟩ pages
            (fun actualPages hmeasured => by
              iintro HgrowFrame Hmodule Hmeasured
              icases HgrowFrame with
                ⟨Henv, Hcursor, Hfrontier, Hauth, Hretired, HoldPages,
                  Hblock, Hstreams, Hcont⟩
              wasm_twp_pures [twp_const]
              iapply twp_eq (result := 1) (by simp)
              iapply twp_brIf (by decide) (by rfl)
              simp only [List.take_zero, List.nil_append, Nat.reduceAdd,
                Nat.reduceSub, List.set]
              ihave Hbump : BumpHeap heapId storedCursor frontier history $$
                  [Hcursor Hfrontier Hauth Hretired HoldPages]
              · unfold BumpHeap
                iframe_pureexact ⟨hfrontierLow, hfrontierSigned, hcursorZero, hcursorNat,
                  hwf, hphysicalFrontier⟩
              iclose_map_runtime Hruntime with Hmodule Henv
              ihave Hoom := BI.and_elim_r $$ Hcont
              iapply twp_func58_oom oldPtr oldSize newPtr newSize heapId oldId
                  oldLayout oldBytes storedCursor frontier history input output
                  raised finish (allocatorRequiredPages finish)
                  (UInt32.ofNat pages) callerLocals stack code arity remainder
                  controls calls s E Φ
              iframe Hruntime Hbump Hblock Hstreams Hoom)
            (fun oldPages previousPages newPages hfacts hmeasured => by
              iintro HgrowFrame Hmodule Hmeasured HnewPages
              icases HgrowFrame with
                ⟨Henv, Hcursor, Hfrontier, Hauth, Hretired, HoldPages,
                  Hblock, Hstreams, Hcont⟩
              wasm_twp_pures [twp_const]
              by_cases hsentinel : previousPages.toUInt32 =
                  (0xFFFFFFFF : UInt32)
              · iapply twp_eq (result := 1) (by simp [hsentinel])
                iapply twp_brIf (by decide) (by rfl)
                simp only [List.take_zero, List.nil_append, Nat.reduceAdd,
                  Nat.reduceSub, List.set]
                ihave Hbump : BumpHeap heapId storedCursor frontier history $$
                    [Hcursor Hfrontier Hauth Hretired HoldPages]
                · unfold BumpHeap
                  iframe_pureexact ⟨hfrontierLow, hfrontierSigned, hcursorZero,
                    hcursorNat, hwf, hphysicalFrontier⟩
                iclose_map_runtime Hruntime with Hmodule Henv
                ihave Hoom := BI.and_elim_r $$ Hcont
                iapply twp_func58_oom oldPtr oldSize newPtr newSize heapId oldId
                    oldLayout oldBytes storedCursor frontier history input
                    output raised finish (allocatorRequiredPages finish)
                    (UInt32.ofNat pages) callerLocals stack code arity remainder
                    controls calls s E Φ
                iframe Hruntime Hbump Hblock Hstreams Hoom
              · iapply twp_eq (result := 0) (by simp [hsentinel])
                wasm_twp_pures [twp_brIfZero twp_exitControl]
                simp only [List.take_zero, List.nil_append, Nat.reduceAdd,
                  Nat.reduceSub, List.set, List.drop_zero]
                have hphysical : finish.toNat ≤ newPages * 65536 := by
                  have hcover := allocatorRequiredPages_covers finish
                    hfinishSigned
                  by_cases hpagesLow : pages < UInt32.size
                  · have hpagesWord : (UInt32.ofNat pages).toNat = pages :=
                      UInt32.toNat_ofNat_of_lt' hpagesLow
                    have hpagesLtRequired :
                        pages < (allocatorRequiredPages finish).toNat := by
                      rw [← hpagesWord]
                      have hwordLt : UInt32.ofNat pages <
                          allocatorRequiredPages finish := UInt32.not_le.mp hcapacity
                      exact UInt32.lt_iff_toNat_lt.mp hwordLt
                    have hdeltaNat : delta.toNat =
                        (allocatorRequiredPages finish).toNat - pages := by
                      dsimp only [delta]
                      rw [UInt32.toNat_sub_of_le]
                      · rw [hpagesWord]
                      · rw [UInt32.le_iff_toNat_le_toNat, hpagesWord]; omega
                    have hrequiredLeNew :
                        (allocatorRequiredPages finish).toNat ≤ newPages := by
                      rw [hfacts.2, hdeltaNat]; omega
                    exact hcover.trans
                      (Nat.mul_le_mul_right 65536 hrequiredLeNew)
                  · have hpagesHigh : UInt32.size ≤ pages := by omega
                    have hpagesLeOld : pages ≤ oldPages := hmeasured
                    have hfinishLeNew : finish.toNat ≤ newPages := by
                      rw [hfacts.2]
                      norm_num [UInt32.size] at hpagesHigh; omega
                    exact hfinishLeNew.trans (by omega)
                iclose_map_runtime Hruntime with Hmodule Henv
                ihave Hnormal := BI.and_elim_l $$ Hcont
                iapply twp_func58_claim_commit_copy_and_return oldPtr oldSize
                    newPtr newSize finish (allocatorRequiredPages finish)
                    (UInt32.ofNat pages) storedCursor oldLayout newLayout
                    heapId oldId oldBytes frontier newPages history input output
                    raised
                    callerLocals stack code arity remainder controls calls s E
                    Φ hfrontierLow hwf hlayout' hdecision hstart hendWord
                    hfinishPtrNat hphysical
                iframe Hruntime Hcursor Hfrontier Hauth Hretired HnewPages
                  Hblock Hstreams Hnormal)
            $$ HgrowFrame Hmodule Hpages
  | oom =>
      isimp only [ReallocContinuation, hdecision] at Hcont
      have hsizeLit : UInt32.size = 4294967296 := by norm_num [UInt32.size]
      have halignNat : alignment.toNat = newLayout.alignment := hlayout.2.1.2
      have hnewAlignment :
          newLayout.alignment = 1 ∨ newLayout.alignment = 4 := by
        rw [← hlayout.2.1.2, hlayout.1.2]; exact hlayout.2.2.2.2.1
      have haRange : 1 ≤ newLayout.alignment ∧ newLayout.alignment ≤ 4 := by
        rcases hnewAlignment with h | h <;> omega
      have hpadBound : newLayout.alignment - 1 < UInt32.size := by omega
      have halignWord : UInt32.ofNat newLayout.alignment = alignment := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat_of_lt' (by omega), halignNat]
      have halignMinus :
          (0xFFFFFFFF : UInt32) + alignment =
            UInt32.ofNat (newLayout.alignment - 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hpadBound, halignNat,
          show (0xFFFFFFFF : UInt32).toNat = 4294967295 from rfl]
        omega
      have hnewSizeNat : newSize.toNat = newLayout.size := hlayout.2.1.1
      have hsizeUpper : newLayout.size ≤ 2147483648 - newLayout.alignment :=
        hlayout.2.2.2.1.2.2.2.2.1
      isimp only [BumpHeap] at Hbump
      icases Hbump with
        ⟨Hcursor, Hfrontier, Hauth, Hretired, %ownedPages, Hpages, %hheap⟩
      rcases hheap with
        ⟨hfrontierLow, hfrontierSigned, hcursorZero, hcursorNat, hwf,
          hphysicalFrontier⟩
      have hfrontierBound : frontier < UInt32.size := by omega
      have hsumBound :
          frontier + (newLayout.alignment - 1) < UInt32.size := by omega
      have hsumNat :
          (UInt32.ofNat (frontier + (newLayout.alignment - 1))).toNat =
            frontier + (newLayout.alignment - 1) :=
        UInt32.toNat_ofNat_of_lt' hsumBound
      obtain ⟨base, hbaseDef⟩ :
          ∃ b : UInt32,
            b = UInt32.ofNat (frontier + (newLayout.alignment - 1)) &&&
              ((0 : UInt32) - alignment) := ⟨_, rfl⟩
      have hbaseLe : base.toNat ≤ frontier + (newLayout.alignment - 1) := by
        rw [hbaseDef, UInt32.toNat_and, hsumNat]
        exact Nat.and_le_left
      have hend : base.toNat + newLayout.size < UInt32.size := by omega
      have hnotEnd :=
        classifyBump_oom_end frontier newLayout hsumBound hdecision
      rw [halignWord, ← hbaseDef] at hnotEnd
      have hnotSigned : ¬ (base.toNat + newLayout.size < 2147483648) :=
        fun hsigned => hnotEnd ⟨hend, hsigned⟩
      have hfinishNat :
          (base + newSize).toNat = base.toNat + newLayout.size := by
        rw [UInt32.toNat_add, hnewSizeNat, Nat.mod_eq_of_lt hend]
      have hbaseLeFinish : base ≤ base + newSize := by
        rw [UInt32.le_iff_toNat_le_toNat, hfinishNat]; omega
      have hfinishNegative :
          (base + newSize).toInt32 < (0 : UInt32).toInt32 := by
        simp only [UInt32.toInt32, LT.lt, Int32.lt, Int32.toBitVec]
        rw [BitVec.slt_iff_toInt_lt]
        simp only [BitVec.toInt, Nat.reducePow]
        change (if 2 * (base + newSize).toNat < 4294967296 then
          ((base + newSize).toNat : Int)
          else ((base + newSize).toNat : Int) - 4294967296) < 0
        rw [ite_eq_right (by rw [hfinishNat]; omega)]; omega
      have hfrontierWord :
          (if storedCursor ≠ 0 then storedCursor else heapBase) =
            UInt32.ofNat frontier := by
        split
        · rename_i hnonzero
          apply UInt32.toNat_inj.mp
          rw [hcursorNat hnonzero, UInt32.toNat_ofNat_of_lt' hfrontierBound]
        · rename_i hzero
          simp only [ne_eq, Decidable.not_not] at hzero
          have hfrontierEq := (hcursorZero.mp hzero).2
          apply UInt32.toNat_inj.mp
          simpa only [UInt32.toNat_ofNat_of_lt' hfrontierBound] using hfrontierEq.symm
      have hsumWordEq :
          UInt32.ofNat frontier + UInt32.ofNat (newLayout.alignment - 1) =
            UInt32.ofNat (frontier + (newLayout.alignment - 1)) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hfrontierBound,
          UInt32.toNat_ofNat_of_lt' hpadBound, hsumNat]
        omega
      have hnoUnderflow :
          ¬ (UInt32.ofNat (frontier + (newLayout.alignment - 1)) <
              UInt32.ofNat (newLayout.alignment - 1)) := by
        rw [UInt32.not_lt, UInt32.le_iff_toNat_le_toNat, hsumNat,
          UInt32.toNat_ofNat_of_lt' hpadBound]
        omega
      wasm_twp_pures [twp_block] using [func58PostArithmetic, func58GrowthBody, func58CopyBody,
        List.drop_zero]
      wasm_twp_pures [twp_localGet twp_const twp_add]
      rw [halignMinus]
      wasm_twp_localTee [List.length]
      wasm_twp_pures [twp_const]
      ihave HcursorAt : pointsTo_u32 0 (0 + allocatorCursor) storedCursor $$
          [Hcursor]
      · simp only [UInt32.zero_add]
        iframe
      wasm_twp_bind twp_load32 (address := 0) (offset := allocatorCursor) storedCursor
          (by decide) (by decide) (by decide) (by decide) with HcursorAt => Hcursor
      isimp only [UInt32.zero_add] at Hcursor
      wasm_twp_localTee [List.length]
      wasm_twp_pures [twp_const twp_localGet]
      iapply twp_select (selected := .i32 (UInt32.ofNat frontier)) (by
        by_cases hzero : storedCursor = 0
        · simp [hzero] at hfrontierWord ⊢; exact hfrontierWord.symm
        · simp [hzero] at hfrontierWord ⊢; exact hfrontierWord.symm)
      wasm_twp_pures [twp_add]
      rw [hsumWordEq]
      wasm_twp_localTee [List.length]
      wasm_twp_pures [twp_localGet]
      iapply twp_ltU (result := 0) (by rw [ite_eq_right hnoUnderflow])
      wasm_twp_pures [twp_brIfZero twp_localGet twp_const twp_localGet twp_sub]
      wasm_twp_pures [twp_and]
      rw [← hbaseDef]
      wasm_twp_localTee [List.set]
      wasm_twp_pures [twp_localGet twp_add] rewriting [UInt32.add_comm newSize base]
      wasm_twp_localTee [List.length]
      wasm_twp_pures [twp_localGet]
      iapply twp_ltU (result := 0) (by
        rw [ite_eq_right (UInt32.not_lt.mpr hbaseLeFinish)])
      wasm_twp_pures [twp_brIfZero twp_localGet twp_const]
      iapply twp_ltS (result := 1) (by rw [ite_eq_left hfinishNegative])
      iapply twp_brIf (by decide) (by rfl)
      simp only [List.take_zero, List.nil_append]
      ihave Hbump : BumpHeap heapId storedCursor frontier history $$
          [Hcursor Hfrontier Hauth Hretired Hpages]
      · unfold BumpHeap
        iframe_pureexact ⟨hfrontierLow, hfrontierSigned, hcursorZero, hcursorNat, hwf,
          hphysicalFrontier⟩
      iclose_map_runtime Hruntime with Hmodule Henv
      simp only [Nat.reduceAdd, Nat.reduceSub, List.set, ValueType.zero]
      iapply twp_func58_oom oldPtr oldSize base newSize heapId oldId oldLayout
          oldBytes storedCursor frontier history input output raised
          (base + newSize)
          (UInt32.ofNat (frontier + (newLayout.alignment - 1))) 0
          callerLocals stack code arity remainder controls
          calls s E Φ
      iframe Hruntime Hbump Hblock Hstreams Hcont

end Project.RustHashMap.Func58Proof
