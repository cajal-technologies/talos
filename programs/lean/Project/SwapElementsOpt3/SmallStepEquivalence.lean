import CodeLib.Equivalence
import Project.SwapElements.Address
import Project.SwapElements.SwapSepLogic
import Project.SwapElementsOpt3.Program

/-!
# Authoritative small-step equivalence smoke test

This compares the real unoptimized exported call chain with the optimized
inlined export.  The observation deliberately contains the caller-visible
two-word array and excludes the unoptimized implementation's private scratch
traffic.
-/

namespace Project.SwapElementsOpt3.SmallStepEquivalence

open Iris Iris.ProgramLogic Language.Notation Std
open Wasm
open Wasm.SepLogic
open Wasm.SmallStep

set_option maxHeartbeats 4000000 in
/-- Universal Iris rule for the optimized inlined export on distinct element
addresses. Both bounds checks, both address calculations, and both physical
loads/stores execute through the authoritative small-step semantics. -/
theorem opt3_func0_distinct_smallStep_wp
    [Wasm.SmallStep.WasmSmallStepGS hlc Unit]
    {s : Stuckness} {E : CoPset}
    (ptr len i j : UInt32) (oldA oldB : UInt64)
    (hi : i < len) (hj : j < len)
    (hroomI : ((i <<< (3 % 32)) + ptr).toNat + 8 ≤ 4294967296)
    (hroomJ : ((j <<< (3 % 32)) + ptr).toNat + 8 ≤ 4294967296) :
    let addressI := (i <<< (3 % 32)) + ptr
    let addressJ := (j <<< (3 % 32)) + ptr
    pointsTo_u64 0 addressI oldA ∗ pointsTo_u64 0 addressJ oldB ⊢
    WP (Wasm.SmallStep.Expr.running
      ⟨⟨[.i32 ptr, .i32 len, .i32 i, .i32 j], [.i64 0], []⟩,
        Project.SwapElementsOpt3.func0, 0, [], [], []⟩ :
        Wasm.SmallStep.Expr Unit) @ s; E
      {{ values, ⌜values = []⌝ ∗
        pointsTo_u64 0 addressI oldB ∗ pointsTo_u64 0 addressJ oldA }} := by
  dsimp only
  let addressI := (i <<< (3 % 32)) + ptr
  let addressJ := (j <<< (3 % 32)) + ptr
  have hroomI' : addressI.toNat + 8 ≤ 4294967296 := by simpa [addressI] using hroomI
  have hroomJ' : addressJ.toNat + 8 ≤ 4294967296 := by simpa [addressJ] using hroomJ
  obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7⟩ := UInt32.addSteps8 addressI hroomI'
  obtain ⟨hj1, hj2, hj3, hj4, hj5, hj6, hj7⟩ := UInt32.addSteps8 addressJ hroomJ'
  iintro ⟨HA, HB⟩
  simp only [Project.SwapElementsOpt3.func0]
  wasm_wp_pures [wp_block wp_block wp_localGet wp_localGet]
  wasm_wp_next Wasm.SmallStep.wp_geU (result := 0)
    (by simp [show ¬i ≥ len from not_le_of_gt hi])
  wasm_wp_pures [wp_brIfZero wp_localGet wp_localGet]
  wasm_wp_next Wasm.SmallStep.wp_geU (result := 0)
    (by simp [show ¬j ≥ len from not_le_of_gt hj])
  wasm_wp_pures [wp_brIfZero wp_localGet wp_localGet wp_const wp_shl wp_add wp_localTee]
  simp only [List.set]
  ihave HALater : ▷ pointsTo_u64 0 (addressI + 0) oldA $$ [HA]
  · ilater_rw_exact [UInt32.add_zero] with HA
  wasm_wp_next_bind Wasm.SmallStep.wp_load64 oldA (by simp)
    (by simpa using hi1) (by simpa using hi2) (by simpa using hi3)
    (by simpa using hi4) (by simpa using hi5) (by simpa using hi6)
    (by simpa using hi7) with HALater => HA
  wasm_wp_localSet
  wasm_wp_pures [wp_localGet wp_localGet wp_localGet wp_const wp_shl wp_add wp_localTee]
  simp only [List.set]
  ihave HBLater : ▷ pointsTo_u64 0 (addressJ + 0) oldB $$ [HB]
  · ilater_rw_exact [UInt32.add_zero] with HB
  wasm_wp_next_bind Wasm.SmallStep.wp_load64 oldB (by simp)
    (by simpa using hj1) (by simpa using hj2) (by simpa using hj3)
    (by simpa using hj4) (by simpa using hj5) (by simpa using hj6)
    (by simpa using hj7) with HBLater => HB
  ihave HALater : ▷ pointsTo_u64 0 (addressI + 0) oldA $$ [HA]
  · ilater_rw_exact [UInt32.add_zero] with HA
  wasm_wp_next_bind Wasm.SmallStep.wp_store64 oldA (by simp)
    (by simpa using hi1) (by simpa using hi2) (by simpa using hi3)
    (by simpa using hi4) (by simpa using hi5) (by simpa using hi6)
    (by simpa using hi7) with HALater => HA
  wasm_wp_pures [wp_localGet wp_localGet]
  ihave HBLater : ▷ pointsTo_u64 0 (addressJ + 0) oldB $$ [HB]
  · ilater_rw_exact [UInt32.add_zero] with HB
  wasm_wp_next_bind Wasm.SmallStep.wp_store64 oldB (by simp)
    (by simpa using hj1) (by simpa using hj2) (by simpa using hj3)
    (by simpa using hj4) (by simpa using hj5) (by simpa using hj6)
    (by simpa using hj7) with HBLater => HB
  wasm_wp_return_value
  isplitr_pureexact rfl
  · rw [show (i <<< (3 % 32)) + ptr = addressI by rfl,
      show (j <<< (3 % 32)) + ptr = addressJ by rfl]
    simp only [UInt32.add_zero]
    iframe

/-- Authoritative entry configuration for the optimized export. -/
def opt3ConfigFromStore (wasm : Store Unit)
    (ptr len i j : UInt32) : Wasm.SmallStep.Config Unit :=
  { expr := .running
      ⟨⟨[.i32 ptr, .i32 len, .i32 i, .i32 j], [.i64 0], []⟩,
        Project.SwapElementsOpt3.func0, 0, [], [], []⟩
    store :=
      { runtime := { instances := #[{ module := Project.SwapElementsOpt3.module, host := {} }], entry := ⟨0⟩ }
        wasm := wasm } }

/-- Universal physical-store partial correctness for the optimized export.
The heap footprint owns exactly the two distinct array elements; globals and
all unrelated memory remain framed. -/
theorem opt3_func0_distinct_store_partiallyMeets
    (wasm : Store Unit) (ptr len i j : UInt32)
    (oldA oldB : UInt64)
    (σ : WasmHeapMap (Option UInt8))
    (globalσ : WasmGlobalMap Value)
    (hi : i < len) (hj : j < len)
    (hroomI : ((i <<< (3 % 32)) + ptr).toNat + 8 ≤ 4294967296)
    (hroomJ : ((j <<< (3 % 32)) + ptr).toNat + 8 ≤ 4294967296)
    (hagree : heapAgreesWithMem σ (storeResolve (opt3ConfigFromStore wasm ptr len i j).store))
    (hinBounds : heapAddressesInBounds σ (storeResolve (opt3ConfigFromStore wasm ptr len i j).store))
    (hglobals : globalHeapAgrees globalσ wasm.globals)
    (hresources : ∀ [WasmHeapGS Unit],
      ([∗map] address ↦ value ∈ σ,
        pointsTo (GF := WasmHeapGF Unit) (H := WasmHeapMap)
          address (DFrac.own 1) value) ⊢
      pointsTo_u64 0 ((i <<< (3 % 32)) + ptr) oldA ∗
      pointsTo_u64 0 ((j <<< (3 % 32)) + ptr) oldB) :
    Wasm.SmallStep.PartiallyMeets
      (opt3ConfigFromStore wasm ptr len i j)
      (fun values store =>
        values = [] ∧
          store.wasm.mem.read64 ((i <<< (3 % 32)) + ptr) = oldB ∧
          store.wasm.mem.read64 ((j <<< (3 % 32)) + ptr) = oldA) := by
  let addressI := (i <<< (3 % 32)) + ptr
  let addressJ := (j <<< (3 % 32)) + ptr
  have hroomI' : addressI.toNat + 8 ≤ 4294967296 := by simpa [addressI] using hroomI
  have hroomJ' : addressJ.toNat + 8 ≤ 4294967296 := by simpa [addressJ] using hroomJ
  obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7⟩ := UInt32.addSteps8 addressI hroomI'
  obtain ⟨hj1, hj2, hj3, hj4, hj5, hj6, hj7⟩ := UInt32.addSteps8 addressJ hroomJ'
  apply
    Wasm.SmallStep.wasm_smallStep_heap_globals_runtime_store_partiallyMeets
      (α := Unit) (σ := σ) (globalσ := globalσ)
  · exact hagree
  · exact hinBounds
  · exact hglobals
  · simp only [opt3ConfigFromStore]; decide
  · intro gs legacyPages
    iintro ⟨Hheap, Hglobals, Hruntime, _Henv⟩
    ihave ⟨HA, HB⟩ := hresources $$ Hheap
    have hpost : ∀ values : List Value,
        (iprop% ⌜values = []⌝ ∗
          pointsTo_u64 0 addressI oldB ∗ pointsTo_u64 0 addressJ oldA) ⊢
        (iprop% ∀ (store : Wasm.SmallStep.MachineStore Unit)
            (_observations : List Wasm.SmallStep.StepKind),
          stateInterp (GF := WasmHeapGF Unit) store 0 [] 0 -∗
          ⌜values = [] ∧ store.wasm.mem.read64 addressI = oldB ∧
            store.wasm.mem.read64 addressJ = oldA⌝) := by
      intro values
      iintro ⟨%hvalues, HA, HB⟩ %store %_observations Hstate
      imod Wasm.SmallStep.stateInterp_pointsTo_u64_facts_frame
        store 0 [] 0 addressI oldB hi1 hi2 hi3 hi4 hi5 hi6 hi7 $$
          [$Hstate $HA] with ⟨Hstate, _HA, %HfactsI⟩
      imod Wasm.SmallStep.stateInterp_pointsTo_u64_facts
        store 0 [] 0 addressJ oldA hj1 hj2 hj3 hj4 hj5 hj6 hj7 $$
          [$Hstate $HB] with %HfactsJ
      ipureexact ⟨hvalues, HfactsI.1, HfactsJ.1⟩
    iclear Hglobals Hruntime
    iapply wp_mono hpost
    simp only [opt3ConfigFromStore]
    iapply opt3_func0_distinct_smallStep_wp
      ptr len i j oldA oldB hi hj hroomI hroomJ
    iframe

/-- Symbolic finite termination of the optimized straight-line happy path.
This is deliberately separate from the Iris rule: it supplies totality while
the Iris proof supplies the physical-memory postcondition. -/
theorem opt3_func0_terminates
    (wasm : Store Unit) (ptr len i j : UInt32)
    (hi : i < len) (hj : j < len)
    (hboundI :
      ((i <<< (3 % 32)) + ptr).toNat + 8 ≤ wasm.mem.pages * 65536)
    (hboundJ :
      ((j <<< (3 % 32)) + ptr).toNat + 8 ≤ wasm.mem.pages * 65536) :
    Wasm.SmallStep.TerminatesWith
      (opt3ConfigFromStore wasm ptr len i j)
      (fun values _store => values = []) := by
  simp only [opt3ConfigFromStore, Project.SwapElementsOpt3.func0]
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.block
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.block
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.geU (result := 0) (by simp [not_le_of_gt hi]))
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.brIfZero
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.geU (result := 0) (by simp [not_le_of_gt hj]))
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.brIfZero
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.const
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.shl
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.add
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localTee rfl)
  simp only [List.set]
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.load64 rfl (by simpa using hboundI))
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localSet rfl)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
    List.set]
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.const
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.shl
  apply Wasm.SmallStep.TerminatesWith.prepend Wasm.SmallStep.Step.add
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localTee rfl)
  simp only [List.set]
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.load64 rfl (by simpa using hboundJ))
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.store64 rfl (by simpa using hboundI))
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.localGet rfl)
  apply Wasm.SmallStep.TerminatesWith.prepend
    (Wasm.SmallStep.Step.store64 rfl (by
      simpa [Wasm.SmallStep.setMemory_eq] using hboundJ))
  apply Wasm.SmallStep.TerminatesWith.prepend
    Wasm.SmallStep.Step.returnFromFunction
  simp only [List.take_zero, List.nil_append]; exact ⟨[], [], _, .refl _, rfl⟩

/-- Universal total correctness for the optimized distinct-index export,
obtained by combining its explicit finite trace with its Iris physical-store
partial correctness theorem. -/
theorem opt3_func0_distinct_store_terminatesWith
    (wasm : Store Unit) (ptr len i j : UInt32)
    (oldA oldB : UInt64)
    (σ : WasmHeapMap (Option UInt8))
    (globalσ : WasmGlobalMap Value)
    (hi : i < len) (hj : j < len)
    (hboundI :
      ((i <<< (3 % 32)) + ptr).toNat + 8 ≤ wasm.mem.pages * 65536)
    (hboundJ :
      ((j <<< (3 % 32)) + ptr).toNat + 8 ≤ wasm.mem.pages * 65536)
    (hroomI : ((i <<< (3 % 32)) + ptr).toNat + 8 ≤ 4294967296)
    (hroomJ : ((j <<< (3 % 32)) + ptr).toNat + 8 ≤ 4294967296)
    (hagree : heapAgreesWithMem σ (storeResolve (opt3ConfigFromStore wasm ptr len i j).store))
    (hinBounds : heapAddressesInBounds σ (storeResolve (opt3ConfigFromStore wasm ptr len i j).store))
    (hglobals : globalHeapAgrees globalσ wasm.globals)
    (hresources : ∀ [WasmHeapGS Unit],
      ([∗map] address ↦ value ∈ σ,
        pointsTo (GF := WasmHeapGF Unit) (H := WasmHeapMap)
          address (DFrac.own 1) value) ⊢
      pointsTo_u64 0 ((i <<< (3 % 32)) + ptr) oldA ∗
      pointsTo_u64 0 ((j <<< (3 % 32)) + ptr) oldB) :
    Wasm.SmallStep.TerminatesWith
      (opt3ConfigFromStore wasm ptr len i j)
      (fun values store =>
        values = [] ∧
          store.wasm.mem.read64 ((i <<< (3 % 32)) + ptr) = oldB ∧
          store.wasm.mem.read64 ((j <<< (3 % 32)) + ptr) = oldA) := by
  apply Wasm.SmallStep.TerminatesWith.of_termination_and_partial
    ((opt3_func0_terminates wasm ptr len i j hi hj hboundI hboundJ).mono
      (fun _ _ _ => trivial))
  exact opt3_func0_distinct_store_partiallyMeets
    wasm ptr len i j oldA oldB σ globalσ hi hj hroomI hroomJ
    hagree hinBounds hglobals hresources

set_option maxHeartbeats 4000000 in
/-- Universal Iris rule for the optimized inlined export when both indices
name the same element. The one cell is lent to each access in turn; the
exchange is the identity, so the cell keeps its original value. -/
theorem opt3_func0_alias_smallStep_wp
    [Wasm.SmallStep.WasmSmallStepGS hlc Unit]
    {s : Stuckness} {E : CoPset}
    (ptr len i : UInt32) (old : UInt64)
    (hi : i < len)
    (hroom : ((i <<< (3 % 32)) + ptr).toNat + 8 ≤ 4294967296) :
    let address := (i <<< (3 % 32)) + ptr
    pointsTo_u64 0 address old ⊢
    WP (Wasm.SmallStep.Expr.running
      ⟨⟨[.i32 ptr, .i32 len, .i32 i, .i32 i], [.i64 0], []⟩,
        Project.SwapElementsOpt3.func0, 0, [], [], []⟩ :
        Wasm.SmallStep.Expr Unit) @ s; E
      {{ values, ⌜values = []⌝ ∗ pointsTo_u64 0 address old }} := by
  dsimp only
  let address := (i <<< (3 % 32)) + ptr
  have hroom' : address.toNat + 8 ≤ 4294967296 := by simpa [address] using hroom
  obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7⟩ := UInt32.addSteps8 address hroom'
  iintro HA
  simp only [Project.SwapElementsOpt3.func0]
  wasm_wp_pures [wp_block wp_block wp_localGet wp_localGet]
  wasm_wp_next Wasm.SmallStep.wp_geU (result := 0)
    (by simp [show ¬i ≥ len from not_le_of_gt hi])
  wasm_wp_pures [wp_brIfZero wp_localGet wp_localGet]
  wasm_wp_next Wasm.SmallStep.wp_geU (result := 0)
    (by simp [show ¬i ≥ len from not_le_of_gt hi])
  wasm_wp_pures [wp_brIfZero wp_localGet wp_localGet wp_const wp_shl wp_add wp_localTee]
  simp only [List.set]
  ihave HALater : ▷ pointsTo_u64 0 (address + 0) old $$ [HA]
  · ilater_rw_exact [UInt32.add_zero] with HA
  wasm_wp_next_bind Wasm.SmallStep.wp_load64 old (by simp)
    (by simpa using hi1) (by simpa using hi2) (by simpa using hi3)
    (by simpa using hi4) (by simpa using hi5) (by simpa using hi6)
    (by simpa using hi7) with HALater => HA
  wasm_wp_localSet
  wasm_wp_pures [wp_localGet wp_localGet wp_localGet wp_const wp_shl wp_add wp_localTee]
  simp only [List.set]
  ihave HBLater : ▷ pointsTo_u64 0 (address + 0) old $$ [HA]
  · ilater_rw_exact [UInt32.add_zero] with HA
  wasm_wp_next_bind Wasm.SmallStep.wp_load64 old (by simp)
    (by simpa using hi1) (by simpa using hi2) (by simpa using hi3)
    (by simpa using hi4) (by simpa using hi5) (by simpa using hi6)
    (by simpa using hi7) with HBLater => HA
  ihave HALater : ▷ pointsTo_u64 0 (address + 0) old $$ [HA]
  · ilater_rw_exact [UInt32.add_zero] with HA
  wasm_wp_next_bind Wasm.SmallStep.wp_store64 old (by simp)
    (by simpa using hi1) (by simpa using hi2) (by simpa using hi3)
    (by simpa using hi4) (by simpa using hi5) (by simpa using hi6)
    (by simpa using hi7) with HALater => HA
  wasm_wp_pures [wp_localGet wp_localGet]
  ihave HBLater : ▷ pointsTo_u64 0 (address + 0) old $$ [HA]
  · ilater_rw_exact [UInt32.add_zero] with HA
  wasm_wp_next_bind Wasm.SmallStep.wp_store64 old (by simp)
    (by simpa using hi1) (by simpa using hi2) (by simpa using hi3)
    (by simpa using hi4) (by simpa using hi5) (by simpa using hi6)
    (by simpa using hi7) with HBLater => HA
  wasm_wp_return_value
  isplitr_pureexact rfl
  · rw [show (i <<< (3 % 32)) + ptr = address by rfl]
    simp only [UInt32.add_zero]
    iframe

set_option maxHeartbeats 4000000 in
/-- Whole-array total correctness for the optimized export, the analogue of
`func4_store_terminatesWith_array`. The caller's slice is a single
`array64At` resource; both the distinct-index and the aliased-index cases are
covered, and the observation is the whole `Mem.readWords64` of the slice. -/
theorem opt3_func0_store_terminatesWith_array
    (wasm : Store Unit) (ptr len i j : UInt32)
    (xs : List UInt64)
    (σ : WasmHeapMap (Option UInt8))
    (globalσ : WasmGlobalMap Value)
    (hlen : xs.length = len.toNat)
    (hi : i < len) (hj : j < len)
    (hroom : ptr.toNat + 8 * xs.length < UInt32.size)
    (hbound : ptr.toNat + 8 * xs.length ≤ wasm.mem.pages * 65536)
    (hagree : heapAgreesWithMem σ
      (storeResolve (opt3ConfigFromStore wasm ptr len i j).store))
    (hinBounds : heapAddressesInBounds σ
      (storeResolve (opt3ConfigFromStore wasm ptr len i j).store))
    (hglobals : globalHeapAgrees globalσ wasm.globals)
    (hresources : ∀ [WasmHeapGS Unit],
      ([∗map] address ↦ value ∈ σ,
        pointsTo (GF := WasmHeapGF Unit) (H := WasmHeapMap)
          address (DFrac.own 1) value) ⊢
      array64At 0 ptr xs) :
    Wasm.SmallStep.TerminatesWith
      (opt3ConfigFromStore wasm ptr len i j)
      (fun values store =>
        values = [] ∧
          Mem.readWords64 store.wasm.mem ptr xs.length =
            (xs.set i.toNat (xs.getD j.toNat 0)).set j.toNat (xs.getD i.toNat 0)) := by
  have hi' : i.toNat < xs.length := by rw [hlen]; exact_mod_cast hi
  have hj' : j.toNat < xs.length := by rw [hlen]; exact_mod_cast hj
  -- Bridge: `array64At` addresses are `ptr + 8 * k`; the WP rules use
  -- `(k <<< 3) + ptr`.
  have haddrI : ptr + 8 * i = (i <<< (3 % 32 : UInt32)) + ptr :=
    (Project.SwapElements.Spec.elemAddr_of_shl ptr i).symm
  have haddrJ : ptr + 8 * j = (j <<< (3 % 32 : UInt32)) + ptr :=
    (Project.SwapElements.Spec.elemAddr_of_shl ptr j).symm
  have haddr_toNat_I : ((i <<< (3 % 32 : UInt32)) + ptr).toNat = ptr.toNat + 8 * i.toNat := by
    rw [Project.SwapElements.Spec.elemAddr_of_shl]
    exact Project.SwapElements.Spec.elemAddr_toNat ptr i (by simp only [UInt32.size] at hroom; omega)
  have haddr_toNat_J : ((j <<< (3 % 32 : UInt32)) + ptr).toNat = ptr.toNat + 8 * j.toNat := by
    rw [Project.SwapElements.Spec.elemAddr_of_shl]
    exact Project.SwapElements.Spec.elemAddr_toNat ptr j (by simp only [UInt32.size] at hroom; omega)
  have hroomI : ((i <<< (3 % 32 : UInt32)) + ptr).toNat + 8 ≤ 4294967296 := by
    rw [haddr_toNat_I]; simp only [UInt32.size] at hroom; omega
  have hroomJ : ((j <<< (3 % 32 : UInt32)) + ptr).toNat + 8 ≤ 4294967296 := by
    rw [haddr_toNat_J]; simp only [UInt32.size] at hroom; omega
  have hboundI : ((i <<< (3 % 32 : UInt32)) + ptr).toNat + 8 ≤ wasm.mem.pages * 65536 := by
    rw [haddr_toNat_I]; omega
  have hboundJ : ((j <<< (3 % 32 : UInt32)) + ptr).toNat + 8 ≤ wasm.mem.pages * 65536 := by
    rw [haddr_toNat_J]; omega
  have hpartial : Wasm.SmallStep.PartiallyMeets (opt3ConfigFromStore wasm ptr len i j)
      (fun values store =>
        values = [] ∧
          Mem.readWords64 store.wasm.mem ptr xs.length =
            (xs.set i.toNat (xs.getD j.toNat 0)).set j.toNat (xs.getD i.toNat 0)) := by
    apply wasm_smallStep_heap_globals_runtime_store_partiallyMeets
      (α := Unit) (σ := σ) (globalσ := globalσ)
    · exact hagree
    · exact hinBounds
    · exact hglobals
    · simp only [opt3ConfigFromStore]; decide
    · intro gs _legacyPages
      iintro ⟨Hheap, Hglobals, Hruntime, _Henv⟩
      ihave Harray := hresources $$ Hheap
      iclear Hglobals Hruntime
      by_cases hij : i = j
      · -- aliased index: one cell, read and written through both accesses
        subst hij
        ihave ⟨Hcell, Hback⟩ := array64At_get 0 ptr xs i.toNat hi' $$ Harray
        ihave Hcell' : pointsTo_u64 0 ((i <<< (3 % 32 : UInt32)) + ptr) xs[i.toNat] $$ [Hcell]
        · irw_exact [show ptr + 8 * UInt32.ofNat i.toNat = (i <<< (3 % 32 : UInt32)) + ptr from
            by rw [UInt32.ofNat_toNat]; exact haddrI] with Hcell
        have hpost : ∀ values : List Value,
            (iprop% (pointsTo_u64 0 (ptr + 8 * UInt32.ofNat i.toNat) xs[i.toNat] -∗
                array64At 0 ptr xs) ∗
              ⌜values = []⌝ ∗
              pointsTo_u64 0 ((i <<< (3 % 32 : UInt32)) + ptr) xs[i.toNat]) ⊢
            (iprop% ∀ (store : MachineStore Unit)
                (_observations : List StepKind),
              stateInterp (GF := WasmHeapGF Unit) store 0 [] 0 -∗
              ⌜values = [] ∧
                Mem.readWords64 store.wasm.mem ptr xs.length =
                  (xs.set i.toNat (xs.getD i.toNat 0)).set i.toNat (xs.getD i.toNat 0)⌝) := by
          intro values
          iintro ⟨Hback_after, %hvalues, Hcell_after⟩
            %store %_observations Hstate
          ihave Hcell_conv : pointsTo_u64 0 (ptr + 8 * UInt32.ofNat i.toNat) xs[i.toNat] $$ [Hcell_after]
          · irw_exact [show ptr + 8 * UInt32.ofNat i.toNat = (i <<< (3 % 32 : UInt32)) + ptr from
                by rw [UInt32.ofNat_toNat]; exact haddrI] with Hcell_after
          ihave Harray_restored := Hback_after $$ Hcell_conv
          imod array64At_words store 0 [] 0 ptr xs hroom $$
            [$Hstate $Harray_restored] with ⟨_Hstate, _Harray, %hread⟩
          have heq : (xs.set i.toNat (xs.getD i.toNat 0)).set i.toNat (xs.getD i.toNat 0) = xs :=
            by simp [List.getD, hi', List.set_getElem_self]
          ipureintro
          exact ⟨hvalues, hread.trans heq.symm⟩
        iapply wp_mono hpost
        iapply wp_frame_l
        isplitl [Hback]
        · iexact Hback
        · simp only [opt3ConfigFromStore]
          iapply opt3_func0_alias_smallStep_wp ptr len i xs[i.toNat] hi hroomI
          iframe
      · -- distinct indices: the array's two cells are framed through the rule
        have hij' : i.toNat ≠ j.toNat := fun h => hij (UInt32.toNat_inj.mp h)
        ihave ⟨HA, HB, Hback⟩ :=
          array64At_swap_focus 0 ptr xs i.toNat j.toNat hi' hj' hij' $$ Harray
        ihave HA' : pointsTo_u64 0 ((i <<< (3 % 32 : UInt32)) + ptr) xs[i.toNat] $$ [HA]
        · irw_exact [show ptr + 8 * UInt32.ofNat i.toNat = (i <<< (3 % 32 : UInt32)) + ptr from
            by rw [UInt32.ofNat_toNat]; exact haddrI] with HA
        ihave HB' : pointsTo_u64 0 ((j <<< (3 % 32 : UInt32)) + ptr) xs[j.toNat] $$ [HB]
        · irw_exact [show ptr + 8 * UInt32.ofNat j.toNat = (j <<< (3 % 32 : UInt32)) + ptr from
            by rw [UInt32.ofNat_toNat]; exact haddrJ] with HB
        ispecialize Hback $$ %xs[j.toNat] %xs[i.toNat]
        have hpost : ∀ values : List Value,
            (iprop% (pointsTo_u64 0 ((i <<< (3 % 32 : UInt32)) + ptr) xs[j.toNat] ∗
                pointsTo_u64 0 ((j <<< (3 % 32 : UInt32)) + ptr) xs[i.toNat] -∗
                array64At 0 ptr (xs.set i.toNat xs[j.toNat] |>.set j.toNat xs[i.toNat])) ∗
              ⌜values = []⌝ ∗
              pointsTo_u64 0 ((i <<< (3 % 32 : UInt32)) + ptr) xs[j.toNat] ∗
              pointsTo_u64 0 ((j <<< (3 % 32 : UInt32)) + ptr) xs[i.toNat]) ⊢
            (iprop% ∀ (store : MachineStore Unit)
                (_observations : List StepKind),
              stateInterp (GF := WasmHeapGF Unit) store 0 [] 0 -∗
              ⌜values = [] ∧
                Mem.readWords64 store.wasm.mem ptr xs.length =
                  (xs.set i.toNat (xs.getD j.toNat 0)).set j.toNat (xs.getD i.toNat 0)⌝) := by
          intro values
          iintro ⟨Hback_after, %hvalues, HA_after, HB_after⟩
            %store %_observations Hstate
          ihave Harray_restored := Hback_after $$ [HA_after HB_after]
          · iframe
          have hfit' : ptr.toNat + 8 *
              (xs.set i.toNat xs[j.toNat] |>.set j.toNat xs[i.toNat]).length < UInt32.size :=
            by simp only [List.length_set]; exact hroom
          imod array64At_words store 0 [] 0 ptr
              (xs.set i.toNat xs[j.toNat] |>.set j.toNat xs[i.toNat]) hfit' $$
            [$Hstate $Harray_restored] with ⟨_Hstate, _Harray, %hread⟩
          ipureintro
          refine ⟨hvalues, ?_⟩
          simp only [List.length_set] at hread
          simp only [show xs[j.toNat] = xs.getD j.toNat 0 from by simp [List.getD, hj'],
                     show xs[i.toNat] = xs.getD i.toNat 0 from by simp [List.getD, hi']] at hread
          exact hread
        iapply wp_mono hpost
        iapply wp_frame_l
        isplitl [Hback]
        · irw_exact [show (i <<< (3 % 32 : UInt32)) + ptr = ptr + 8 * UInt32.ofNat i.toNat from
              by rw [UInt32.ofNat_toNat]; exact haddrI.symm,
            show (j <<< (3 % 32 : UInt32)) + ptr = ptr + 8 * UInt32.ofNat j.toNat from
              by rw [UInt32.ofNat_toNat]; exact haddrJ.symm] with Hback
        · simp only [opt3ConfigFromStore]
          iapply opt3_func0_distinct_smallStep_wp
            ptr len i j xs[i.toNat] xs[j.toNat] hi hj hroomI hroomJ
          iframe
  apply Wasm.SmallStep.TerminatesWith.of_termination_and_partial
    ((opt3_func0_terminates wasm ptr len i j hi hj hboundI hboundJ).mono
      (fun _ _ _ => trivial))
  exact hpartial

/-- The module's initial Wasm store with array `xs` written at byte offset
`ptr`. The optimized build's initial store has no scratch cells to keep
disjoint from the array. -/
def opt3InitialStore (ptr : UInt32) (xs : List UInt64) : Store Unit :=
  { (Project.SwapElementsOpt3.«module».initialStore : Store Unit) with
    mem := Mem.writeWords64
      (Project.SwapElementsOpt3.«module».initialStore : Store Unit).mem ptr xs }

/-- Whole-array export bridge for the optimized build: the initial store with
`xs` pre-written at `ptr` terminates with `Mem.readWords64` equal to the
swapped list. No Iris witnesses are required from the caller. -/
theorem opt3_initialStore_terminatesWith_array
    (ptr len i j : UInt32) (xs : List UInt64)
    (hlen : xs.length = len.toNat)
    (hi : i < len) (hj : j < len)
    (hroom : ptr.toNat + 8 * xs.length < UInt32.size)
    (hpages : ptr.toNat + 8 * xs.length ≤
        (Project.SwapElementsOpt3.«module».initialStore : Store Unit).mem.pages * 65536) :
    Wasm.SmallStep.TerminatesWith
      (opt3ConfigFromStore (opt3InitialStore ptr xs) ptr len i j)
      (fun values store =>
        values = [] ∧
          Mem.readWords64 store.wasm.mem ptr xs.length =
            (xs.set i.toNat (xs.getD j.toNat 0)).set j.toNat (xs.getD i.toNat 0)) := by
  set initialMem := (Project.SwapElementsOpt3.«module».initialStore : Store Unit).mem with hinitialMem
  set wasm : Store Unit := opt3InitialStore ptr xs
  have hresolve_eq : (fun id : Nat =>
          if id = 0 then some (Mem.writeWords64 initialMem ptr xs) else none) =
      storeResolve (opt3ConfigFromStore wasm ptr len i j).store :=
    singleMemoryResolve_eq_storeResolve _
      (Mem.writeWords64 initialMem ptr xs)
      (by simp [opt3ConfigFromStore, wasm, opt3InitialStore, hinitialMem])
      (by change (Project.SwapElementsOpt3.«module».initialStore (α := Unit)).extraMems = []; decide +kernel)
  apply opt3_func0_store_terminatesWith_array wasm ptr len i j xs
    (heap64Aux ∅ ptr xs) Project.SwapElements.SwapSepLogic.func4ExampleGlobals hlen hi hj hroom
  · change ptr.toNat + 8 * xs.length ≤ (Mem.writeWords64 initialMem ptr xs).pages * 65536
    rw [Mem.writeWords64_pages]; exact hpages
  · rw [← hresolve_eq]
    exact heap64Aux_agrees ∅ initialMem ptr xs (heapAgreesWithMem_empty _) hroom
  · rw [← hresolve_eq]
    exact heap64Aux_inBounds ∅ initialMem ptr xs (heapAddressesInBounds_empty _) hroom hpages
  · have hwasm : wasm.globals = (Project.SwapElementsOpt3.«module».initialStore : Store Unit).globals := by
      simp [wasm, opt3InitialStore]
    rw [hwasm]
    exact globalHeapAgrees_singleton (by decide +kernel)
  · intro _gs
    have hdisjoint : ∀ (address : MemoryKey) (byte : Option UInt8),
        get? (∅ : WasmHeapMap (Option UInt8)) address = some byte →
        address.addr.toNat < ptr.toNat := by
      intro address byte h
      rw [get?_empty] at h
      cases h
    iintro Hbytes
    ihave ⟨Harray, _Hempty⟩ :=
      heap64Aux_pointsTo (∅ : WasmHeapMap (Option UInt8)) ptr xs hdisjoint hroom $$ Hbytes
    iexact Harray

abbrev opt0ExampleConfig : Wasm.SmallStep.Config Unit :=
  Project.SwapElements.SwapSepLogic.func4ExampleConfig

/-- The optimized export on the same physical Wasm store and arguments as the
unoptimized two-element example. -/
def opt3ExampleConfig : Wasm.SmallStep.Config Unit :=
  { expr := .running
      ⟨⟨[.i32 0, .i32 2, .i32 0, .i32 1], [.i64 0], []⟩,
        Project.SwapElementsOpt3.func0, 0, [], [], []⟩
    store :=
      { runtime :=
          { instances := #[{ module := Project.SwapElementsOpt3.module, host := {} }]
            entry := ⟨0⟩ }
        wasm := opt0ExampleConfig.store.wasm } }

/-- Caller-visible array observation. Private scratch and spill locations are
intentionally absent. -/
def arrayObservation (store : Wasm.SmallStep.MachineStore Unit) :
    UInt64 × UInt64 :=
  (store.wasm.mem.read64 0, store.wasm.mem.read64 8)

theorem opt0Example_terminates_with_observation :
    Wasm.SmallStep.TerminatesWith opt0ExampleConfig
      (fun values store =>
        values = [] ∧ arrayObservation store = (22, 11)) := by
  apply Wasm.SmallStep.TerminatesWith.of_termination_and_partial
    (Project.SwapElements.SwapSepLogic.func4Example_terminates.mono
      (fun _ _ _ => trivial))
  intro trace values store execution
  have h :=
    Project.SwapElements.SwapSepLogic.func4Example_store_smallStep
      trace values store execution
  exact ⟨h.1, Prod.ext h.2.1 h.2.2⟩

theorem opt3Example_terminates_with_observation :
    Wasm.SmallStep.TerminatesWith opt3ExampleConfig
      (fun values store =>
        values = [] ∧ arrayObservation store = (22, 11)) := by
  apply Wasm.SmallStep.runSteps_checked_terminates (fuel := 100)
    (fun values store =>
      (values == []) && (arrayObservation store == (22, 11)))
  · decide +kernel
  · intro values store h
    simpa [Bool.and_eq_true] using h

/-- The two actual generated exports have exactly the same terminal outcomes
under the caller-visible array observation for the concrete regression. -/
theorem example_observationally_equivalent :
    Wasm.SmallStep.ObservationallyEquivOn
      opt0ExampleConfig opt3ExampleConfig arrayObservation :=
  Wasm.SmallStep.ObservationallyEquivOn.of_common_outcome
    opt0Example_terminates_with_observation
    opt3Example_terminates_with_observation

end Project.SwapElementsOpt3.SmallStepEquivalence
