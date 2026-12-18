import CodeLib.SepLogic.SmallStepOutcomeAdequacy

/-!
# Total outcome adequacy at an explicit heap frontier

Thin wrappers around the cap-aware frontier frontends in
`CodeLib.SepLogic.SmallStepOutcomeAdequacy`, initializing an empty cap map
and exposing `heapFrontierOwn frontier` and `memoryPagesOwn pages`.
-/

namespace Wasm.SmallStep

open Iris OFE COFE BI Iris.BI Iris.Algebra Iris.ProgramLogic
  Language.Notation Std FromMathlib LawfulSet
open Wasm.SepLogic
open scoped Outcome

/-- Outcome-valued total-WP initialization at an explicit heap frontier. -/
theorem wasm_smallStep_heap_globals_runtime_host_stronglyNormalizing_outcome_frontier
    [WasmSmallStepGpreS α]
    (config : Config α)
    (σ : WasmHeapMap (Option UInt8))
    (globalσ : WasmGlobalMap Value)
    (frontier : Nat)
    (Φ : ObservableOutcome → IProp (WasmHeapGF α))
    (hagree : heapAgreesWithMem σ (storeResolve config.store))
    (hinBounds : heapAddressesInBounds σ (storeResolve config.store))
    (hbelow : HeapBelow σ frontier)
    (hglobals : globalHeapAgrees globalσ config.store.wasm.globals)
    (hwf : config.store.runtime.entry.id < config.store.runtime.instances.size)
    (htwp : ∀ (hlc : HasLC) [WasmSmallStepGS hlc α] [WasmMemoryPagesLegacy α],
      (([∗map] address ↦ value ∈ σ,
          pointsTo (GF := WasmHeapGF α) (H := WasmHeapMap)
            address (DFrac.own 1) value) ∗
        ([∗map] index ↦ value ∈ globalσ,
          globalPointsTo index value) ∗
        runtimeModuleOwn config.store.runtime.entry
            config.store.runtime.currentModule ∗
        hostEnvOwn config.store.runtime.entry.id
            config.store.runtime.currentHost ∗
        hostStateOwn config.store.wasm.host ∗
        heapFrontierOwn frontier ∗
        memoryPagesOwn config.store.wasm.mem.pages) ⊢
        WP config.expr @ Stuckness.NotStuck; ⊤ [{ Φ }]) :
    StronglyNormalizing
      (@ExprErasedStep (Expr α) (MachineStore α) StepKind
        ObservableOutcome outcomeLanguage)
      (config.expr, config.store) := by
  apply wasm_smallStep_heap_globals_runtime_host_stronglyNormalizing_outcome_at_caps
      config σ globalσ ∅ frontier Φ hagree hinBounds hbelow
      (capHeapAgrees_empty _ _) hglobals hwf
  intro hlc gs legacyPages
  iintro ⟨Hheap, Hglobals, Hruntime, Henv, Hhost, Hfrontier, Hpages, _⟩
  iapply_frame htwp hlc using [Hheap Hglobals Hruntime Henv Hhost Hfrontier Hpages]

/-- Frontier-aware store-sensitive total adequacy for outcome-valued Wasm proofs. -/
theorem wasm_smallStep_heap_globals_runtime_host_store_terminatesWithOutcome_frontier
    [WasmSmallStepGpreS α]
    (config : Config α)
    (σ : WasmHeapMap (Option UInt8))
    (globalσ : WasmGlobalMap Value)
    (frontier : Nat)
    (post : ObservableOutcome → MachineStore α → Prop)
    (hagree : heapAgreesWithMem σ (storeResolve config.store))
    (hinBounds : heapAddressesInBounds σ (storeResolve config.store))
    (hbelow : HeapBelow σ frontier)
    (hglobals : globalHeapAgrees globalσ config.store.wasm.globals)
    (hwf : config.store.runtime.entry.id < config.store.runtime.instances.size)
    (htwp : ∀ (hlc : HasLC) [WasmSmallStepGS hlc α] [WasmMemoryPagesLegacy α],
      (([∗map] address ↦ value ∈ σ,
          pointsTo (GF := WasmHeapGF α) (H := WasmHeapMap)
            address (DFrac.own 1) value) ∗
        ([∗map] index ↦ value ∈ globalσ,
          globalPointsTo index value) ∗
        runtimeModuleOwn config.store.runtime.entry
            config.store.runtime.currentModule ∗
        hostEnvOwn config.store.runtime.entry.id
            config.store.runtime.currentHost ∗
        hostStateOwn config.store.wasm.host ∗
        heapFrontierOwn frontier ∗
        memoryPagesOwn config.store.wasm.mem.pages) ⊢
        WP config.expr @ Stuckness.NotStuck; ⊤
          [{ outcome,
            ∀ (store : MachineStore α) (_observations : List StepKind),
              stateInterp (GF := WasmHeapGF α) store 0 [] 0 -∗
              ⌜post outcome store⌝ }]) :
    TerminatesWithOutcome config post := by
  apply wasm_smallStep_heap_globals_runtime_host_store_terminatesWithOutcome_at_caps
      config σ globalσ ∅ frontier post hagree hinBounds hbelow
      (capHeapAgrees_empty _ _) hglobals hwf
  intro hlc gs legacyPages
  iintro ⟨Hheap, Hglobals, Hruntime, Henv, Hhost, Hfrontier, Hpages, _⟩
  iapply_frame htwp hlc using [Hheap Hglobals Hruntime Henv Hhost Hfrontier Hpages]

end Wasm.SmallStep
