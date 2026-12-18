import Project.RustHashMap.Adequacy

/-!
# A kernel-checked success run of `map_len`

The public contracts in `Project.RustHashMap.Spec` accept the allocator's
out-of-memory trap as an alternative outcome.  This file gives one concrete
run, checked by the kernel, where that trap does not occur.  On the empty
map, `map_len` returns normally and writes a zero length.  This shows that the
out-of-memory disjunct of the public contract is not the only reachable
outcome.  It says nothing about other inputs.

The fuel belongs only to the proof; the statements are fuel-free.
-/

namespace Project.RustHashMap.Checks

open Wasm Wasm.SmallStep

/-- `map_len` on the empty map returns normally and writes a zero length.
The allocator's out-of-memory trap does not occur on this input. -/
theorem mapLen_empty_returns :
    Universal.RunsExportOutcome Project.RustHashMap.«module» "map_len"
      (ExportCall.ofHost Project.RustHashMap.«module»
        (Universal.State.ofInput [0, 0, 0, 0]))
      (fun observed =>
        StdioContract.ReturnsOutput ⟨observed.outcome, observed.final.host⟩
          [0, 0, 0, 0]) := by
  refine ⟨_, Adequacy.startExportConfig_len [0, 0, 0, 0], ?_⟩
  have run := runSteps_checked_terminates (fuel := 758)
    (config := Adequacy.entryConfig 22 [0, 0, 0, 0])
    (fun values store =>
      values.isEmpty && store.wasm.host.stdio.output == [0, 0, 0, 0])
    (post := fun values store =>
      values = [] ∧ store.wasm.host.stdio.output = [0, 0, 0, 0])
    (by decide +kernel)
    (by intro values store h; simpa using h)
  obtain ⟨trace, values, store, steps, rfl, output⟩ := run
  exact ⟨trace, .done [], store, steps, rfl, output⟩

/-- On the empty map, the run of `map_len` returns normally and writes a zero
length.  It does not end with the allocator's out-of-memory trap. -/
theorem mapLen_empty_returns_not_oom :
    Universal.RunsExportOutcome Project.RustHashMap.«module» "map_len"
      (ExportCall.ofHost Project.RustHashMap.«module»
        (Universal.State.ofInput [0, 0, 0, 0]))
      (fun observed =>
        let run : StdioContract.RunOutcome :=
          ⟨observed.outcome, observed.final.host⟩
        StdioContract.ReturnsOutput run [0, 0, 0, 0] ∧
          ¬ StdioContract.RanOutOfMemory run) := by
  obtain ⟨config, start, trace, outcome, store, steps, returns⟩ :=
    mapLen_empty_returns
  refine ⟨config, start, trace, outcome, store, steps, returns, ?_⟩
  intro oom
  exact absurd (oom.1.symm.trans returns.1) (by simp)

end Project.RustHashMap.Checks
