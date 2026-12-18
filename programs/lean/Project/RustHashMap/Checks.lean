import Project.RustHashMap.Adequacy
import Project.RustHashMap.Spec

/-!
# Kernel-checked success runs of the five map exports

The public contracts in `Project.RustHashMap.Spec` accept the allocator's
out-of-memory trap as an alternative outcome.  This file gives six concrete
runs, checked by the kernel, where that trap does not occur.  Each run starts
from literal input bytes, returns normally, and writes literal output bytes.
The input of `map_len` is the empty map in one run and the map `{1 -> 2}` in
the other.  The other four exports each have one run on `{1 -> 2}`.

Each run calls the bump allocator, but no theorem here states that.  The file
does not bound the inputs on which the exports succeed.  It shows only that
the out-of-memory disjunct is not the only reachable outcome.

The fuel belongs only to the proofs; the statements are fuel-free.
-/

namespace Project.RustHashMap.Checks

open Wasm Wasm.SmallStep

/-- A normal return that writes `output` is not the out-of-memory outcome.
So each run below also excludes the allocator's trap. -/
theorem not_ranOutOfMemory_of_returnsOutput {run : StdioContract.RunOutcome}
    {output : List UInt8} (returns : StdioContract.ReturnsOutput run output) :
    ¬ StdioContract.RanOutOfMemory run := by
  intro oom
  exact absurd (oom.1.symm.trans returns.1) (by simp)

/-- `map_len` on the empty map returns normally and writes a zero length. -/
theorem mapLen_empty_returns :
    Universal.RunsExportOutcome Project.RustHashMap.«module» "map_len"
      (ExportCall.ofHost Project.RustHashMap.«module»
        (Universal.State.ofInput [0, 0, 0, 0]))
      (fun observed =>
        StdioContract.ReturnsOutput ⟨observed.outcome, observed.final.host⟩
          [0, 0, 0, 0]) := by
  refine ⟨_, Adequacy.startExportConfig_len _, ?_⟩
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

example : Spec.lenOutput [0, 0, 0, 0] = [0, 0, 0, 0] := by decide +kernel

/-- `map_len` on the map `{1 -> 2}` returns normally and writes the length one. -/
theorem mapLen_returns :
    Universal.RunsExportOutcome Project.RustHashMap.«module» "map_len"
      (ExportCall.ofHost Project.RustHashMap.«module»
        (Universal.State.ofInput [1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0]))
      (fun observed =>
        StdioContract.ReturnsOutput ⟨observed.outcome, observed.final.host⟩
          [1, 0, 0, 0]) := by
  refine ⟨_, Adequacy.startExportConfig_len _, ?_⟩
  have run := runSteps_checked_terminates (fuel := 2000)
    (config := Adequacy.entryConfig 22 [1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0])
    (fun values store =>
      values.isEmpty && store.wasm.host.stdio.output == [1, 0, 0, 0])
    (post := fun values store =>
      values = [] ∧ store.wasm.host.stdio.output = [1, 0, 0, 0])
    (by decide +kernel)
    (by intro values store h; simpa using h)
  obtain ⟨trace, values, store, steps, rfl, output⟩ := run
  exact ⟨trace, .done [], store, steps, rfl, output⟩

example : Spec.lenOutput [1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0] = [1, 0, 0, 0] := by decide +kernel

/-- `map_contains_key` for the key `1` on the map `{1 -> 2}` returns normally and
writes `true`. -/
theorem mapContainsKey_returns :
    Universal.RunsExportOutcome Project.RustHashMap.«module» "map_contains_key"
      (ExportCall.ofHost Project.RustHashMap.«module»
        (Universal.State.ofInput [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0]))
      (fun observed =>
        StdioContract.ReturnsOutput ⟨observed.outcome, observed.final.host⟩
          [1]) := by
  refine ⟨_, Adequacy.startExportConfig_contains_key _, ?_⟩
  have run := runSteps_checked_terminates (fuel := 2446)
    (config := Adequacy.entryConfig 19 [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0])
    (fun values store =>
      values.isEmpty && store.wasm.host.stdio.output == [1])
    (post := fun values store =>
      values = [] ∧ store.wasm.host.stdio.output = [1])
    (by decide +kernel)
    (by intro values store h; simpa using h)
  obtain ⟨trace, values, store, steps, rfl, output⟩ := run
  exact ⟨trace, .done [], store, steps, rfl, output⟩

example : Spec.containsKeyOutput [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0] =
    [1] := by decide +kernel

/-- `map_get` for the key `1` on the map `{1 -> 2}` returns normally and writes
`Some 2`. -/
theorem mapGet_returns :
    Universal.RunsExportOutcome Project.RustHashMap.«module» "map_get"
      (ExportCall.ofHost Project.RustHashMap.«module»
        (Universal.State.ofInput [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0]))
      (fun observed =>
        StdioContract.ReturnsOutput ⟨observed.outcome, observed.final.host⟩
          [1, 2, 0, 0, 0]) := by
  refine ⟨_, Adequacy.startExportConfig_get _, ?_⟩
  have run := runSteps_checked_terminates (fuel := 2487)
    (config := Adequacy.entryConfig 21 [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0])
    (fun values store =>
      values.isEmpty && store.wasm.host.stdio.output == [1, 2, 0, 0, 0])
    (post := fun values store =>
      values = [] ∧ store.wasm.host.stdio.output = [1, 2, 0, 0, 0])
    (by decide +kernel)
    (by intro values store h; simpa using h)
  obtain ⟨trace, values, store, steps, rfl, output⟩ := run
  exact ⟨trace, .done [], store, steps, rfl, output⟩

example : Spec.getOutput [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0] =
    [1, 2, 0, 0, 0] := by decide +kernel

/-- `map_insert` of `3 -> 4` into the map `{1 -> 2}` returns normally.  It writes
`None` and the map `{1 -> 2, 3 -> 4}`. -/
theorem mapInsert_returns :
    Universal.RunsExportOutcome Project.RustHashMap.«module» "map_insert"
      (ExportCall.ofHost Project.RustHashMap.«module»
        (Universal.State.ofInput [3, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0]))
      (fun observed =>
        StdioContract.ReturnsOutput ⟨observed.outcome, observed.final.host⟩
          [0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0]) := by
  refine ⟨_, Adequacy.startExportConfig_insert _, ?_⟩
  have run := runSteps_checked_terminates (fuel := 3385)
    (config := Adequacy.entryConfig 3 [3, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0])
    (fun values store =>
      values.isEmpty && store.wasm.host.stdio.output ==
        [0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0])
    (post := fun values store =>
      values = [] ∧ store.wasm.host.stdio.output =
        [0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0])
    (by decide +kernel)
    (by intro values store h; simpa using h)
  obtain ⟨trace, values, store, steps, rfl, output⟩ := run
  exact ⟨trace, .done [], store, steps, rfl, output⟩

/-- `map_remove` of the key `1` from the map `{1 -> 2}` returns normally.  It
writes `Some 2` and the empty map. -/
theorem mapRemove_returns :
    Universal.RunsExportOutcome Project.RustHashMap.«module» "map_remove"
      (ExportCall.ofHost Project.RustHashMap.«module»
        (Universal.State.ofInput [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0]))
      (fun observed =>
        StdioContract.ReturnsOutput ⟨observed.outcome, observed.final.host⟩
          [1, 2, 0, 0, 0, 0, 0, 0, 0]) := by
  refine ⟨_, Adequacy.startExportConfig_remove _, ?_⟩
  have run := runSteps_checked_terminates (fuel := 2662)
    (config := Adequacy.entryConfig 9 [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0])
    (fun values store =>
      values.isEmpty && store.wasm.host.stdio.output == [1, 2, 0, 0, 0, 0, 0, 0, 0])
    (post := fun values store =>
      values = [] ∧ store.wasm.host.stdio.output = [1, 2, 0, 0, 0, 0, 0, 0, 0])
    (by decide +kernel)
    (by intro values store h; simpa using h)
  obtain ⟨trace, values, store, steps, rfl, output⟩ := run
  exact ⟨trace, .done [], store, steps, rfl, output⟩

example : Spec.removeOutput [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0] =
    [1, 2, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

end Project.RustHashMap.Checks
