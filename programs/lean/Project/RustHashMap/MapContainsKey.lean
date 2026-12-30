import Project.RustHashMap.ContainsKeyDriverProof
import Project.RustHashMap.CollectProof

/-!
# `map_contains_key` is adequate

This module closes the export `map_contains_key` against
`Spec.MapContainsKeySpec` and `Spec.MapContainsKeyTotalSpec`.
`Project.RustHashMap.ContainsKeyDriverProof.mapContainsKey_of_collect`
reaches the partial spec from the body contract
`CollectContract.Func2Spec`, which
`Project.RustHashMap.CollectProof.func2_correct` proves.  The total spec
starts in the wrapper body, so it goes through the driver contract
`Func16Spec`, which
`Project.RustHashMap.ContainsKeyDriverProof.func16_correct_of` closes from
the same body proof, and
`Project.RustHashMap.Adequacy.containsKey_total_of_func16`.  Both theorems
take no argument and carry `@[proves]`.
-/

namespace Project.RustHashMap

open Wasm Wasm.SmallStep

/-- The public partial contract of `map_contains_key`, with no open
hypothesis. -/
@[proves Project.RustHashMap.Spec.MapContainsKeySpec]
theorem mapContainsKey : Spec.MapContainsKeySpec :=
  ContainsKeyDriverProof.mapContainsKey_of_collect
    (fun {_hlc} [_] [_] => CollectProof.func2_correct)

/-- The public total contract of `map_contains_key`, with no open
hypothesis. -/
@[proves Project.RustHashMap.Spec.MapContainsKeyTotalSpec]
theorem mapContainsKey_total : Spec.MapContainsKeyTotalSpec :=
  Adequacy.containsKey_total_of_func16 (fun {_hlc} [_] [_] =>
    ContainsKeyDriverProof.func16_correct_of CollectProof.func2_correct)

end Project.RustHashMap
