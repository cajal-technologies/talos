import Project.RustHashMap.GetDriverProof
import Project.RustHashMap.CollectProof

/-!
# `map_get` is adequate

This module closes the export `map_get` against `Spec.MapGetSpec` and
`Spec.MapGetTotalSpec`.
`Project.RustHashMap.GetDriverProof.mapGet_of_collect` reaches the partial
spec from the body contract `CollectContract.Func2Spec`, which
`Project.RustHashMap.CollectProof.func2_correct` proves.  The total spec
starts in the wrapper body, so it goes through the driver contract
`Func18Spec`, which `Project.RustHashMap.GetDriverProof.func18_correct_of`
closes from the same body proof, and
`Project.RustHashMap.Adequacy.get_total_of_func18`.  Both theorems take no
argument and carry `@[proves]`.
-/

namespace Project.RustHashMap

open Wasm Wasm.SmallStep

/-- The public partial contract of `map_get`, with no open hypothesis. -/
@[proves Project.RustHashMap.Spec.MapGetSpec]
theorem mapGet : Spec.MapGetSpec :=
  GetDriverProof.mapGet_of_collect
    (fun {_hlc} [_] [_] => CollectProof.func2_correct)

/-- The public total contract of `map_get`, with no open hypothesis. -/
@[proves Project.RustHashMap.Spec.MapGetTotalSpec]
theorem mapGet_total : Spec.MapGetTotalSpec :=
  Adequacy.get_total_of_func18 (fun {_hlc} [_] [_] =>
    GetDriverProof.func18_correct_of CollectProof.func2_correct)

end Project.RustHashMap
