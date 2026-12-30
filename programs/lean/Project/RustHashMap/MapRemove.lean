import Project.RustHashMap.RemoveDriverProof
import Project.RustHashMap.CollectProof

/-!
# `map_remove` is adequate

This module closes the export `map_remove` against `Spec.MapRemoveSpec`
and `Spec.MapRemoveTotalSpec`.
`Project.RustHashMap.RemoveDriverProof.mapRemove_of_collect` reaches the
partial spec from the body contract `CollectContract.Func2Spec`, which
`Project.RustHashMap.CollectProof.func2_correct` proves.  The total spec
starts in the wrapper body, so it goes through the driver contract
`Func6Spec`, which `Project.RustHashMap.RemoveDriverProof.func6_correct_of`
closes from the same body proof, and
`Project.RustHashMap.Adequacy.remove_total_of_func6`.  Both theorems take
no argument and carry `@[proves]`.
-/

namespace Project.RustHashMap

open Wasm Wasm.SmallStep

/-- The public partial contract of `map_remove`, with no open
hypothesis. -/
@[proves Project.RustHashMap.Spec.MapRemoveSpec]
theorem mapRemove : Spec.MapRemoveSpec :=
  RemoveDriverProof.mapRemove_of_collect
    (fun {_hlc} [_] [_] => CollectProof.func2_correct)

/-- The public total contract of `map_remove`, with no open hypothesis. -/
@[proves Project.RustHashMap.Spec.MapRemoveTotalSpec]
theorem mapRemove_total : Spec.MapRemoveTotalSpec :=
  Adequacy.remove_total_of_func6 (fun {_hlc} [_] [_] =>
    RemoveDriverProof.func6_correct_of CollectProof.func2_correct)

end Project.RustHashMap
