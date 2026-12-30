import Project.RustHashMap.InsertDriverProof
import Project.RustHashMap.CollectProof
import Project.RustHashMap.Func15Proof

/-!
# `map_insert` is adequate

This module closes the export `map_insert` against `Spec.MapInsertSpec`
and `Spec.MapInsertTotalSpec`.
`Project.RustHashMap.InsertDriverProof.mapInsert_of_bodies` reaches the
partial spec from two body contracts, `CollectContract.Func2Spec` and
`MapOpContracts.Func15InsertSpec`.
`Project.RustHashMap.CollectProof.func2_correct` proves the first one and
`Project.RustHashMap.Func15Proof.func15_insert_correct` proves the
second.  The total spec starts in the wrapper body, so it goes through
the driver contract `Func0Spec`, which
`Project.RustHashMap.InsertDriverProof.func0_correct_of_insert` closes from
the same two body proofs, and
`Project.RustHashMap.Adequacy.insert_total_of_func0`.  Both theorems take
no argument and carry `@[proves]`.
-/

namespace Project.RustHashMap

open Wasm Wasm.SmallStep

/-- The public partial contract of `map_insert`, with no open
hypothesis. -/
@[proves Project.RustHashMap.Spec.MapInsertSpec]
theorem mapInsert : Spec.MapInsertSpec :=
  InsertDriverProof.mapInsert_of_bodies
    (fun {_hlc} [_] [_] => CollectProof.func2_correct)
    (fun {_hlc} [_] [_] => Func15Proof.func15_insert_correct)

/-- The public total contract of `map_insert`, with no open hypothesis. -/
@[proves Project.RustHashMap.Spec.MapInsertTotalSpec]
theorem mapInsert_total : Spec.MapInsertTotalSpec :=
  Adequacy.insert_total_of_func0 (fun {_hlc} [_] [_] =>
    InsertDriverProof.func0_correct_of_insert CollectProof.func2_correct
      Func15Proof.func15_insert_correct)

end Project.RustHashMap
