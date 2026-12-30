import Interpreter.Wasm.SmallStep
import Interpreter.Wasm.Examples.Harness
import Interpreter.Wasm.Validate

kernel_decoder

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
# Validator conformance suite

Decidable checks pinning what `Module.validate` accepts and what it rejects.
Each `invalid…Module` is paired with the exact diagnostic the validator must
produce; each `valid…ValidationModule` records a shape that must keep
validating.

Nothing here executes a module, so the suite is independent of the small-step
machine. It was split out of `Interpreter.Wasm.Examples.SmallStep`, whose
namespace it still shares, so every check keeps its name.
-/

namespace Wasm.Examples.SmallStep

open Wasm.SmallStep

/-! ### `select` result annotations

The untyped `select` accepts only numeric and vector operands; a reference
operand needs `select (result t)`, whose single type must name a declared
type. Mirrors `select.wast:384-398` and `ref.wast:78`. -/

def invalidImplicitSelectOnFuncrefValidationModule : Module :=
  { funcs :=
      [{ params := [.funcref],
         body := [.localGet 0, .localGet 0, .const 1, .select, .drop] }] }

def invalidImplicitSelectOnExternrefValidationModule : Module :=
  { funcs :=
      [{ params := [.externref],
         body := [.localGet 0, .localGet 0, .const 1, .select, .drop] }] }

def validTypedSelectOnFuncrefValidationModule : Module :=
  { funcs :=
      [{ params := [.funcref],
         body := [.localGet 0, .localGet 0, .const 1, .select (some [.funcref])],
         results := [.funcref] }] }

def invalidTypedSelectUnknownTypeValidationModule : Module :=
  { funcs :=
      [{ body := [.unreachable, .select (some [.ref false (.concrete 1)]), .drop] }] }

def invalidTypedSelectNoResultValidationModule : Module :=
  { funcs := [{ body := [.nop, .nop, .const 1, .select (some [])] }] }

def invalidTypedSelectTwoResultsValidationModule : Module :=
  { funcs :=
      [{ body := [.const 1, .const 2, .const 1, .select (some [.i32, .i32])],
         results := [.i32, .i32] }] }

def validTypedSelectAfterUnreachableValidationModule : Module :=
  { funcs := [{ body := [.unreachable, .select (some [.i32])], results := [.i32] }] }

def validUntypedSelectNumericValidationModule : Module :=
  { funcs :=
      [{ body := [.const 1, .const 2, .const 0, .select], results := [.i32] }] }

/-- `struct.new_default` is outside the partial stack checker, which then stops
checking the function. The annotation checks must not depend on reaching the
`select`. -/
def invalidTypedSelectUnknownTypeAfterUnmodelledValidationModule : Module :=
  { gcTypes := [{ comp := .struct [] }]
    funcs :=
      [{ body :=
          [.gc (.structNewDefault 0), .drop,
           .unreachable, .select (some [.ref false (.concrete 7)]), .drop] }] }

def invalidTypedSelectNoResultAfterUnmodelledValidationModule : Module :=
  { gcTypes := [{ comp := .struct [] }]
    funcs :=
      [{ body :=
          [.gc (.structNewDefault 0), .drop, .unreachable, .select (some []), .drop] }] }

def validTypedSelectAfterUnmodelledValidationModule : Module :=
  { gcTypes := [{ comp := .struct [] }]
    funcs :=
      [{ body :=
          [.gc (.structNewDefault 0), .drop, .unreachable, .select (some [.i32]), .drop] }] }

/-! Decoded `select` annotations: the decoder keeps `(result …)` as written in
the folded and unfolded forms, and fails on a token that is not a value type.
How many types there are is a typing question, left to validation. -/

/-- The `select` annotations in a decoded module's function bodies, in order,
or `none` if the module does not decode. -/
def decodedSelectAnnotations (wat : String) : Option (List (Option (List ValueType))) :=
  (Wasm.Decoder.Wat.decode wat).toOption.map fun m =>
    m.funcs.flatMap fun f => f.body.allInstrs.filterMap fun
      | .select resultTypes => some resultTypes
      | _ => none

/-- The decoder's error, or `none` if `wat` decodes. -/
def decodeErrorOf (wat : String) : Option String :=
  match Wasm.Decoder.Wat.decode wat with
  | .error message => some message
  | .ok _ => none

def unfoldedFuncrefSelectWat : String :=
  "(module (func (result funcref) ref.null func ref.null func i32.const 0 select (result funcref)))"

def foldedFuncrefSelectWat : String :=
  "(module (func (result funcref)
     (select (result funcref) (ref.null func) (ref.null func) (i32.const 0))))"

def namedRefSelectWat : String :=
  "(module (type $t (func)) (func (param (ref null $t)) (result (ref null $t))
     local.get 0 local.get 0 i32.const 0 select (result (ref null $t))))"

def indexedRefSelectWat : String :=
  "(module (type (func)) (func (param (ref 0)) (result (ref 0))
     (select (result (ref 0)) (local.get 0) (local.get 0) (i32.const 0))))"

def untypedSelectWat : String :=
  "(module (func (result i32) i32.const 1 i32.const 2 i32.const 0 select))"

def emptySelectAnnotationWat : String :=
  "(module (func i32.const 1 i32.const 2 i32.const 0 select (result) drop))"

def twoSelectAnnotationsWat : String :=
  "(module (func (result i32 i32) i32.const 1 i32.const 2 i32.const 0
     select (result i32) (result i32)))"

def unknownTypeSelectAnnotationWat : String :=
  "(module (func (result funcref)
     (select (result (ref null 5)) (ref.null func) (ref.null func) (i32.const 0))))"

def malformedAtomSelectWat : String :=
  "(module (func (result i32) i32.const 1 i32.const 2 i32.const 0 select (result i32 bogus)))"

def malformedNestedSelectWat : String :=
  "(module (func (result i32) i32.const 1 i32.const 2 i32.const 0 select (result (bogus))))"

def malformedHeapTypeSelectWat : String :=
  "(module (func (result funcref) ref.null func ref.null func i32.const 0
     select (result (ref null bogus))))"

def malformedAtomFoldedSelectWat : String :=
  "(module (func (result i32)
     (select (result i32 bogus) (i32.const 1) (i32.const 2) (i32.const 0))))"

def malformedNestedFoldedSelectWat : String :=
  "(module (func (result i32)
     (select (result (bogus)) (i32.const 1) (i32.const 2) (i32.const 0))))"

def invalidDataDropModule : Module :=
  { funcs := [{ body := [.dataDrop 0] }] }

def invalidMemoryInitIndexModule : Module :=
  { funcs :=
      [{ body := [.const 0, .const 0, .const 0, .memoryInit 1] }]
    memory := some
      { pagesMin := 1
        data := [{ offset := none, bytes := [1] }] } }

def validMemoryInit64ValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .const 0, .const 1, .memoryInit 0] }]
    memory := some
      { pagesMin := 1
        is64 := true
        data := [{ offset := none, bytes := [1] }] } }

/-! ### Table declarations

Reversed limits (`table.wast:27/31`, `table64.wast:16/20`) and a non-nullable
element type without an initializer (`table.wast:71-136`). -/

def invalidNonNullableTableElementValidationModule : Module :=
  { funcs := [], tables := [{ min := 0, elemType := .ref false .func }] }

def invalidNonNullableConcreteTableElementValidationModule : Module :=
  { funcs := [], types := [{}],
    tables := [{ min := 10, elemType := .ref false (.concrete 0) }] }

/-- An imported non-nullable table is initialised by its exporter, so no
initializer is needed and the declaration is valid. -/
def validImportedNonNullableTableValidationModule : Module :=
  { funcs := []
    importedTables := [("M", "t")]
    tables := [{ min := 10, elemType := .ref false .func }] }

def validNullableConcreteTableElementValidationModule : Module :=
  { funcs := [], types := [{}],
    tables := [{ min := 10, elemType := .ref true (.concrete 0) }] }

def invalidReversedTableLimitsValidationModule : Module :=
  { funcs := [], tables := [{ min := 1, max := some 0 }] }

def invalidReversedTable64LimitsValidationModule : Module :=
  { funcs := [], tables := [{ min := 0xffff_ffff, max := some 0, is64 := true }] }

/-- Limits are checked on imported tables too (only the defaultable-element
rule exempts imports). -/
def invalidReversedImportedTableLimitsValidationModule : Module :=
  { funcs := []
    importedTables := [("M", "t")]
    tables := [{ min := 1, max := some 0 }] }

/-- A hand-built 32-bit table whose minimum exceeds `2^32-1` (`table.wast:36`). -/
def invalidOversizedTableMinValidationModule : Module :=
  { funcs := [], tables := [{ min := 0x1_0000_0000 }] }

/-- A hand-built 32-bit table whose maximum exceeds `2^32-1` (`table.wast:44`). -/
def invalidOversizedTableMaxValidationModule : Module :=
  { funcs := [], tables := [{ min := 0, max := some 0x1_0000_0000 }] }

/-- The 32-bit range does not apply to 64-bit tables. -/
def validLargeTable64LimitsValidationModule : Module :=
  { funcs := [], tables := [{ min := 0x1_0000_0000, is64 := true }] }

def validEqualTableLimitsValidationModule : Module :=
  { funcs := [], tables := [{ min := 3, max := some 3 }] }

def validUnboundedTableValidationModule : Module :=
  { funcs := [], tables := [{ min := 0xffff_ffff }] }

/-! ### Memory declarations

Reversed page limits and the 65536-page bound of 32-bit memories
(`memory.wast`, "size minimum must not be greater than maximum" / "memory
size"). 64-bit memories may declare page counts past that bound. -/

def invalidReversedMemoryLimitsValidationModule : Module :=
  { funcs := [], memory := some { pagesMin := 1, pagesMax := some 0 } }

def invalidMemory32MinOverLimitValidationModule : Module :=
  { funcs := [], memory := some { pagesMin := 65537 } }

def invalidMemory32MaxOverLimitValidationModule : Module :=
  { funcs := [], memory := some { pagesMin := 0, pagesMax := some 65537 } }

/-- The 32-bit page limit does not apply to 64-bit memories. -/
def validMemory64AboveMemory32LimitValidationModule : Module :=
  { funcs := []
    memory := some { pagesMin := 65537, pagesMax := some 65538, is64 := true } }

def invalidMemoryFillWithoutMemoryModule : Module :=
  { funcs := [{ body := [.const 0, .const 0, .const 0, .memoryFill] }] }

def validMemoryFill64ValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .const 0, .constI64 1, .memoryFill] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidMemoryCopy64LengthModule : Module :=
  { funcs :=
      [{ body :=
          [.constI64 0, .constI64 0, .const 1, .memoryCopy] }]
    memory := some { pagesMin := 1, is64 := true } }

def validMemoryCopy64ValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.constI64 0, .constI64 0, .constI64 1, .memoryCopy] }]
    memory := some { pagesMin := 1, is64 := true } }

/-! ### Reference casts (`br_on_cast.wast:226-261`, `br_on_cast_fail.wast:241-276`)

`br_on_cast l rt1 rt2` needs `rt2 <: rt1`, a label accepting `rt2`, and types the
fall-through as `rt1 \ rt2`; `ref.test`/`ref.cast` need an operand in the
target's hierarchy. -/

/-- With no explicit source annotation, a target supertype is not a valid
cast target. This catches the unannotated path's former hierarchy-only check. -/
def invalidUnannotatedUpcastErrorIs (fail : Bool) : Bool :=
  match ({ funcs := [] } : Module).checkBrOnCast
      { stack := [some (.ref true .eq)], initialized := [] }
      [(1, some [.ref true .any])] 0 true .any none fail with
  | .error actual => actual == "type mismatch"
  | .ok _ => false

def invalidBrOnCastNullableToNonNullLabelValidationModule : Module :=
  { gcTypes := [{ comp := .struct [] }]
    funcs :=
      [{ params := [.ref false .any], results := [.ref false (.concrete 0)],
         body :=
          [.block 0 1
            [.localGet 0, .gc (.brOnCast 1 true (.concrete 0) (some (.ref true .any)))]
            [] [.ref false .any],
           .unreachable] }] }

def invalidBrOnCastTargetNotSubtypeValidationModule : Module :=
  { funcs :=
      [{ results := [.anyref],
         body := [.unreachable, .gc (.brOnCast 0 true .any (some (.ref true .eq)))] }] }

def invalidBrOnCastStructToArrayValidationModule : Module :=
  { funcs :=
      [{ results := [.anyref],
         body :=
          [.unreachable, .gc (.brOnCast 0 true .arrayT (some (.ref true .structT)))] }] }

def invalidBrOnCastFailNullableFallthroughValidationModule : Module :=
  { gcTypes := [{ comp := .struct [] }]
    funcs :=
      [{ params := [.ref false .any], results := [.ref false .any],
         body :=
          [.block 0 1
            [.localGet 0,
             .gc (.brOnCastFail 1 true (.concrete 0) (some (.ref true .any)))]
            [] [.ref false (.concrete 0)]] }] }

def validBrOnCastI31ValidationModule : Module :=
  { funcs :=
      [{ params := [.anyref], results := [.ref false .i31],
         body :=
          [.block 0 1
            [.localGet 0, .gc (.brOnCast 0 false .i31 (some .anyref)), .drop, .unreachable]
            [] [.ref false .i31]] }] }

/-- The fail form branches with the values that did *not* match, so the label
must accept the source type; the fall-through carries the target type. -/
def validBrOnCastFailStructValidationModule : Module :=
  { gcTypes := [{ comp := .struct [] }]
    funcs :=
      [{ params := [.anyref], results := [.anyref],
         body :=
          [.block 0 1
            [.localGet 0, .gc (.brOnCastFail 0 true (.concrete 0) (some .anyref))]
            [] [.anyref]] }] }

/-- `nofunc` is the bottom of the func hierarchy, so
`br_on_cast l (ref null $f) nullfuncref` is valid for a function type `$f`. -/
def validBrOnCastFuncToNullFuncValidationModule : Module :=
  { gcTypes := [{ comp := .func {} }]
    funcs :=
      [{ params := [.ref true (.concrete 0)], results := [.ref true (.concrete 0)],
         body :=
          [.block 0 1
            [.localGet 0, .gc (.brOnCast 0 true .noFunc (some (.ref true (.concrete 0))))]
            [] [.ref true (.concrete 0)]] }] }

/-- `none` is the bottom of the any hierarchy only, so it is not a subtype of a
function type: `br_on_cast l (ref null $f) nullref` is invalid. -/
def invalidBrOnCastFuncToNullRefValidationModule : Module :=
  { gcTypes := [{ comp := .func {} }]
    funcs :=
      [{ params := [.ref true (.concrete 0)], results := [.ref true (.concrete 0)],
         body :=
          [.block 0 1
            [.localGet 0, .gc (.brOnCast 0 true .noneT (some (.ref true (.concrete 0))))]
            [] [.ref true (.concrete 0)]] }] }

/-- A function type can appear only in the legacy `types` section. Its
concrete reference is still a subtype of `funcref`, including on the
failure branch of `br_on_cast_fail`. Regression for the false rejection
reported in review of #254. -/
def validBrOnCastFailTypesOnlyFuncValidationModule : Module :=
  { types := [{}]
    funcs :=
      [{ params := [.ref true (.concrete 0)], results := [.funcref],
         body :=
           [.localGet 0,
            .gc (.brOnCastFail 0 true .noFunc (some (.ref true (.concrete 0)))),
            .drop, .unreachable] }] }

/-- WebAssembly/gc#516: after the fall-through, the operand below the reference
has the label's type `funcref`, so `call 0` (expecting `(ref null 0)`) mistypes. -/
def invalidBrOnCastUpcastsOperandsBelowValidationModule : Module :=
  { gcTypes := [{ comp := .func {} }]
    funcs :=
      [{ params := [.ref true (.concrete 0)], results := [.funcref], body := [.localGet 0] },
       { params := [.funcref], results := [.funcref, .funcref],
         body :=
          [.refNull (.ref true (.concrete 0)), .localGet 0,
           .gc (.brOnCast 0 false (.concrete 0) (some .funcref)),
           .drop, .call 0, .localGet 0] }] }

def invalidRefTestAcrossHierarchiesValidationModule : Module :=
  { funcs :=
      [{ body := [.refNull, .gc (.refTest true .any), .drop] }] }

def validRefTestAndCastValidationModule : Module :=
  { funcs :=
      [{ params := [.anyref], results := [.i32],
         body :=
          [.localGet 0, .gc (.refCast true .structT), .drop,
           .localGet 0, .gc (.refTest false .i31)] }] }

/-- Both cast branches keep the reference, so the target label must accept one:
a label with no results is invalid. The second `drop` would consume the
reference an empty label fails to take. -/
def invalidBrOnCastZeroResultLabelValidationModule : Module :=
  { funcs :=
      [{ params := [.anyref],
         body :=
          [.block 0 0
            [.localGet 0, .gc (.brOnCast 0 false .i31 (some .anyref)), .drop, .drop]
            [] []] }] }

def invalidBrOnCastFailZeroResultLabelValidationModule : Module :=
  { funcs :=
      [{ params := [.anyref],
         body :=
          [.block 0 0
            [.localGet 0, .gc (.brOnCastFail 0 false .i31 (some .anyref)), .drop, .drop]
            [] []] }] }

/-- Label `[i32 (ref i31)]`: the fall-through is `[i32 anyref]`, rebuilt into
exactly the block's two results, so a leftover operand would mistype. -/
def validBrOnCastMultiValueLabelValidationModule : Module :=
  { funcs :=
      [{ params := [.anyref], results := [.i32, .ref false .i31],
         body :=
          [.block 0 2
            [.const 7, .localGet 0, .gc (.brOnCast 0 false .i31 (some .anyref)),
             .drop, .const 0, .gc .refI31]
            [] [.i32, .ref false .i31]] }] }

/-- Label `[i32 anyref]`: the fall-through `[i32 (ref i31)]` is the block's
result exactly. -/
def validBrOnCastFailMultiValueLabelValidationModule : Module :=
  { funcs :=
      [{ params := [.anyref], results := [.i32, .anyref],
         body :=
          [.block 0 2
            [.const 7, .localGet 0, .gc (.brOnCastFail 0 false .i31 (some .anyref))]
            [] [.i32, .anyref]] }] }

/-- Hand-built blocks that give only a result arity take the arity-only path. -/
def validBrOnCastArityOnlyLabelValidationModule : Module :=
  { funcs :=
      [{ params := [.anyref],
         body :=
          [.block 0 1 [.localGet 0, .gc (.brOnCast 0 false .i31 (some .anyref))] [] [],
           .drop] }] }

def validBrOnCastFailArityOnlyLabelValidationModule : Module :=
  { funcs :=
      [{ params := [.anyref],
         body :=
          [.block 0 1 [.localGet 0, .gc (.brOnCastFail 0 false .i31 (some .anyref))] [] [],
           .drop] }] }

/-- Check `br_on_cast 0 anyref (ref i31)` (or its `_fail` form) directly, with an
`anyref` operand above `below`. -/
def brOnCastCheck (labels : List LabelType) (below : List CheckedType) (fail : Bool) :
    Except String CheckState :=
  ({ funcs := [] } : Module).checkBrOnCast
    { stack := some .anyref :: below, initialized := [] } labels 0
    false .i31 (some .anyref) fail

/-- The operand stack (top first) the cast leaves, if it type-checks. -/
def brOnCastStack (labels : List LabelType) (below : List CheckedType) (fail : Bool) :
    Option (List CheckedType) :=
  (brOnCastCheck labels below fail).toOption.map (·.stack)

def brOnCastErrorIs (labels : List LabelType) (fail : Bool) (expected : String) : Bool :=
  match brOnCastCheck labels [] fail with
  | .error actual => actual == expected
  | .ok _ => false

def invalidLoadWithoutMemoryModule : Module :=
  { funcs := [{ body := [.const 0, .load32 0], results := [.i32] }] }

def invalidMemory64LoadAddressModule : Module :=
  { funcs := [{ body := [.const 0, .load32 0], results := [.i32] }]
    memory := some { pagesMin := 1, is64 := true } }

def validMemory64LoadValidationModule : Module :=
  { funcs := [{ body := [.constI64 0, .load32 0], results := [.i32] }]
    memory := some { pagesMin := 1, is64 := true } }

def validMemory64I64StoreValidationModule : Module :=
  { funcs := [{ body := [.constI64 0, .constI64 1, .store64 0] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidMemorySizeWithoutMemoryModule : Module :=
  { funcs := [{ body := [.memorySize], results := [.i32] }] }

def validMemory64SizeValidationModule : Module :=
  { funcs := [{ body := [.memorySize], results := [.i64] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidMemory64GrowDeltaModule : Module :=
  { funcs := [{ body := [.const 1, .memoryGrow], results := [.i64] }]
    memory := some { pagesMin := 1, is64 := true } }

def validMemory64GrowValidationModule : Module :=
  { funcs := [{ body := [.constI64 1, .memoryGrow], results := [.i64] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidGlobalGetIndexModule : Module :=
  { funcs := [{ body := [.globalGet 0], results := [.i32] }] }

def invalidGlobalSetIndexModule : Module :=
  { funcs := [{ body := [.const 0, .globalSet 1] }]
    globals := [{ init := .i32 0 }] }

def invalidImmutableGlobalSetModule : Module :=
  { funcs := [{ body := [.const 0, .globalSet 0] }]
    globals :=
      [{ init := .i32 0, declaredType := some .i32, isMut := false }] }

def invalidGlobalInitializerTypeModule : Module :=
  { funcs := []
    globals :=
      [{ init := .f32 0, declaredType := some .i32, isMut := false }] }

def invalidGlobalInitializerInstructionModule : Module :=
  { funcs := []
    globals :=
      [{ init := .i32 0, declaredType := some .i32, isMut := false,
         sourceInit := some [.const 0, .nop] }] }

def invalidForwardGlobalInitializerModule : Module :=
  { funcs := []
    globals :=
      [ { init := .i32 0, declaredType := some .i32, isMut := false,
          sourceInit := some [.globalGet 1] }
      , { init := .i32 0, declaredType := some .i32, isMut := false,
          sourceInit := some [.const 0] } ] }

def invalidElemDropModule : Module :=
  { funcs := [{ body := [.elemDrop 0] }] }

def invalidTableInitTableModule : Module :=
  { funcs :=
      [{ body := [.const 0, .const 0, .const 0, .tableInit 0 0] }]
    elements := [{ funcs := [some 0] }] }

def invalidTableInitElementModule : Module :=
  { funcs :=
      [{ body := [.const 0, .const 0, .const 0, .tableInit 0 1] }]
    tables := [{ min := 1 }]
    elements := [{ funcs := [some 0] }] }

def validTableInit64ValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .const 0, .const 1, .tableInit 0 0] }]
    tables := [{ min := 1, is64 := true }]
    elements := [{ funcs := [some 0] }] }

def invalidTableGetIndexModule : Module :=
  { funcs := [{ body := [.const 0, .tableGet 0], results := [.funcref] }] }

def validTable64FillValidationModule : Module :=
  { funcs :=
      [{ params := [.i64, .externref, .i64],
         body := [.localGet 0, .localGet 1, .localGet 2, .tableFill 0] }]
    tables := [{ min := 1, elemType := .externref, is64 := true }] }

def validMixedTableCopyValidationModule : Module :=
  { funcs :=
      [{ params := [.i32, .i64, .i32],
         body := [.localGet 0, .localGet 1, .localGet 2, .tableCopy 0 1] }]
    tables :=
      [ { min := 1, is64 := false }
      , { min := 1, is64 := true } ] }

def invalidMixedTableCopyLengthModule : Module :=
  { funcs :=
      [{ params := [.i32, .i64, .i64],
         body := [.localGet 0, .localGet 1, .localGet 2, .tableCopy 0 1] }]
    tables :=
      [ { min := 1, is64 := false }
      , { min := 1, is64 := true } ] }

def invalidDirectCallIndexModule : Module :=
  { funcs := [{ body := [.call 1] }] }

def validImportedCallValidationModule : Module :=
  { imports := [{ module := "host", name := "f",
                  params := [.i32], results := [.i64] }]
    funcs :=
      [{ body := [.const 7, .call 0], results := [.i64] }] }

def invalidIndirectCallTypeModule : Module :=
  { funcs := [{ body := [.const 0, .callIndirect 0 0] }]
    tables := [{ min := 1 }] }

/-- `call_indirect` through an `externref` table (`call_indirect.wast:995`). -/
def invalidIndirectCallExternrefTableValidationModule : Module :=
  { funcs := [{ body := [.const 0, .callIndirect 0 0] }]
    types := [{}]
    tables := [{ min := 1, elemType := .externref }] }

/-- `return_call_indirect` through an `externref` table
(`return_call_indirect.wast:553`). -/
def invalidReturnCallIndirectExternrefTableValidationModule : Module :=
  { funcs := [{ body := [.const 0, .returnCallIndirect 0 0] }]
    types := [{}]
    tables := [{ min := 1, elemType := .externref }] }

/-- A concrete function type declared only in `types` also matches `funcref`,
for both instructions. -/
def validIndirectCallTypesOnlyFuncTableValidationModule : Module :=
  { funcs := [{ body := [.const 0, .callIndirect 0 0] }]
    types := [{}]
    tables := [{ min := 1, elemType := .ref true (.concrete 0) }] }

def validReturnCallIndirectTypesOnlyFuncTableValidationModule : Module :=
  { funcs := [{ body := [.const 0, .returnCallIndirect 0 0] }]
    types := [{}]
    tables := [{ min := 1, elemType := .ref true (.concrete 0) }] }

/-- A struct type is not a function type, even as a concrete table type. -/
def invalidIndirectCallStructTableValidationModule : Module :=
  { funcs := [{ body := [.const 0, .callIndirect 0 0] }]
    types := [{}]
    gcTypes := [{ comp := .struct [] }]
    tables := [{ min := 1, elemType := .ref true (.concrete 0) }] }

/-- A table of a concrete function type matches `funcref`. -/
def validIndirectCallConcreteFuncTableValidationModule : Module :=
  { funcs := [{ body := [.const 0, .callIndirect 0 0] }]
    types := [{}]
    gcTypes := [{ comp := .func {} }]
    tables := [{ min := 1, elemType := .ref true (.concrete 0) }] }

def validTable64IndirectCallValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .callIndirect 0 0], results := [.i32] }]
    types := [{ results := [.i32] }]
    gcTypes := [{ comp := .func { results := [.i32] } }]
    tables := [{ min := 1, is64 := true }] }

def invalidRefFuncIndexModule : Module :=
  { funcs := [{ body := [.refFunc 1], results := [.funcref] }] }

def invalidStructuredBlockExtraValueModule : Module :=
  { funcs := [{ body := [.block 0 0 [.const 1]] }] }

def invalidStructuredBlockMissingResultModule : Module :=
  { funcs := [{ body := [.block 0 1 []], results := [.i32] }] }

def invalidStructuredIfResultMismatchModule : Module :=
  { funcs :=
      [{ body := [.const 0, .iff 0 1 [.const 1] [.constI64 1]],
         results := [.i32] }] }

def validStructuredBranchPolymorphicModule : Module :=
  { funcs :=
      [{ body := [.block 0 1 [.const 7, .br 0, .add]],
         results := [.i32] }] }

def invalidSimdExtractLaneModule : Module :=
  { funcs :=
      [{ body := [.vConst 0, .vExtractLane .i8x16 false 16],
         results := [.i32] }] }

def invalidSimdSplatOperandModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .vSplat .i32x4],
         results := [.v128] }] }

def validSimdSplatValidationModule : Module :=
  { funcs :=
      [{ body := [.const 0, .vSplat .i32x4],
         results := [.v128] }] }

def invalidSimdLoadWithoutMemoryModule : Module :=
  { funcs :=
      [{ body := [.const 0, .v128Load 0],
         results := [.v128] }] }

def validMemory64SimdLoadValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .v128Load 0],
         results := [.v128] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidLocalIndexValidationModule : Module :=
  { funcs := [{ body := [.localGet 0] }] }

def invalidUnreachableLocalIndexValidationModule : Module :=
  { funcs := [{ body := [.unreachable, .localSet 0] }] }

def validParamAndLocalIndexValidationModule : Module :=
  { funcs :=
      [{ params := [.i32], locals := [.i64],
         body := [.localGet 0, .drop, .localGet 1],
         results := [.i64] }] }

def invalidFunctionExportValidationModule : Module :=
  { funcs := [], exports := [{ name := "missing", funcIdx := 0 }] }

def invalidDuplicateCrossKindExportValidationModule : Module :=
  { funcs := [{ body := [] }]
    exports := [{ name := "same", funcIdx := 0 }]
    memory := some { pagesMin := 0 }
    memoryExports := [("same", 0)] }

def invalidDuplicateTagExportValidationModule : Module :=
  { funcs := [{ body := [] }]
    exports := [{ name := "same", funcIdx := 0 }]
    tags := [{}]
    tagExports := [("same", 0)] }

def validTagExportValidationModule : Module :=
  { funcs := []
    tags := [{ params := [.i32] }]
    tagExports := [("t", 0)] }

def invalidTagExportIndexValidationModule : Module :=
  { funcs := []
    tags := [{}]
    tagExports := [("t", 1)] }

def invalidStartSignatureValidationModule : Module :=
  { funcs := [{ params := [.i32], body := [] }]
    startFunc := some 0 }

def invalidStartIndexValidationModule : Module :=
  { funcs := [], startFunc := some 0 }

def validImportedStartValidationModule : Module :=
  { funcs := []
    imports := [{ module := "host", name := "start" }]
    startFunc := some 0 }

def invalidSyntheticDataMemoryValidationModule : Module :=
  { funcs := []
    memory := some
      { pagesMin := 0
        data := [{ offset := some 0, bytes := [] }] }
    dataWithoutMemory := true }

def invalidDataOffsetTypeValidationModule : Module :=
  { funcs := []
    memory := some
      { pagesMin := 1
        data :=
          [{ offset := some 0, offsetType := some .i64, bytes := [] }] } }

def validMemory64DataOffsetValidationModule : Module :=
  { funcs := []
    memory := some
      { pagesMin := 1
        is64 := true
        data :=
          [{ offset := some 0, offsetType := some .i64, bytes := [] }] } }

def invalidActiveElementTableValidationModule : Module :=
  { funcs := []
    elements :=
      [{ tableIdx := some 0, offset := some 0,
         offsetType := some .i32, elemType := some .funcref }] }

def invalidActiveElementTypeValidationModule : Module :=
  { funcs := []
    tables := [{ min := 1, elemType := .externref }]
    elements :=
      [{ tableIdx := some 0, offset := some 0,
         offsetType := some .i32, elemType := some .funcref }] }

def validTable64ElementOffsetValidationModule : Module :=
  { funcs := []
    tables := [{ min := 1, is64 := true }]
    elements :=
      [{ tableIdx := some 0, offset := some 0,
         offsetType := some .i64, elemType := some .funcref }] }

def invalidDirectTailCallResultValidationModule : Module :=
  { funcs :=
      [{ body := [.returnCall 1], results := [.i32] },
       { body := [.constI64 0], results := [.i64] }] }

def validDirectTailCallValidationModule : Module :=
  { funcs :=
      [{ body := [.returnCall 1], results := [.i32] },
       { body := [.const 0], results := [.i32] }] }

def invalidIndirectTailCallResultValidationModule : Module :=
  { funcs :=
      [{ body := [.const 0, .returnCallIndirect 0 0], results := [.i32] }]
    types := [{ results := [.i64] }]
    gcTypes := [{ comp := .func { results := [.i64] } }]
    tables := [{ min := 1 }] }

def invalidReferenceTailCallResultValidationModule : Module :=
  { funcs :=
      [{ body := [.refNull, .returnCallRef 0], results := [.i32] }]
    types := [{ results := [.i64] }]
    gcTypes := [{ comp := .func { results := [.i64] } }] }

def invalidRefAsNonNullPolymorphicResultValidationModule : Module :=
  { funcs :=
      [{ body := [.unreachable, .refAsNonNull, .f32Abs] }] }

def invalidRefIsNullScalarValidationModule : Module :=
  { funcs :=
      [{ body := [.const 0, .refIsNull, .drop] }] }

def validPolymorphicReferenceValidationModule : Module :=
  { funcs :=
      [{ body := [.unreachable, .refAsNonNull, .refIsNull, .drop] }] }

def invalidImmutableArrayCopyValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.unreachable, .gc (.arrayCopy 0 1)] }]
    gcTypes :=
      [{ comp := .array { storage := .packed 8 } },
       { comp := .array { storage := .packed 8, isMut := true } }] }

def invalidMismatchedArrayCopyValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.unreachable, .gc (.arrayCopy 0 1)] }]
    gcTypes :=
      [{ comp := .array { storage := .packed 8, isMut := true } },
       { comp := .array { storage := .packed 16 } }] }

def validArrayCopyValidationModule : Module :=
  { funcs :=
      [{ params :=
          [.ref false (.concrete 0), .ref false (.concrete 1)]
         body :=
          [.localGet 0, .const 0, .localGet 1, .const 0, .const 0,
           .gc (.arrayCopy 0 1)] }]
    gcTypes :=
      [{ comp := .array { storage := .packed 8, isMut := true } },
       { comp := .array { storage := .packed 8 } }] }

def invalidTypedBlockResultValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.block 0 1 [.f32Const 0] [] [.i32], .drop] }] }

def invalidTypedBlockBranchValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.block 0 1 [.f32Const 0, .br 0] [] [.i32], .drop] }] }

def invalidTypedLoopParameterValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.f32Const 0,
           .loop 1 0 [.br 0] [.i32] []] }] }

def validTypedStructuredValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.const 7,
           .block 1 1 [.br 0] [.i32] [.i32],
           .drop] }] }

def invalidUnknownThrowValidationModule : Module :=
  { funcs := [{ body := [.throwI 0] }] }

def invalidThrowArgumentValidationModule : Module :=
  { tags := [{ params := [.i32] }]
    funcs := [{ body := [.throwI 0] }] }

def invalidThrowRefOperandValidationModule : Module :=
  { funcs := [{ body := [.throwRef] }] }

def invalidTryTableResultValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.tryTable 0 1 [] [] [] [.i32]],
         results := [.i32] }] }

def invalidCatchRefTargetValidationModule : Module :=
  { tags := [{}]
    funcs :=
      [{ body :=
          [.tryTable 0 0 [.catchRef 0 0] []] }] }

def validTryTableCatchValidationModule : Module :=
  { tags := [{}]
    funcs :=
      [{ body :=
          [.tryTable 0 0 [.catch 0 0] [.throwI 0]] }] }

def invalidBrOnNullScalarValidationModule : Module :=
  { funcs := [{ body := [.const 0, .brOnNull 0] }] }

def invalidBrOnNonNullTargetValidationModule : Module :=
  { funcs :=
      [{ body := [.refNullExtern, .brOnNonNull 0],
         results := [.i32] }] }

def validReferenceBranchValidationModule : Module :=
  { funcs :=
      [{ body := [.refNull, .brOnNull 0, .drop] }] }

def invalidBroadReturnCallRefValidationModule : Module :=
  { types := [{}]
    gcTypes := [{ comp := .func {} }]
    funcs :=
      [{ params := [.funcref],
         body := [.localGet 0, .returnCallRef 0] }] }

def validPreciseReturnCallRefValidationModule : Module :=
  { types := [{}]
    gcTypes := [{ comp := .func {} }]
    exports := [{ name := "callee", funcIdx := 1 }]
    funcs :=
      [{ body := [.refFunc 1, .returnCallRef 0] },
       { body := [], typeIdx := some 0 }] }

def invalidRefEqAnyValidationModule : Module :=
  { funcs :=
      [{ params := [.ref true .any],
         body := [.localGet 0, .localGet 0, .gc .refEq, .drop] }] }

/-! ### Unknown type indices in value types (`ref.wast:28-69`)

A concrete `(ref N)` / `(ref null N)` anywhere in a declaration must name a
declared type. -/

def invalidUnknownTypeInFuncTypeValidationModule : Module :=
  { funcs := [], types := [{ params := [.ref false (.concrete 1)] }] }

def invalidUnknownTypeInParamValidationModule : Module :=
  { funcs := [{ params := [.ref false (.concrete 1)], body := [] }] }

def invalidUnknownTypeInResultValidationModule : Module :=
  { funcs := [{ body := [.unreachable], results := [.ref false (.concrete 1)] }] }

def invalidUnknownTypeInLocalValidationModule : Module :=
  { funcs := [{ locals := [.ref true (.concrete 1)], body := [] }] }

def invalidUnknownTypeInGlobalValidationModule : Module :=
  { funcs := []
    globals :=
      [{ init := .funcref none, declaredType := some (.ref true (.concrete 1)),
         isMut := false }] }

def invalidUnknownTypeInLegacyGlobalInitValidationModule : Module :=
  { funcs := []
    globals :=
      [{ init := .funcref none
         initExpr := [.refNull (.ref true (.concrete 1))] }] }

def invalidUnknownTypeInDataOffsetValidationModule : Module :=
  { funcs := []
    memory := some
      { pagesMin := 1
        data :=
          [{ offset := some 0, bytes := []
             offsetExprPresent := true
             offsetExpr := [.refNull (.ref true (.concrete 1))] }] } }

def invalidUnknownTypeInTableValidationModule : Module :=
  { funcs := [], tables := [{ min := 10, elemType := .ref true (.concrete 1) }] }

def invalidUnknownTypeInElementSegmentValidationModule : Module :=
  { funcs := [], elements := [{ elemType := some (.ref false (.concrete 1)) }] }

def invalidUnknownTypeInBlockResultValidationModule : Module :=
  { funcs :=
      [{ body := [.block 0 1 [.unreachable] [] [.ref false (.concrete 1)], .drop] }] }

def invalidUnknownTypeInRefNullValidationModule : Module :=
  { funcs := [{ body := [.refNull (.ref true (.concrete 1)), .drop] }] }

/-- Cast source annotations must name a declared type even in unreachable code. -/
def invalidUnknownTypeInBrOnCastSourceValidationModule : Module :=
  { funcs :=
      [{ results := [.funcref],
         body :=
          [.unreachable,
           .gc (.brOnCast 0 true .noFunc (some (.ref true (.concrete 1)))),
           .drop, .unreachable] }] }

def invalidUnknownTypeInBrOnCastFailSourceValidationModule : Module :=
  { funcs :=
      [{ results := [.funcref],
         body :=
          [.unreachable,
           .gc (.brOnCastFail 0 true .noFunc (some (.ref true (.concrete 1)))),
           .drop, .unreachable] }] }

def validKnownTypeRefsValidationModule : Module :=
  { types := [{}]
    funcs :=
      [{ params := [.ref true (.concrete 0)], locals := [.ref true (.concrete 0)],
         body := [.localGet 0, .drop, .refNull (.ref true (.concrete 0)), .drop] }]
    tables := [{ min := 1, elemType := .ref true (.concrete 0) }] }

/-! ### Forward type references across recursion groups (`type-rec.wast:22,29`,
`type-equivalence.wast:77`)

A type definition may name only types in its own `rec` group or in earlier
ones, and a declared supertype must precede the type. -/

def invalidForwardTypeRefValidationModule : Module :=
  { funcs := []
    gcTypes :=
      [{ comp := .func { params := [.ref false (.concrete 1)] } },
       { comp := .func {} }] }

/-- The same forward reference in a module that fills only `types`: each
entry is then a singleton recursion group. -/
def invalidForwardFuncTypeRefValidationModule : Module :=
  { funcs := []
    types := [{ params := [.ref true (.concrete 1)] }, {}] }

/-- A `types`-only function type may name itself and earlier types. -/
def validSelfAndBackwardFuncTypeRefValidationModule : Module :=
  { funcs := []
    types := [{}, { params := [.ref true (.concrete 1), .ref true (.concrete 0)] }] }

def invalidForwardTypeRefAcrossRecGroupsValidationModule : Module :=
  { funcs := []
    gcTypes :=
      [{ comp := .func { params := [.ref false (.concrete 1)] }, recGroup := some 0 },
       { comp := .func {}, recGroup := some 1 }] }

def invalidForwardSupertypeValidationModule : Module :=
  { funcs := []
    gcTypes :=
      [{ comp := .func {}, super := some 1, «final» := false },
       { comp := .func {}, «final» := false }] }

def validForwardTypeRefWithinRecGroupValidationModule : Module :=
  { funcs := []
    gcTypes :=
      [{ comp := .func { params := [.ref false (.concrete 1)] }, recGroup := some 0 },
       { comp := .func { results := [.ref false (.concrete 0)] }, recGroup := some 0 }] }

def validationErrorIs (module : Module) (expected : String) : Bool :=
  match module.validate with
  | .error actual => actual == expected
  | .ok () => false

def validationSucceeds (module : Module) : Bool :=
  match module.validate with
  | .ok () => true
  | .error _ => false

def passiveDataWithoutMemoryModule : Module :=
  decodeOrDefault "(module (data \"payload\"))"

def activeDataWithoutMemoryModule : Module :=
  decodeOrDefault "(module (data (i32.const 0) \"payload\"))"

def floatConstantGlobalValidationModule : Module :=
  decodeOrDefault "(module (global f32 (f32.const 1)))"

def immutableArrayInitDataValidationModule : Module :=
  decodeOrDefault
    "(module
       (type $a (array i8))
       (data $d \"a\")
       (func (param (ref $a))
         (array.init_data $a 0
           (local.get 0) (i32.const 0) (i32.const 0) (i32.const 0))))"

def referenceArrayInitDataValidationModule : Module :=
  decodeOrDefault
    "(module
       (type $a (array (mut funcref)))
       (data $d \"a\")
       (func (param (ref $a))
         (array.init_data $a 0
           (local.get 0) (i32.const 0) (i32.const 0) (i32.const 0))))"

def preciseArrayConstructorValidationModule : Module :=
  decodeOrDefault
    "(module
       (type $a (array f32))
       (global (ref $a)
         (array.new $a (f32.const 1) (i32.const 3))))"

def crossTypedArrayGetValidationModule : Module :=
  decodeOrDefault
    "(module
       (type $bytes (array i8))
       (type $floats (array f32))
       (func (param (ref $bytes))
         (array.get $floats (local.get 0) (i32.const 0))
         drop))"

def declarativeFunctionReferenceValidationModule : Module :=
  decodeOrDefault
    "(module
       (elem declare func $f)
       (type $t (func))
       (func $f (type $t))
       (func (ref.func $f) drop))"

def preciseFunctionReferenceGlobalValidationModule : Module :=
  decodeOrDefault
    "(module
       (type $t (func))
       (elem declare func $f)
       (global (ref $t) (ref.func $f))
       (func $f (type $t)))"

def covariantElementTableValidationModule : Module :=
  decodeOrDefault
    "(module
       (type $t (func))
       (table 1 (ref null $t))
       (elem (table 0) (i32.const 0)
         (ref $t) (ref.func $f))
       (func $f (type $t)))"

def brOnNonNullRefinementValidationModule : Module :=
  decodeOrDefault
    "(module
       (type $t (func))
       (func (param (ref null $t))
         (drop
           (block (result (ref $t))
             (br_on_non_null 0 (local.get 0))
             unreachable))))"

theorem validator_rejects_unknown_type_in_func_type :
    validationErrorIs invalidUnknownTypeInFuncTypeValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_param :
    validationErrorIs invalidUnknownTypeInParamValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_result :
    validationErrorIs invalidUnknownTypeInResultValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_local :
    validationErrorIs invalidUnknownTypeInLocalValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_global :
    validationErrorIs invalidUnknownTypeInGlobalValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_legacy_global_init :
    validationErrorIs invalidUnknownTypeInLegacyGlobalInitValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_data_offset :
    validationErrorIs invalidUnknownTypeInDataOffsetValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_table :
    validationErrorIs invalidUnknownTypeInTableValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_element_segment :
    validationErrorIs invalidUnknownTypeInElementSegmentValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_block_result :
    validationErrorIs invalidUnknownTypeInBlockResultValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_ref_null :
    validationErrorIs invalidUnknownTypeInRefNullValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_br_on_cast_source :
    validationErrorIs invalidUnknownTypeInBrOnCastSourceValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_br_on_cast_fail_source :
    validationErrorIs invalidUnknownTypeInBrOnCastFailSourceValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_accepts_known_type_refs :
    validationSucceeds validKnownTypeRefsValidationModule = true := by decide +kernel

theorem validator_rejects_forward_type_ref :
    validationErrorIs invalidForwardTypeRefValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_forward_func_type_ref :
    validationErrorIs invalidForwardFuncTypeRefValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_accepts_self_and_backward_func_type_refs :
    validationSucceeds validSelfAndBackwardFuncTypeRefValidationModule = true := by
  decide +kernel

theorem validator_rejects_forward_type_ref_across_rec_groups :
    validationErrorIs invalidForwardTypeRefAcrossRecGroupsValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_forward_supertype :
    validationErrorIs invalidForwardSupertypeValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_accepts_forward_type_ref_within_rec_group :
    validationSucceeds validForwardTypeRefWithinRecGroupValidationModule = true := by
  decide +kernel

theorem validator_accepts_passive_data_without_linear_memory :
    passiveDataWithoutMemoryModule.dataWithoutMemory = false ∧
      validationSucceeds passiveDataWithoutMemoryModule = true := by cbv

theorem validator_rejects_active_data_without_linear_memory :
    activeDataWithoutMemoryModule.dataWithoutMemory = true ∧
      validationErrorIs activeDataWithoutMemoryModule "unknown memory" = true := by cbv

theorem validator_accepts_float_constant_global :
    validationSucceeds floatConstantGlobalValidationModule = true := by cbv

theorem validator_rejects_immutable_array_init_data :
    validationErrorIs immutableArrayInitDataValidationModule
      "immutable array" = true := by cbv

theorem validator_rejects_reference_array_init_data :
    validationErrorIs referenceArrayInitDataValidationModule
      "array type is not numeric or vector" = true := by cbv

theorem validator_accepts_precise_array_constructor_result :
    validationSucceeds preciseArrayConstructorValidationModule = true := by cbv

theorem validator_rejects_cross_typed_array_get :
    validationErrorIs crossTypedArrayGetValidationModule
      "type mismatch" = true := by cbv

theorem validator_accepts_declarative_function_reference :
    validationSucceeds declarativeFunctionReferenceValidationModule = true := by cbv

theorem validator_accepts_precise_function_reference_global :
    validationSucceeds preciseFunctionReferenceGlobalValidationModule = true := by cbv

theorem validator_accepts_nonnull_element_for_nullable_table :
    validationSucceeds covariantElementTableValidationModule = true := by cbv

theorem validator_accepts_br_on_non_null_refinement :
    validationSucceeds brOnNonNullRefinementValidationModule = true := by cbv

theorem validator_rejects_implicit_select_on_funcref :
    validationErrorIs invalidImplicitSelectOnFuncrefValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_implicit_select_on_externref :
    validationErrorIs invalidImplicitSelectOnExternrefValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_select_on_funcref :
    validationSucceeds validTypedSelectOnFuncrefValidationModule = true := by decide +kernel

theorem validator_rejects_typed_select_unknown_type :
    validationErrorIs invalidTypedSelectUnknownTypeValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_typed_select_without_result :
    validationErrorIs invalidTypedSelectNoResultValidationModule
      "invalid result arity" = true := by decide +kernel

theorem validator_rejects_typed_select_with_two_results :
    validationErrorIs invalidTypedSelectTwoResultsValidationModule
      "invalid result arity" = true := by decide +kernel

theorem validator_accepts_typed_select_after_unreachable :
    validationSucceeds validTypedSelectAfterUnreachableValidationModule = true := by decide +kernel

theorem validator_accepts_untyped_numeric_select :
    validationSucceeds validUntypedSelectNumericValidationModule = true := by decide +kernel

theorem validator_rejects_typed_select_unknown_type_after_unmodelled :
    validationErrorIs invalidTypedSelectUnknownTypeAfterUnmodelledValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_typed_select_without_result_after_unmodelled :
    validationErrorIs invalidTypedSelectNoResultAfterUnmodelledValidationModule
      "invalid result arity" = true := by decide +kernel

theorem validator_accepts_typed_select_after_unmodelled :
    validationSucceeds validTypedSelectAfterUnmodelledValidationModule = true := by
  decide +kernel

theorem decoder_keeps_unfolded_select_annotation :
    decodedSelectAnnotations unfoldedFuncrefSelectWat = some [some [.funcref]] := by cbv

theorem decoder_keeps_folded_select_annotation :
    decodedSelectAnnotations foldedFuncrefSelectWat = some [some [.funcref]] := by cbv

theorem decoder_keeps_named_ref_select_annotation :
    decodedSelectAnnotations namedRefSelectWat = some [some [.ref true (.named "t")]] := by
  cbv

theorem decoder_keeps_indexed_ref_select_annotation :
    decodedSelectAnnotations indexedRefSelectWat =
      some [some [.ref false (.concrete 0)]] := by cbv

theorem decoder_keeps_untyped_select_unannotated :
    decodedSelectAnnotations untypedSelectWat = some [none] := by cbv

theorem decoder_keeps_empty_select_annotation :
    decodedSelectAnnotations emptySelectAnnotationWat = some [some []] := by cbv

theorem decoder_joins_select_annotations :
    decodedSelectAnnotations twoSelectAnnotationsWat = some [some [.i32, .i32]] := by cbv

theorem decoder_keeps_unknown_type_select_annotation :
    decodedSelectAnnotations unknownTypeSelectAnnotationWat =
      some [some [.ref true (.concrete 5)]] := by cbv

theorem validator_accepts_decoded_typed_selects :
    (validationSucceeds (decodeOrDefault unfoldedFuncrefSelectWat) &&
      validationSucceeds (decodeOrDefault foldedFuncrefSelectWat) &&
      validationSucceeds (decodeOrDefault namedRefSelectWat) &&
      validationSucceeds (decodeOrDefault indexedRefSelectWat)) = true := by cbv

theorem validator_rejects_decoded_empty_select_annotation :
    validationErrorIs (decodeOrDefault emptySelectAnnotationWat)
      "invalid result arity" = true := by cbv

theorem validator_rejects_decoded_two_select_annotations :
    validationErrorIs (decodeOrDefault twoSelectAnnotationsWat)
      "invalid result arity" = true := by cbv

theorem validator_rejects_decoded_unknown_type_select_annotation :
    validationErrorIs (decodeOrDefault unknownTypeSelectAnnotationWat)
      "unknown type" = true := by cbv

theorem decoder_rejects_malformed_select_atom :
    decodeErrorOf malformedAtomSelectWat = some "malformed select result type" := by cbv

theorem decoder_rejects_malformed_select_nested_form :
    decodeErrorOf malformedNestedSelectWat = some "malformed select result type" := by cbv

theorem decoder_rejects_malformed_select_heap_type :
    decodeErrorOf malformedHeapTypeSelectWat = some "malformed select result type" := by cbv

theorem decoder_rejects_malformed_folded_select_atom :
    decodeErrorOf malformedAtomFoldedSelectWat = some "malformed select result type" := by
  cbv

theorem decoder_rejects_malformed_folded_select_nested_form :
    decodeErrorOf malformedNestedFoldedSelectWat = some "malformed select result type" := by
  cbv

theorem validator_rejects_unknown_data_drop :
    validationErrorIs invalidDataDropModule "unknown data segment" = true := by decide +kernel

theorem validator_rejects_unknown_memory_init_segment :
    validationErrorIs invalidMemoryInitIndexModule
      "unknown data segment" = true := by decide +kernel

theorem validator_accepts_typed_memory64_init :
    validationSucceeds validMemoryInit64ValidationModule = true := by decide +kernel

theorem validator_rejects_non_nullable_table_element :
    validationErrorIs invalidNonNullableTableElementValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_non_nullable_concrete_table_element :
    validationErrorIs invalidNonNullableConcreteTableElementValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_imported_non_nullable_table :
    validationSucceeds validImportedNonNullableTableValidationModule = true := by decide +kernel

theorem validator_accepts_nullable_concrete_table_element :
    validationSucceeds validNullableConcreteTableElementValidationModule = true := by decide +kernel

theorem validator_rejects_reversed_table_limits :
    validationErrorIs invalidReversedTableLimitsValidationModule
      "size minimum must not be greater than maximum" = true := by decide +kernel

theorem validator_rejects_reversed_table64_limits :
    validationErrorIs invalidReversedTable64LimitsValidationModule
      "size minimum must not be greater than maximum" = true := by decide +kernel

theorem validator_rejects_reversed_imported_table_limits :
    validationErrorIs invalidReversedImportedTableLimitsValidationModule
      "size minimum must not be greater than maximum" = true := by decide +kernel

theorem validator_rejects_oversized_table_min :
    validationErrorIs invalidOversizedTableMinValidationModule
      "table size" = true := by decide +kernel

theorem validator_rejects_oversized_table_max :
    validationErrorIs invalidOversizedTableMaxValidationModule
      "table size" = true := by decide +kernel

theorem validator_accepts_large_table64_limits :
    validationSucceeds validLargeTable64LimitsValidationModule = true := by decide +kernel

theorem validator_accepts_equal_table_limits :
    validationSucceeds validEqualTableLimitsValidationModule = true := by decide +kernel

theorem validator_accepts_unbounded_table :
    validationSucceeds validUnboundedTableValidationModule = true := by decide +kernel

theorem validator_rejects_reversed_memory_limits :
    validationErrorIs invalidReversedMemoryLimitsValidationModule
      "size minimum must not be greater than maximum" = true := by decide +kernel

theorem validator_rejects_memory32_minimum_over_limit :
    validationErrorIs invalidMemory32MinOverLimitValidationModule
      "memory size" = true := by decide +kernel

theorem validator_rejects_memory32_maximum_over_limit :
    validationErrorIs invalidMemory32MaxOverLimitValidationModule
      "memory size" = true := by decide +kernel

theorem validator_accepts_memory64_above_memory32_limit :
    validationSucceeds validMemory64AboveMemory32LimitValidationModule = true := by decide +kernel

/-! Decoded memory bounds must be checked before `UInt32` clamping loses
information. Successful cases require both decoding and validation to succeed;
a decoder failure cannot silently fall back to an empty module. -/

private def validateDecodedModule (wat : String) : Except String Unit := do
  let m ← Wasm.Decoder.Wat.decode wat
  m.validate

theorem decoder_rejects_reversed_memory64_limits_before_clamping :
    decodeErrorOf "(module (memory i64 4294967296 4294967295))" =
      some "size minimum must not be greater than maximum" := by cbv

theorem decoder_rejects_reversed_memory64_limits_above_clamp :
    decodeErrorOf "(module (memory i64 4294967297 4294967296))" =
      some "size minimum must not be greater than maximum" := by cbv

theorem decoder_rejects_reversed_imported_memory64_limits :
    decodeErrorOf "(module (import \"M\" \"m\" (memory i64 4294967296 4294967295)))" =
      some "size minimum must not be greater than maximum" := by cbv

theorem decoder_rejects_reversed_extra_memory64_limits :
    decodeErrorOf "(module (memory 0) (memory i64 4294967296 4294967295))" =
      some "size minimum must not be greater than maximum" := by cbv

-- 2^48 = 281474976710656 pages is inclusive for both declared bounds.
theorem validator_accepts_decoded_memory64_minimum_at_limit :
    validateDecodedModule "(module (memory i64 281474976710656))" = .ok () := by cbv

theorem validator_accepts_decoded_memory64_maximum_at_limit :
    validateDecodedModule "(module (memory i64 0 281474976710656))" = .ok () := by cbv

theorem validator_accepts_decoded_memory64_equal_limits_at_limit :
    validateDecodedModule
      "(module (memory i64 281474976710656 281474976710656))" = .ok () := by cbv

theorem decoder_rejects_memory64_minimum_over_limit :
    decodeErrorOf "(module (memory i64 281474976710657))" = some "memory size" := by cbv

theorem decoder_rejects_memory64_maximum_over_limit :
    decodeErrorOf "(module (memory i64 0 281474976710657))" = some "memory size" := by cbv

theorem decoder_rejects_memory64_minimum_over_limit_with_maximum :
    decodeErrorOf "(module (memory i64 281474976710657 281474976710657))" =
      some "memory size" := by cbv

theorem validator_rejects_decoded_imported_memory32_over_limit :
    validateDecodedModule "(module (import \"M\" \"m\" (memory 65537)))" =
      .error "memory size" := by cbv

theorem validator_rejects_decoded_extra_memory32_over_limit :
    validateDecodedModule "(module (memory 0) (memory 0 65537))" =
      .error "memory size" := by cbv

theorem validator_rejects_memory_fill_without_memory :
    validationErrorIs invalidMemoryFillWithoutMemoryModule
      "unknown memory" = true := by decide +kernel

theorem validator_accepts_typed_memory64_fill :
    validationSucceeds validMemoryFill64ValidationModule = true := by decide +kernel

theorem validator_rejects_mistyped_memory64_copy_length :
    validationErrorIs invalidMemoryCopy64LengthModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_memory64_copy :
    validationSucceeds validMemoryCopy64ValidationModule = true := by decide +kernel

theorem validator_rejects_br_on_cast_nullable_to_non_null_label :
    validationErrorIs invalidBrOnCastNullableToNonNullLabelValidationModule
      "type mismatch" = true := by decide +kernel

theorem br_on_cast_unannotated_requires_target_subtype :
    invalidUnannotatedUpcastErrorIs false = true := by decide +kernel

theorem br_on_cast_fail_unannotated_requires_target_subtype :
    invalidUnannotatedUpcastErrorIs true = true := by decide +kernel

theorem validator_rejects_br_on_cast_target_not_subtype :
    validationErrorIs invalidBrOnCastTargetNotSubtypeValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_br_on_cast_struct_to_array :
    validationErrorIs invalidBrOnCastStructToArrayValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_br_on_cast_fail_nullable_fallthrough :
    validationErrorIs invalidBrOnCastFailNullableFallthroughValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_br_on_cast_i31 :
    validationSucceeds validBrOnCastI31ValidationModule = true := by decide +kernel

theorem validator_accepts_br_on_cast_fail_struct :
    validationSucceeds validBrOnCastFailStructValidationModule = true := by decide +kernel

theorem validator_accepts_br_on_cast_func_to_nullfunc :
    validationSucceeds validBrOnCastFuncToNullFuncValidationModule = true := by
  decide +kernel

theorem validator_accepts_br_on_cast_fail_types_only_func :
    validationSucceeds validBrOnCastFailTypesOnlyFuncValidationModule = true := by
  decide +kernel

theorem validator_rejects_br_on_cast_func_to_nullref :
    validationErrorIs invalidBrOnCastFuncToNullRefValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_br_on_cast_upcasts_operands_below :
    validationErrorIs invalidBrOnCastUpcastsOperandsBelowValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_ref_test_across_hierarchies :
    validationErrorIs invalidRefTestAcrossHierarchiesValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_ref_test_and_cast :
    validationSucceeds validRefTestAndCastValidationModule = true := by decide +kernel

theorem validator_rejects_br_on_cast_to_zero_result_label :
    validationErrorIs invalidBrOnCastZeroResultLabelValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_br_on_cast_fail_to_zero_result_label :
    validationErrorIs invalidBrOnCastFailZeroResultLabelValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_br_on_cast_multi_value_label :
    validationSucceeds validBrOnCastMultiValueLabelValidationModule = true := by decide +kernel

theorem validator_accepts_br_on_cast_fail_multi_value_label :
    validationSucceeds validBrOnCastFailMultiValueLabelValidationModule = true := by
  decide +kernel

theorem validator_accepts_br_on_cast_arity_only_label :
    validationSucceeds validBrOnCastArityOnlyLabelValidationModule = true := by decide +kernel

theorem validator_accepts_br_on_cast_fail_arity_only_label :
    validationSucceeds validBrOnCastFailArityOnlyLabelValidationModule = true := by
  decide +kernel

/-! Stack shapes (top first) left by `br_on_cast 0 anyref (ref i31)`: the
fall-through keeps `(ref null any)` (the source minus the non-null target) for
`br_on_cast` and `(ref i31)` for `br_on_cast_fail`, above the label's `t*`. -/

theorem br_on_cast_rejects_zero_result_label :
    brOnCastErrorIs [(0, some [])] false "type mismatch" = true := by decide +kernel

theorem br_on_cast_fail_rejects_zero_result_label :
    brOnCastErrorIs [(0, some [])] true "type mismatch" = true := by decide +kernel

theorem br_on_cast_rejects_zero_arity_only_label :
    brOnCastErrorIs [(0, none)] false "type mismatch" = true := by decide +kernel

theorem br_on_cast_fail_rejects_zero_arity_only_label :
    brOnCastErrorIs [(0, none)] true "type mismatch" = true := by decide +kernel

theorem br_on_cast_one_reference_label_stack :
    brOnCastStack [(1, some [.ref false .i31])] [] false =
      some [some (.ref true .any)] := by decide +kernel

theorem br_on_cast_fail_one_reference_label_stack :
    brOnCastStack [(1, some [.anyref])] [] true = some [some (.ref false .i31)] := by
  decide +kernel

theorem br_on_cast_multi_value_label_stack :
    brOnCastStack [(2, some [.i32, .ref false .i31])] [some .i32] false =
      some [some (.ref true .any), some .i32] := by decide +kernel

theorem br_on_cast_fail_multi_value_label_stack :
    brOnCastStack [(2, some [.i32, .anyref])] [some .i32] true =
      some [some (.ref false .i31), some .i32] := by decide +kernel

theorem br_on_cast_arity_only_label_stack :
    brOnCastStack [(2, none)] [some .i32] false =
      some [some (.ref true .any), some .i32] := by decide +kernel

theorem br_on_cast_fail_arity_only_label_stack :
    brOnCastStack [(2, none)] [some .i32] true =
      some [some (.ref false .i31), some .i32] := by decide +kernel

theorem validator_rejects_load_without_memory :
    validationErrorIs invalidLoadWithoutMemoryModule
      "unknown memory" = true := by decide +kernel

theorem validator_rejects_mistyped_memory64_load_address :
    validationErrorIs invalidMemory64LoadAddressModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_memory64_load :
    validationSucceeds validMemory64LoadValidationModule = true := by decide +kernel

theorem validator_accepts_typed_memory64_i64_store :
    validationSucceeds validMemory64I64StoreValidationModule = true := by decide +kernel

theorem validator_rejects_memory_size_without_memory :
    validationErrorIs invalidMemorySizeWithoutMemoryModule
      "unknown memory" = true := by decide +kernel

theorem validator_accepts_typed_memory64_size :
    validationSucceeds validMemory64SizeValidationModule = true := by decide +kernel

theorem validator_rejects_mistyped_memory64_grow_delta :
    validationErrorIs invalidMemory64GrowDeltaModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_memory64_grow :
    validationSucceeds validMemory64GrowValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_global_get :
    validationErrorIs invalidGlobalGetIndexModule
      "unknown global" = true := by decide +kernel

theorem validator_rejects_unknown_global_set :
    validationErrorIs invalidGlobalSetIndexModule
      "unknown global" = true := by decide +kernel

theorem validator_rejects_immutable_global_set :
    validationErrorIs invalidImmutableGlobalSetModule
      "immutable global" = true := by decide +kernel

theorem validator_rejects_mistyped_global_initializer :
    validationErrorIs invalidGlobalInitializerTypeModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_nonconstant_global_initializer :
    validationErrorIs invalidGlobalInitializerInstructionModule
      "constant expression required" = true := by decide +kernel

theorem validator_rejects_forward_global_initializer :
    validationErrorIs invalidForwardGlobalInitializerModule
      "unknown global" = true := by decide +kernel

theorem validator_rejects_unknown_element_drop :
    validationErrorIs invalidElemDropModule
      "unknown element segment" = true := by decide +kernel

theorem validator_rejects_unknown_table_init_table :
    validationErrorIs invalidTableInitTableModule "unknown table" = true := by decide +kernel

theorem validator_rejects_unknown_table_init_element :
    validationErrorIs invalidTableInitElementModule
      "unknown element segment" = true := by decide +kernel

theorem validator_accepts_typed_table64_init :
    validationSucceeds validTableInit64ValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_table_get :
    validationErrorIs invalidTableGetIndexModule "unknown table" = true := by decide +kernel

theorem validator_accepts_typed_table64_fill :
    validationSucceeds validTable64FillValidationModule = true := by decide +kernel

theorem validator_accepts_typed_mixed_table_copy :
    validationSucceeds validMixedTableCopyValidationModule = true := by decide +kernel

theorem validator_rejects_mistyped_mixed_table_copy_length :
    validationErrorIs invalidMixedTableCopyLengthModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_unknown_direct_call :
    validationErrorIs invalidDirectCallIndexModule
      "unknown function" = true := by decide +kernel

theorem validator_accepts_typed_imported_call :
    validationSucceeds validImportedCallValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_indirect_call_type :
    validationErrorIs invalidIndirectCallTypeModule
      "unknown type" = true := by decide +kernel

theorem validator_accepts_typed_table64_indirect_call :
    validationSucceeds validTable64IndirectCallValidationModule = true := by decide +kernel

theorem validator_rejects_indirect_call_through_externref_table :
    validationErrorIs invalidIndirectCallExternrefTableValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_return_call_indirect_through_externref_table :
    validationErrorIs invalidReturnCallIndirectExternrefTableValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_indirect_calls_through_types_only_func_table :
    validationSucceeds validIndirectCallTypesOnlyFuncTableValidationModule = true ∧
      validationSucceeds validReturnCallIndirectTypesOnlyFuncTableValidationModule = true := by
  decide +kernel

theorem validator_rejects_indirect_call_through_struct_table :
    validationErrorIs invalidIndirectCallStructTableValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_indirect_call_through_concrete_func_table :
    validationSucceeds validIndirectCallConcreteFuncTableValidationModule = true := by
  decide +kernel

theorem validator_rejects_unknown_ref_func :
    validationErrorIs invalidRefFuncIndexModule
      "unknown function" = true := by decide +kernel

theorem validator_rejects_extra_block_value :
    validationErrorIs invalidStructuredBlockExtraValueModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_missing_block_result :
    validationErrorIs invalidStructuredBlockMissingResultModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_mismatched_if_results :
    validationErrorIs invalidStructuredIfResultMismatchModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_branch_stack_polymorphism :
    validationSucceeds validStructuredBranchPolymorphicModule = true := by decide +kernel

theorem validator_rejects_invalid_simd_lane :
    validationErrorIs invalidSimdExtractLaneModule
      "invalid lane index" = true := by decide +kernel

theorem validator_rejects_mistyped_simd_splat :
    validationErrorIs invalidSimdSplatOperandModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_simd_splat :
    validationSucceeds validSimdSplatValidationModule = true := by decide +kernel

theorem validator_rejects_simd_load_without_memory :
    validationErrorIs invalidSimdLoadWithoutMemoryModule
      "unknown memory" = true := by decide +kernel

theorem validator_accepts_memory64_simd_load :
    validationSucceeds validMemory64SimdLoadValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_local :
    validationErrorIs invalidLocalIndexValidationModule
      "unknown local" = true := by decide +kernel

theorem validator_rejects_unknown_local_after_unreachable :
    validationErrorIs invalidUnreachableLocalIndexValidationModule
      "unknown local" = true := by decide +kernel

theorem validator_accepts_param_and_local_indices :
    validationSucceeds validParamAndLocalIndexValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_function_export :
    validationErrorIs invalidFunctionExportValidationModule
      "unknown function" = true := by decide +kernel

theorem validator_rejects_duplicate_cross_kind_export :
    validationErrorIs invalidDuplicateCrossKindExportValidationModule
      "duplicate export name" = true := by decide +kernel

theorem validator_rejects_duplicate_tag_export :
    validationErrorIs invalidDuplicateTagExportValidationModule
      "duplicate export name" = true := by decide +kernel

theorem validator_accepts_tag_export :
    validationSucceeds validTagExportValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_tag_export :
    validationErrorIs invalidTagExportIndexValidationModule
      "unknown tag" = true := by decide +kernel

theorem validator_rejects_start_signature :
    validationErrorIs invalidStartSignatureValidationModule
      "start function" = true := by decide +kernel

theorem validator_rejects_unknown_start_function :
    validationErrorIs invalidStartIndexValidationModule
      "unknown function" = true := by decide +kernel

theorem validator_accepts_imported_start_function :
    validationSucceeds validImportedStartValidationModule = true := by decide +kernel

theorem validator_rejects_decoder_synthesized_data_memory :
    validationErrorIs invalidSyntheticDataMemoryValidationModule
      "unknown memory" = true := by decide +kernel

theorem validator_rejects_mistyped_data_offset :
    validationErrorIs invalidDataOffsetTypeValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_memory64_data_offset :
    validationSucceeds validMemory64DataOffsetValidationModule = true := by decide +kernel

theorem validator_rejects_active_element_without_table :
    validationErrorIs invalidActiveElementTableValidationModule
      "unknown table" = true := by decide +kernel

theorem validator_rejects_active_element_type_mismatch :
    validationErrorIs invalidActiveElementTypeValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_table64_element_offset :
    validationSucceeds validTable64ElementOffsetValidationModule = true := by decide +kernel

theorem validator_rejects_direct_tail_call_result_mismatch :
    validationErrorIs invalidDirectTailCallResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_direct_tail_call :
    validationSucceeds validDirectTailCallValidationModule = true := by decide +kernel

theorem validator_rejects_indirect_tail_call_result_mismatch :
    validationErrorIs invalidIndirectTailCallResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_reference_tail_call_result_mismatch :
    validationErrorIs invalidReferenceTailCallResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_polymorphic_ref_as_non_null_result :
    validationErrorIs invalidRefAsNonNullPolymorphicResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_ref_is_null_on_scalar :
    validationErrorIs invalidRefIsNullScalarValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_polymorphic_reference_operations :
    validationSucceeds validPolymorphicReferenceValidationModule = true := by decide +kernel

theorem validator_rejects_copy_into_immutable_array :
    validationErrorIs invalidImmutableArrayCopyValidationModule
      "immutable array" = true := by decide +kernel

theorem validator_rejects_mismatched_array_copy :
    validationErrorIs invalidMismatchedArrayCopyValidationModule
      "array types do not match" = true := by decide +kernel

theorem validator_accepts_matching_array_copy :
    validationSucceeds validArrayCopyValidationModule = true := by decide +kernel

theorem validator_rejects_typed_block_result_mismatch :
    validationErrorIs invalidTypedBlockResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_typed_block_branch_mismatch :
    validationErrorIs invalidTypedBlockBranchValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_typed_loop_parameter_mismatch :
    validationErrorIs invalidTypedLoopParameterValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_structured_control :
    validationSucceeds validTypedStructuredValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_throw_tag :
    validationErrorIs invalidUnknownThrowValidationModule
      "unknown tag" = true := by decide +kernel

theorem validator_rejects_missing_throw_argument :
    validationErrorIs invalidThrowArgumentValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_missing_throw_ref_operand :
    validationErrorIs invalidThrowRefOperandValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_try_table_result_mismatch :
    validationErrorIs invalidTryTableResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_catch_ref_target_mismatch :
    validationErrorIs invalidCatchRefTargetValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_try_table_catch :
    validationSucceeds validTryTableCatchValidationModule = true := by decide +kernel

theorem validator_rejects_br_on_null_scalar :
    validationErrorIs invalidBrOnNullScalarValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_br_on_non_null_target_mismatch :
    validationErrorIs invalidBrOnNonNullTargetValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_reference_branch :
    validationSucceeds validReferenceBranchValidationModule = true := by decide +kernel

theorem validator_rejects_broad_return_call_ref :
    validationErrorIs invalidBroadReturnCallRefValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_precise_return_call_ref :
    validationSucceeds validPreciseReturnCallRefValidationModule = true := by decide +kernel

theorem validator_rejects_ref_eq_on_anyref :
    validationErrorIs invalidRefEqAnyValidationModule
      "type mismatch" = true := by decide +kernel

/-! ### Local initialization (function-references proposal)

A local whose type has no default value (a non-nullable reference) may only be
read after `local.set`/`local.tee` on every path, and a structured construct
forgets the initializations made inside it when it ends. Mirrors
`local_init.wast` and `func.wast:660`. -/

def invalidUninitializedLocalValidationModule : Module :=
  { funcs :=
      [{ locals := [.ref false .«extern»],
         body := [.localGet 0, .drop] }] }

def invalidUninitializedLocalAfterBlockValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.block 0 0 [.localGet 0, .localSet 1, .localGet 0, .localTee 1, .drop],
           .localGet 1, .drop] }] }

def invalidUninitializedLocalInElseValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.const 0,
           .iff 0 0 [.localGet 0, .localSet 1] [.localGet 1, .drop]] }] }

def invalidUninitializedLocalFromIfValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.const 0,
           .iff 0 0 [.localGet 0, .localSet 1] [.localGet 0, .localSet 1],
           .localGet 1, .drop] }] }

def invalidUninitializedConcreteLocalValidationModule : Module :=
  { types := [{ params := [], results := [] }]
    funcs :=
      [{ locals := [.ref false (.concrete 0)],
         body := [.localGet 0, .drop] }] }

def validInitializedLocalAfterSetValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.localGet 0, .localSet 1, .localGet 1],
         results := [.ref false .«extern»] }] }

def validInitializedLocalAfterTeeValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.localGet 0, .localTee 1, .drop, .localGet 1],
         results := [.ref false .«extern»] }] }

def validInitializedLocalReadInBlockValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.localGet 0, .localSet 1, .block 0 1 [.localGet 1]],
         results := [.ref false .«extern»] }] }

def validDefaultableLocalReadBeforeSetValidationModule : Module :=
  { funcs :=
      [{ locals := [.externref, .i32],
         body := [.localGet 0, .drop, .localGet 1, .drop] }] }

/-! Structured constructs other than `block`/`if`: a `loop` or `try_table`
body starts from the initializations made before it and forgets its own when
it ends, at any nesting depth. Stack polymorphism after `unreachable` does not
initialize a local, while a `local.set` in unreachable code still does. -/

def invalidUninitializedLocalAfterLoopValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.loop 0 0 [.localGet 0, .localSet 1], .localGet 1, .drop] }] }

def validInitializedLocalReadInLoopValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.localGet 0, .localSet 1, .loop 0 0 [.localGet 1, .drop]] }] }

def validLocalSetThenReadInLoopValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.loop 0 0 [.localGet 0, .localSet 1, .localGet 1, .drop]] }] }

def invalidUninitializedLocalAfterTryTableValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.tryTable 0 0 [] [.localGet 0, .localSet 1] [] [], .localGet 1, .drop] }] }

def validInitializedLocalReadInTryTableValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.localGet 0, .localSet 1, .tryTable 0 0 [] [.localGet 1, .drop] [] []] }] }

def invalidUninitializedLocalAfterNestedBlockValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.block 0 0 [.block 0 0 [.localGet 0, .localSet 1], .localGet 1, .drop]] }] }

def validInitializedLocalReadInNestedBlockValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.localGet 0, .localSet 1,
           .block 0 0 [.loop 0 0 [.block 0 0 [.localGet 1, .drop]]]] }] }

def invalidUninitializedLocalAfterUnreachableValidationModule : Module :=
  { funcs :=
      [{ locals := [.ref false .«extern»],
         body := [.unreachable, .localGet 0, .drop] }] }

def validLocalSetInUnreachableCodeValidationModule : Module :=
  { funcs :=
      [{ locals := [.ref false .«extern»],
         body := [.unreachable, .localSet 0, .localGet 0, .drop] }] }

theorem validator_rejects_uninitialized_local :
    validationErrorIs invalidUninitializedLocalValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_local_after_block :
    validationErrorIs invalidUninitializedLocalAfterBlockValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_local_in_else :
    validationErrorIs invalidUninitializedLocalInElseValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_local_from_if :
    validationErrorIs invalidUninitializedLocalFromIfValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_concrete_local :
    validationErrorIs invalidUninitializedConcreteLocalValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_accepts_initialized_local_after_set :
    validationSucceeds validInitializedLocalAfterSetValidationModule = true := by decide +kernel

theorem validator_accepts_initialized_local_after_tee :
    validationSucceeds validInitializedLocalAfterTeeValidationModule = true := by decide +kernel

theorem validator_accepts_initialized_local_read_in_block :
    validationSucceeds validInitializedLocalReadInBlockValidationModule = true := by decide +kernel

theorem validator_accepts_defaultable_local_read_before_set :
    validationSucceeds validDefaultableLocalReadBeforeSetValidationModule = true := by decide +kernel

theorem validator_rejects_uninitialized_local_after_loop :
    validationErrorIs invalidUninitializedLocalAfterLoopValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_accepts_initialized_local_read_in_loop :
    validationSucceeds validInitializedLocalReadInLoopValidationModule = true := by
  decide +kernel

theorem validator_accepts_local_set_then_read_in_loop :
    validationSucceeds validLocalSetThenReadInLoopValidationModule = true := by
  decide +kernel

theorem validator_rejects_uninitialized_local_after_try_table :
    validationErrorIs invalidUninitializedLocalAfterTryTableValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_accepts_initialized_local_read_in_try_table :
    validationSucceeds validInitializedLocalReadInTryTableValidationModule = true := by
  decide +kernel

theorem validator_rejects_uninitialized_local_after_nested_block :
    validationErrorIs invalidUninitializedLocalAfterNestedBlockValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_accepts_initialized_local_read_in_nested_block :
    validationSucceeds validInitializedLocalReadInNestedBlockValidationModule = true := by
  decide +kernel

theorem validator_rejects_uninitialized_local_after_unreachable :
    validationErrorIs invalidUninitializedLocalAfterUnreachableValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_accepts_local_set_in_unreachable_code :
    validationSucceeds validLocalSetInUnreachableCodeValidationModule = true := by
  decide +kernel

/-! ### GC default initialization

Every struct field or array element must have a default value, even in nested
or unreachable code, or after an instruction unsupported by the partial stack
checker. -/

private def defaultInitValidationModule (body : Program)
    (storage : StorageType) (isMut : Bool) : Module :=
  { gcTypes :=
      [{ comp := .struct [] },
       { comp := .struct [{ storage := .val .i32 }, { storage, isMut }] },
       { comp := .array { storage, isMut } }]
    funcs := [{ body }] }

theorem validator_rejects_nondefaultable_gc_defaults :
    ([([.gc (.structNewDefault 1), .drop], "field type is not defaultable"),
      ([.const 1, .gc (.arrayNewDefault 2), .drop], "array type is not defaultable")] :
      List (Program × String)).all (fun (body, expected) =>
      ([(body, false), (body, true),
        ([.block 0 0 body], false),
        ([.gc (.structNewDefault 0), .drop] ++ body, false),
        ([.unreachable] ++ body, false)] : List (Program × Bool)).all
        (fun (body, isMut) =>
          validationErrorIs
            (defaultInitValidationModule body (.val (.ref false (.concrete 0))) isMut)
            expected)) = true := by cbv

theorem validator_rejects_nondefaultable_gc_defaults_global :
    ([(1, [.gc (.structNewDefault 1)], "field type is not defaultable"),
      (2, [.const 1, .gc (.arrayNewDefault 2)], "array type is not defaultable")] :
      List (Nat × Program × String)).all
      (fun (typeIndex, initializer, expected) =>
        ([(some initializer, []), (none, initializer)] : List (Option Program × Program)).all
          (fun (sourceInit, initExpr) =>
            validationErrorIs
              { (defaultInitValidationModule [] (.val (.ref false (.concrete 0))) false) with
                funcs := []
                globals := [{ init := .anyref none,
                              declaredType := some (.ref false (.concrete typeIndex)),
                              sourceInit, initExpr }] }
              expected)) = true := by cbv

theorem validator_rejects_gc_defaults_invalid_type :
    ([([.gc (.structNewDefault 2), .drop], "non-structure type"),
      ([.const 1, .gc (.arrayNewDefault 1), .drop], "non-array type"),
      ([.gc (.structNewDefault 3), .drop], "unknown type"),
      ([.const 1, .gc (.arrayNewDefault 3), .drop], "unknown type")] :
      List (Program × String)).all (fun (body, expected) =>
      validationErrorIs (defaultInitValidationModule body (.val .i32) false)
        expected) = true := by cbv

theorem validator_accepts_defaultable_gc_defaults :
    ([.packed 8, .packed 16, .val .i32, .val .i64, .val .f32, .val .f64,
      .val .v128, .val .funcref, .val .externref, .val .exnref, .val .anyref,
      .val (.ref true (.concrete 0))] : List StorageType).all
      (fun storage =>
        ([[.gc (.structNewDefault 1), .drop],
          [.const 1, .gc (.arrayNewDefault 2), .drop]] : List Program).all (fun body =>
          validationSucceeds
            (defaultInitValidationModule body storage false))) = true := by
  decide +kernel

theorem validator_accepts_defaultable_mutable_gc_defaults :
    ([[.gc (.structNewDefault 1), .drop],
      [.const 1, .gc (.arrayNewDefault 2), .drop]] : List Program).all (fun body =>
      validationSucceeds
        (defaultInitValidationModule body (.val .i32) true)) = true := by
  decide +kernel

theorem validator_accepts_empty_struct_new_default :
    validationSucceeds
      (defaultInitValidationModule [.gc (.structNewDefault 0), .drop] (.val .i32) false) = true := by
  decide +kernel

/-! ### Element types of bulk table and array instructions

`table.copy x y` needs table `y`'s element type to match table `x`'s;
`table.init`, `array.new_elem` and `array.init_elem` need the segment's element
type to match the table's or the array's; `array.fill` needs its value to match
the array's element type. Every item of an element segment must match the
segment's declared type. `array.fill` and `array.init_elem` write into the
array, so it must be mutable. -/

def invalidTableCopyElementTypeValidationModule : Module :=
  { funcs := [{ body := [.const 0, .const 1, .const 2, .tableCopy 0 1] }]
    tables := [{ min := 10 }, { min := 10, elemType := .externref }] }

/-- A table of a concrete function type copies into a `funcref` table, but not
the other way round. -/
def validTableCopyIntoSupertypeValidationModule : Module :=
  { funcs := [{ body := [.const 0, .const 1, .const 2, .tableCopy 0 1] }]
    types := [{}]
    gcTypes := [{ comp := .func {} }]
    tables := [{ min := 10 }, { min := 10, elemType := .ref true (.concrete 0) }] }

def invalidTableCopyIntoSubtypeValidationModule : Module :=
  { funcs := [{ body := [.const 0, .const 1, .const 2, .tableCopy 0 1] }]
    types := [{}]
    gcTypes := [{ comp := .func {} }]
    tables := [{ min := 10, elemType := .ref true (.concrete 0) }, { min := 10 }] }

/-- A function type declared only in `types` is still a function type: it copies
into a `funcref` table, but neither into an `externref` table nor out of a
`funcref` one. -/
def validTableCopyTypesOnlyFuncValidationModule : Module :=
  { funcs := [{ body := [.const 0, .const 1, .const 2, .tableCopy 0 1] }]
    types := [{}]
    tables := [{ min := 10 }, { min := 10, elemType := .ref true (.concrete 0) }] }

def invalidTableCopyTypesOnlyFuncToExternrefValidationModule : Module :=
  { funcs := [{ body := [.const 0, .const 1, .const 2, .tableCopy 0 1] }]
    types := [{}]
    tables :=
      [{ min := 10, elemType := .externref }, { min := 10, elemType := .ref true (.concrete 0) }] }

def invalidTableCopyFuncrefToTypesOnlyFuncValidationModule : Module :=
  { funcs := [{ body := [.const 0, .const 1, .const 2, .tableCopy 0 1] }]
    types := [{}]
    tables := [{ min := 10, elemType := .ref true (.concrete 0) }, { min := 10 }] }

def invalidTableInitFuncrefSegmentValidationModule : Module :=
  { funcs := [{ body := [.const 0, .const 0, .const 1, .tableInit 0 0] }]
    tables := [{ min := 1, elemType := .externref }]
    elements := [{ funcs := [some 0] }] }

def invalidTableInitExternrefSegmentValidationModule : Module :=
  { funcs := [{ body := [.const 0, .const 0, .const 1, .tableInit 0 0] }]
    tables := [{ min := 1 }]
    elements := [{ elemType := some .externref, funcs := [none] }] }

/-- `(elem (i32.const 0) funcref (ref.null extern))`, as the decoder keeps it. -/
def invalidNullItemTypeValidationModule : Module :=
  { funcs := []
    tables := [{ min := 1 }]
    elements :=
      [{ tableIdx := some 0, offset := some 0, offsetType := some .i32,
         elemType := some .funcref, funcs := [none],
         nullItemTypes := [.ref true .extern] }] }

/-- `ref.null nofunc` is a `funcref`. -/
def validBottomNullItemValidationModule : Module :=
  { funcs := []
    tables := [{ min := 1 }]
    elements :=
      [{ tableIdx := some 0, offset := some 0, offsetType := some .i32,
         elemType := some .funcref, funcs := [none],
         nullItemTypes := [.ref true .noFunc] }] }

def invalidRefFuncItemInExternrefSegmentValidationModule : Module :=
  { funcs := [{ body := [] }]
    elements := [{ elemType := some .externref, funcs := [some 0] }] }

def immutableI8Array : GcTypeDef := { comp := .array { storage := .packed 8 } }
def mutableI8Array : GcTypeDef :=
  { comp := .array { storage := .packed 8, isMut := true } }
def immutableFuncrefArray : GcTypeDef := { comp := .array { storage := .val .funcref } }
def mutableFuncrefArray : GcTypeDef :=
  { comp := .array { storage := .val .funcref, isMut := true } }

/-- `array.fill 0` on an array parameter, filling with parameter `1`. -/
def arrayFillModule (array : GcTypeDef) (value : ValueType) : Module :=
  { funcs :=
      [{ params := [.ref false (.concrete 0), value],
         body := [.localGet 0, .const 0, .localGet 1, .const 0, .gc (.arrayFill 0)] }]
    gcTypes := [array] }

/-- `array.init_elem 0 0` on an array parameter, from a passive segment. -/
def arrayInitElemModule (array : GcTypeDef) (elements : List ElementSegment) : Module :=
  { funcs :=
      [{ params := [.ref false (.concrete 0)],
         body := [.localGet 0, .const 0, .const 0, .const 0, .gc (.arrayInitElem 0 0)] }]
    gcTypes := [array]
    elements := elements }

/-- `array.new_elem 0 0` from a passive segment, returning the array. -/
def arrayNewElemModule (array : GcTypeDef) : Module :=
  { funcs :=
      [{ body := [.const 0, .const 0, .gc (.arrayNewElem 0 0)],
         results := [.ref false (.concrete 0)] }]
    gcTypes := [array]
    elements := [{ elemType := some .funcref }] }

theorem validator_rejects_table_copy_between_element_types :
    validationErrorIs invalidTableCopyElementTypeValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_table_copy_into_supertype :
    validationSucceeds validTableCopyIntoSupertypeValidationModule = true := by
  decide +kernel

theorem validator_rejects_table_copy_into_subtype :
    validationErrorIs invalidTableCopyIntoSubtypeValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_table_copy_of_types_only_func_table :
    validationSucceeds validTableCopyTypesOnlyFuncValidationModule = true := by
  decide +kernel

theorem validator_rejects_table_copy_across_hierarchies_with_types_only_func :
    validationErrorIs invalidTableCopyTypesOnlyFuncToExternrefValidationModule
        "type mismatch" = true ∧
      validationErrorIs invalidTableCopyFuncrefToTypesOnlyFuncValidationModule
        "type mismatch" = true := by decide +kernel

theorem validator_rejects_table_init_between_element_types :
    validationErrorIs invalidTableInitFuncrefSegmentValidationModule "type mismatch" = true ∧
      validationErrorIs invalidTableInitExternrefSegmentValidationModule
        "type mismatch" = true := by decide +kernel

theorem validator_rejects_null_item_of_other_type :
    validationErrorIs invalidNullItemTypeValidationModule "type mismatch" = true := by
  decide +kernel

theorem validator_accepts_bottom_null_item :
    validationSucceeds validBottomNullItemValidationModule = true := by decide +kernel

theorem validator_rejects_ref_func_item_in_externref_segment :
    validationErrorIs invalidRefFuncItemInExternrefSegmentValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_array_fill_of_immutable_array :
    validationErrorIs (arrayFillModule immutableI8Array .i32) "immutable array" = true := by
  decide +kernel

theorem validator_rejects_array_fill_with_mistyped_value :
    validationErrorIs (arrayFillModule mutableI8Array .funcref) "type mismatch" = true ∧
      validationErrorIs (arrayFillModule mutableFuncrefArray .i32)
        "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_array_fill :
    validationSucceeds (arrayFillModule mutableI8Array .i32) = true ∧
      validationSucceeds (arrayFillModule mutableFuncrefArray .funcref) = true := by
  decide +kernel

theorem validator_rejects_array_init_elem_of_immutable_array :
    validationErrorIs (arrayInitElemModule immutableFuncrefArray [{}])
      "immutable array" = true := by decide +kernel

theorem validator_rejects_array_init_elem_between_element_types :
    validationErrorIs (arrayInitElemModule mutableI8Array [{}]) "type mismatch" = true ∧
      validationErrorIs (arrayInitElemModule mutableFuncrefArray [{ elemType := some .externref }])
        "type mismatch" = true := by decide +kernel

theorem validator_rejects_array_init_elem_unknown_segment :
    validationErrorIs (arrayInitElemModule mutableFuncrefArray [])
      "unknown element segment" = true := by decide +kernel

theorem validator_accepts_typed_array_init_elem :
    validationSucceeds (arrayInitElemModule mutableFuncrefArray [{}]) = true := by
  decide +kernel

theorem validator_rejects_array_new_elem_of_packed_array :
    validationErrorIs (arrayNewElemModule immutableI8Array) "type mismatch" = true := by
  decide +kernel

/-- `array.new_elem` creates the array, so its type need not be mutable; the
result is a non-null reference to it. -/
theorem validator_accepts_typed_array_new_elem :
    validationSucceeds (arrayNewElemModule immutableFuncrefArray) = true := by
  decide +kernel

/-! The spec testsuite's modules, in the shape `wasm-tools print` gives them to
the decoder (names stripped, exports omitted). The decoder keeps a `ref.null`
item's heap type, which the plain item list otherwise drops, and types a `func`
index list as `(ref func)`: its items are never null. -/

theorem decoder_types_func_segments_as_non_null :
    ((decodeOrDefault "(module (func) (elem declare func 0)
        (elem declare funcref (ref.func 0)))").elements.map (·.elemType)) =
      [some (.ref false .func), some .funcref] := by cbv

/-- Bare function indices abbreviate `func x*`, both in an active segment
`(elem (i32.const 0) $f)` and in an inline table `(table funcref (elem $f))`,
so they are typed `(ref func)` too, and initialise an array of non-null
function references. -/
theorem decoder_types_bare_index_segments_as_non_null :
    ((decodeOrDefault "(module (func) (table 1 funcref) (elem (i32.const 0) 0)
        (elem (i32.const 0) funcref (ref.func 0)))").elements.map (·.elemType)) =
      [some (.ref false .func), some .funcref] ∧
    ((decodeOrDefault "(module (func) (table funcref (elem 0)))").elements.map
      (·.elemType)) = [some (.ref false .func)] ∧
    validateDecodedModule
      "(module (type $arr (array (ref func))) (func $f) (table 1 funcref)
        (elem (i32.const 0) $f)
        (func (drop (array.new_elem $arr 0 (i32.const 0) (i32.const 0)))))" = .ok () ∧
    validateDecodedModule
      "(module (type $arr (array (ref func))) (func $f) (table funcref (elem $f))
        (func (drop (array.new_elem $arr 0 (i32.const 0) (i32.const 0)))))" = .ok () := by
  cbv

/-- A `func` segment, whose type is `(ref func)`, initialises an array of
non-null function references (`elem.wast:448`-style typing). -/
theorem validator_accepts_decoded_func_segment_into_non_null_array :
    validateDecodedModule
      "(module (type (func)) (type (array (ref func))) (type (func (result (ref 1))))
        (elem func 0)
        (func (type 2) (result (ref 1)) i32.const 0 i32.const 1 array.new_elem 1 0))" =
      .ok () ∧
    validateDecodedModule
      "(module (type (func)) (type (array (mut (ref func)))) (type (func (param (ref 1))))
        (elem func 0)
        (func (type 2) (param (ref 1))
          local.get 0 i32.const 0 i32.const 0 i32.const 1 array.init_elem 1 0))" =
      .ok () := by cbv

/-- `ref.func` is never null, even for an import or a function declared without
a type index, so it fits a `(ref func)` segment. -/
theorem validator_accepts_decoded_ref_func_items_of_unknown_type :
    validateDecodedModule
      "(module (type (func)) (import \"m\" \"f\" (func (type 0)))
        (elem declare (ref func) (ref.func 0)))" = .ok () ∧
    validateDecodedModule "(module (func) (elem declare (ref func) (ref.func 0)))" =
      .ok () := by cbv

/-- A segment declared with a GC reference keyword keeps that type, so it fits
a table or array of exactly that type (`array_new_elem.wast`, `array_init_elem.wast`
and `table_init.wast` modules), and still not one of a narrower type. -/
theorem validator_checks_decoded_gc_segment_types :
    validateDecodedModule
      "(module (type (array i31ref)) (type (func (result (ref 0))))
        (elem i31ref (item i32.const 170 ref.i31))
        (func (type 1) (result (ref 0)) i32.const 0 i32.const 1 array.new_elem 0 0))" =
      .ok () ∧
    validateDecodedModule
      "(module (type (array (mut arrayref))) (type (func))
        (table 2 arrayref) (elem arrayref (item i32.const 0 array.new_default 0))
        (func (type 1) i32.const 0 i32.const 0 i32.const 1 table.init 0 0))" =
      .ok () ∧
    validateDecodedModule
      "(module (type (array i31ref)) (type (func (result (ref 0))))
        (elem eqref (item i32.const 170 ref.i31))
        (func (type 1) (result (ref 0)) i32.const 0 i32.const 1 array.new_elem 0 0))" =
      .error "type mismatch" := by cbv

/-- `nofunc` is below every function type, so a `(ref null nofunc)` table or
segment fills a table or array of a concrete function type. -/
theorem validator_accepts_decoded_nofunc_into_concrete_func_type :
    validateDecodedModule
      "(module (type $ft (func)) (table $d 1 (ref null $ft)) (table $s 1 (ref null nofunc))
        (func (table.copy $d $s (i32.const 0) (i32.const 0) (i32.const 0))))" = .ok () ∧
    validateDecodedModule
      "(module (type $ft (func)) (table 1 (ref null $ft)) (elem $e (ref null nofunc) (ref.null nofunc))
        (func (table.init 0 $e (i32.const 0) (i32.const 0) (i32.const 0))))" = .ok () ∧
    validateDecodedModule
      "(module (type $ft (func)) (type $a (array (ref null $ft)))
        (elem $e (ref null nofunc) (ref.null nofunc))
        (func (result (ref $a)) (array.new_elem $a $e (i32.const 0) (i32.const 0))))" = .ok () ∧
    validateDecodedModule
      "(module (type $ft (func)) (type $a (array (mut (ref null $ft))))
        (elem $e (ref null nofunc) (ref.null nofunc))
        (func (param (ref $a))
          (array.init_elem $a $e (local.get 0) (i32.const 0) (i32.const 0) (i32.const 0))))" =
      .ok () := by cbv

/-- A table declared with a bottom-type keyword keeps that type: it may be
copied into a table of any type in its hierarchy, and not into another. -/
theorem validator_checks_decoded_bottom_type_tables :
    validateDecodedModule
      "(module (type $ft (func)) (table $d 1 (ref null $ft)) (table $s 1 nullfuncref)
        (func (table.copy $d $s (i32.const 0) (i32.const 0) (i32.const 0))))" = .ok () ∧
    validateDecodedModule
      "(module (table $d 1 (ref null noextern)) (table $s 1 nullexternref)
        (func (table.copy $d $s (i32.const 0) (i32.const 0) (i32.const 0))))" = .ok () ∧
    validateDecodedModule
      "(module (table $d 1 exnref) (table $s 1 nullexnref)
        (func (table.copy $d $s (i32.const 0) (i32.const 0) (i32.const 0))))" = .ok () ∧
    validateDecodedModule
      "(module (table $d 1 funcref) (table $s 1 nullexnref)
        (func (table.copy $d $s (i32.const 0) (i32.const 0) (i32.const 0))))" =
      .error "type mismatch" := by cbv

/-- The bottom types are decoded alike in every position, so a `nullfuncref`
parameter fits a `nullfuncref` table; `nofunc` is below a concrete function type
on the operand stack too; and a `ref.func` of an import, whose type index is not
recorded, is left unchecked rather than typed `(ref func)`. -/
theorem validator_accepts_decoded_bottom_and_import_references :
    validateDecodedModule
      "(module (table $t 1 nullfuncref)
        (func (param nullfuncref) (table.set $t (i32.const 0) (local.get 0))))" = .ok () ∧
    validateDecodedModule
      "(module (table $t 1 nullexternref)
        (func (param nullexternref) (table.set $t (i32.const 0) (local.get 0))))" = .ok () ∧
    validateDecodedModule
      "(module (type $ft (func)) (type $a (array (mut (ref null $ft))))
        (func (param (ref $a))
          (array.fill $a (local.get 0) (i32.const 0) (ref.null nofunc) (i32.const 1))))" =
      .ok () ∧
    validateDecodedModule
      "(module (type $ft (func)) (table $t 1 (ref null $ft))
        (func (table.set $t (i32.const 0) (ref.null nofunc))))" = .ok () ∧
    validateDecodedModule
      "(module (type $ft (func)) (type $a (array (mut (ref null $ft))))
        (import \"m\" \"f\" (func $f (type $ft))) (elem declare func $f)
        (func (param (ref $a))
          (array.fill $a (local.get 0) (i32.const 0) (ref.func $f) (i32.const 1))))" =
      .ok () ∧
    validateDecodedModule
      "(module (type $ft (func)) (import \"m\" \"f\" (func $f (type $ft)))
        (elem declare (ref null $ft) (ref.func $f)))" = .ok () ∧
    validateDecodedModule
      "(module (type $ft (func)) (import \"m\" \"f\" (func $f (type $ft)))
        (elem declare externref (ref.func $f)))" = .error "type mismatch" := by cbv

theorem decoder_keeps_null_item_types :
    ((decodeOrDefault "(module (table 2 funcref)
        (elem (i32.const 0) funcref (ref.null extern) (item ref.null nofunc)))").elements.map
      (·.nullItemTypes)) = [[.ref true .extern, .ref true .noFunc]] := by cbv

-- `elem.wast:854`
theorem validator_rejects_decoded_null_item_of_other_type :
    validateDecodedModule
      "(module (table 1 funcref) (elem (i32.const 0) funcref (ref.null extern)))" =
      .error "type mismatch" := by cbv

-- `elem.wast:989` and `elem.wast:998`
theorem validator_rejects_decoded_table_init_between_element_types :
    validateDecodedModule
      "(module (type (func)) (table 1 externref) (elem funcref (ref.func 0))
        (func (type 0)) (func (type 0) i32.const 0 i32.const 0 i32.const 1 table.init 0))" =
      .error "type mismatch" ∧
    validateDecodedModule
      "(module (type (func)) (table 1 funcref) (elem externref (ref.null extern))
        (func (type 0) i32.const 0 i32.const 0 i32.const 1 table.init 0))" =
      .error "type mismatch" := by cbv

-- `table-sub.wast:1`, `:13` and `:24`
theorem validator_checks_decoded_table_subtyping :
    validateDecodedModule
      "(module (type (func)) (table 10 funcref) (table 10 (ref null 0)) (elem funcref)
        (func (type 0) i32.const 0 i32.const 1 i32.const 2 table.init 0
          i32.const 0 i32.const 1 i32.const 2 table.copy 0 1))" = .ok () ∧
    validateDecodedModule
      "(module (type (func)) (table 10 funcref) (table 10 externref)
        (func (type 0) i32.const 0 i32.const 1 i32.const 2 table.copy 0 1))" =
      .error "type mismatch" ∧
    validateDecodedModule
      "(module (type (func)) (table 10 funcref) (elem externref)
        (func (type 0) i32.const 0 i32.const 1 i32.const 2 table.init 0))" =
      .error "type mismatch" := by cbv

-- `array_fill.wast:6`, `:17` and `:28`
theorem validator_rejects_decoded_invalid_array_fills :
    validateDecodedModule
      "(module (type (array i8)) (type (func (param (ref 0) i32)))
        (func (type 1) (param (ref 0) i32)
          local.get 0 i32.const 0 local.get 1 i32.const 0 array.fill 0))" =
      .error "immutable array" ∧
    validateDecodedModule
      "(module (type (array (mut i8))) (type (func (param (ref 0) funcref)))
        (func (type 1) (param (ref 0) funcref)
          local.get 0 i32.const 0 local.get 1 i32.const 0 array.fill 0))" =
      .error "type mismatch" ∧
    validateDecodedModule
      "(module (type (array (mut funcref))) (type (func (param (ref 0) i32)))
        (func (type 1) (param (ref 0) i32)
          local.get 0 i32.const 0 local.get 1 i32.const 0 array.fill 0))" =
      .error "type mismatch" := by cbv

-- `array_init_elem.wast:6`, `:19` and `:32`
theorem validator_rejects_decoded_invalid_array_init_elems :
    validateDecodedModule
      "(module (type (array funcref)) (type (func (param (ref 0)))) (elem funcref)
        (func (type 1) (param (ref 0))
          local.get 0 i32.const 0 i32.const 0 i32.const 0 array.init_elem 0 0))" =
      .error "immutable array" ∧
    validateDecodedModule
      "(module (type (array (mut i8))) (type (func (param (ref 0)))) (elem funcref)
        (func (type 1) (param (ref 0))
          local.get 0 i32.const 0 i32.const 0 i32.const 0 array.init_elem 0 0))" =
      .error "type mismatch" ∧
    validateDecodedModule
      "(module (type (array (mut funcref))) (type (func (param (ref 0)))) (elem externref)
        (func (type 1) (param (ref 0))
          local.get 0 i32.const 0 i32.const 0 i32.const 0 array.init_elem 0 0))" =
      .error "type mismatch" := by cbv

end Wasm.Examples.SmallStep
