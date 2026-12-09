import Project.ByteEcho.Contracts
import Project.Mergesort.StdioImports

namespace Project.ByteEcho.HostProof

open Wasm
open Iris Iris.ProgramLogic Language.Notation Std
open Wasm.SepLogic Wasm.SmallStep
open Project.ByteEcho.Contracts
open scoped Wasm.SmallStep.Outcome

-- Unfold the definitionally equal generic/outcome Iris instances when matching WPs.
set_option backward.isDefEq.respectTransparency false

private theorem func5_index : Project.ByteEcho.module.funcs[5]? = some Project.ByteEcho.func5Def := by rfl
private theorem func6_index : Project.ByteEcho.module.funcs[6]? = some Project.ByteEcho.func6Def := by rfl

/-- The authoritative `stdio.read` import contract, from the shared proof. -/
theorem import0_correct [WasmSmallStepGS hlc Universal.State] :
    Import0Spec (hlc := hlc) :=
  Project.Mergesort.StdioImports.import0_correct Project.ByteEcho.module
    (by decide) (by rfl) (by rfl)

/-- The authoritative `stdio.write` import contract, from the shared proof. -/
theorem import1_correct [WasmSmallStepGS hlc Universal.State] :
    Import1Spec (hlc := hlc) :=
  Project.Mergesort.StdioImports.import1_correct Project.ByteEcho.module
    (by decide) (by rfl) (by rfl)

/-- The generated read shim (local `func5`) delegates to the authoritative
import-0 contract. -/
theorem func5_correct [WasmSmallStepGS hlc Universal.State] :
    Func5Spec (hlc := hlc) := by
  unfold Func5Spec readContractAt CallContract
    callExpr
  intro ptr requested buffer input output raised callerLocals stack code arity
    remainder controls calls s E Φ
  dsimp only
  iintro ⟨Hruntime, ⟨Hstreams, ⟨Hslice, ⟨%hfacts, Hcont⟩⟩⟩⟩
  isimp only [RuntimeContext] at Hruntime
  icases Hruntime with ⟨Hmodule, Henv⟩
  iintuitionistic Henv
  simp only [Project.Mergesort.Contracts.callExpr]
  iapply Wasm.SmallStep.twp_call Project.ByteEcho.module 8
      Project.ByteEcho.func5Def (by decide)
      func5_index $$ Hmodule
  iintro Hmodule
  simp [Project.ByteEcho.func5Def, Project.ByteEcho.func5,
    Function.toLocals, Function.numParams]
  iapply twp_localGet rfl
  iapply twp_localGet rfl
  let shimLocals : Locals := ⟨[.i32 ptr, .i32 requested], [], []⟩
  let callerFrame : CallFrame :=
    { locals := { callerLocals with values := stack }
      continuation := code
      resultArity := arity
      callerRemainder := remainder
      control := controls
      returningInstance := ⟨0⟩ }
  have Hread := import0_correct (hlc := hlc)
      (ptr := ptr) (requested := requested) (buffer := buffer)
      (input := input) (output := output) (raised := raised)
      (callerLocals := shimLocals) (stack := []) (code := [])
      (arity := 1) (remainder := []) (controls := [])
      (calls := callerFrame :: calls) (s := s) (E := E) (Phi := Φ)
  unfold Import0Spec CallContract callExpr Project.Mergesort.Contracts.callExpr at Hread
  simp only [List.cons_append, List.nil_append] at Hread
  iapply Hread
  isplitl [Hmodule]
  · unfold RuntimeContext
    isplitl [Hmodule]
    · iexact Hmodule
    · iexact Henv
  isplitl [Hstreams]
  · iexact Hstreams
  isplitl [Hslice]
  · iexact Hslice
  isplitl []
  · ipureintro
    exact hfacts
  iintro Hruntime Hstreams Hslice %hcount
  isimp only [RuntimeContext] at Hruntime
  icases Hruntime with ⟨Hmodule, HenvInner⟩
  unfold ResumeWP resumeExpr Project.Mergesort.Contracts.resumeExpr
  iapply Wasm.SmallStep.twp_returnFromCallFallthrough $$ Hmodule
  iintro Hmodule
  simp only [List.append_nil, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append]
  isimp only [RuntimeContext, ResumeWP, resumeExpr,
    Project.Mergesort.Contracts.resumeExpr, List.nil_append] at Hcont
  iapply Hcont $$ [Hmodule HenvInner] Hstreams Hslice
  · iframe
  · itrivial

/-- The generated write shim changes only the machine-stack operand order and
delegates to the authoritative import-1 contract. -/
theorem func6_correct [WasmSmallStepGS hlc Universal.State] :
    Func6Spec (hlc := hlc) := by
  unfold Func6Spec writeContractAt CallContract
    callExpr
  intro ptr requested bytes input output raised callerLocals stack code arity
    remainder controls calls s E Φ
  iintro ⟨Hruntime, ⟨Hstreams, ⟨Hslice, ⟨%hfacts, Hcont⟩⟩⟩⟩
  isimp only [RuntimeContext] at Hruntime
  icases Hruntime with ⟨Hmodule, Henv⟩
  iintuitionistic Henv
  simp only [Project.Mergesort.Contracts.callExpr]
  iapply Wasm.SmallStep.twp_call Project.ByteEcho.module 9
      Project.ByteEcho.func6Def (by decide)
      func6_index $$ Hmodule
  iintro Hmodule
  simp [Project.ByteEcho.func6Def, Project.ByteEcho.func6,
    Function.toLocals, Function.numParams]
  iapply twp_localGet rfl
  iapply twp_localGet rfl
  let shimLocals : Locals := ⟨[.i32 ptr, .i32 requested], [], []⟩
  let callerFrame : CallFrame :=
    { locals := { callerLocals with values := stack }
      continuation := code
      resultArity := arity
      callerRemainder := remainder
      control := controls
      returningInstance := ⟨0⟩ }
  have Hwrite := import1_correct (hlc := hlc)
      (ptr := ptr) (requested := requested) (bytes := bytes)
      (input := input) (output := output) (raised := raised)
      (callerLocals := shimLocals) (stack := []) (code := [])
      (arity := 0) (remainder := []) (controls := [])
      (calls := callerFrame :: calls) (s := s) (E := E) (Phi := Φ)
  unfold Import1Spec CallContract callExpr Project.Mergesort.Contracts.callExpr at Hwrite
  simp only [List.cons_append, List.nil_append] at Hwrite
  iapply Hwrite
  isplitl [Hmodule]
  · unfold RuntimeContext
    isplitl [Hmodule]
    · iexact Hmodule
    · iexact Henv
  isplitl [Hstreams]
  · iexact Hstreams
  isplitl [Hslice]
  · iexact Hslice
  isplitl []
  · ipureintro
    exact hfacts
  iintro Hruntime Hstreams Hslice
  isimp only [RuntimeContext] at Hruntime
  icases Hruntime with ⟨Hmodule, HenvInner⟩
  unfold ResumeWP resumeExpr Project.Mergesort.Contracts.resumeExpr
  iapply Wasm.SmallStep.twp_returnFromCallFallthrough $$ Hmodule
  iintro Hmodule
  simp only [List.take_zero, List.nil_append]
  isimp only [RuntimeContext, ResumeWP, resumeExpr,
    Project.Mergesort.Contracts.resumeExpr, List.nil_append] at Hcont
  iapply Hcont $$ [Hmodule HenvInner] Hstreams Hslice
  · iframe

end Project.ByteEcho.HostProof
