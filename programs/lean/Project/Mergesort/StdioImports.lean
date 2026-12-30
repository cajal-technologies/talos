import Project.Mergesort.Contracts
import Project.Mergesort.WrapperProof

/-!
# Shared `stdio.read` / `stdio.write` import contracts

Generated stdio programs import `stdio.read` at index 0 and `stdio.write` at
index 1, and the universal host resolves both to the same host functions.  The
import contracts and their proofs therefore depend on the module only through
the runtime-ownership resource and those resolution facts.  This file states
them once, over an arbitrary module `m`, with the resolution facts as
hypotheses.  A program instantiates `import0_correct` / `import1_correct` at its
own module and discharges the hypotheses by `decide` and `rfl`.
-/

namespace Project.Mergesort.StdioImports

open Wasm
open Iris Iris.ProgramLogic Language.Notation Std
open Wasm.SepLogic Wasm.SmallStep
open Project.Mergesort.Contracts (CallContract ResumeWP callExpr resumeExpr)
open Project.Mergesort.Representations (ByteSlice Streams)
open scoped Wasm.SmallStep.Outcome

-- Unfold the definitionally equal generic/outcome Iris instances when matching WPs.
set_option backward.isDefEq.respectTransparency false

abbrev HeapIProp := IProp (WasmHeapGF Universal.State)

abbrev readImport : ImportDecl :=
  { module := "stdio", name := "read", params := [.i32, .i32], results := [.i32] }
abbrev writeImport : ImportDecl :=
  { module := "stdio", name := "write", params := [.i32, .i32], results := [] }

/-- Ownership of module `m` as the running instance `0`, with its universal
host environment. -/
def RuntimeContext [WasmSmallStepGS hlc Universal.State] (m : Module) :
    HeapIProp := iprop(
  runtimeModuleOwn ⟨0⟩ m ∗
  hostEnvOwn 0 (Universal.envFor m))

/-- The read contract at call index `absoluteIndex` of module `m`. -/
def readContractAt [WasmSmallStepGS hlc Universal.State] (m : Module)
    (absoluteIndex : Nat)
    (operands : UInt32 → UInt32 → List Value) : Prop :=
  ∀ (ptr requested : UInt32) (buffer input output : List UInt8)
    (raised : Bool)
    {callerLocals : Locals} {stack : List Value}
    {code : Program} {arity : Nat} {remainder : List Value}
    {controls : List ControlFrame} {calls : List CallFrame}
    {s : Stuckness} {E : CoPset}
    {Phi : ObservableOutcome → HeapIProp},
    let count := min requested.toNat input.length
    CallContract absoluteIndex (operands ptr requested)
      callerLocals stack code arity remainder controls calls s E Phi iprop(
        RuntimeContext m ∗ Streams input output raised ∗ ByteSlice ptr buffer ∗
        ⌜requested.toNat = buffer.length ∧ 0 < requested.toNat⌝ ∗
        (RuntimeContext m -∗ Streams (input.drop count) output raised -∗
          ByteSlice ptr (input.take count ++ buffer.drop count) -∗
          ⌜count ≤ requested.toNat⌝ -∗
          ResumeWP [.i32 (UInt32.ofNat count)] callerLocals stack code arity
            remainder controls calls s E Phi))

/-- The write contract at call index `absoluteIndex` of module `m`. -/
def writeContractAt [WasmSmallStepGS hlc Universal.State] (m : Module)
    (absoluteIndex : Nat)
    (operands : UInt32 → UInt32 → List Value) : Prop :=
  ∀ (ptr requested : UInt32) (bytes input output : List UInt8)
    (raised : Bool)
    {callerLocals : Locals} {stack : List Value}
    {code : Program} {arity : Nat} {remainder : List Value}
    {controls : List ControlFrame} {calls : List CallFrame}
    {s : Stuckness} {E : CoPset}
    {Phi : ObservableOutcome → HeapIProp},
    CallContract absoluteIndex (operands ptr requested)
      callerLocals stack code arity remainder controls calls s E Phi iprop(
        RuntimeContext m ∗ Streams input output raised ∗ ByteSlice ptr bytes ∗
        ⌜requested.toNat = bytes.length ∧ 0 < requested.toNat⌝ ∗
        (RuntimeContext m -∗ Streams input (output ++ bytes) raised -∗
          ByteSlice ptr bytes -∗
          ResumeWP [] callerLocals stack code arity remainder controls calls
            s E Phi))

/-- `stdio.read` (import 0) meets its contract in any module that imports it
at index 0 and resolves it to the universal read host. -/
theorem import0_correct [WasmSmallStepGS hlc Universal.State] (m : Module)
    (himports : 0 < m.imports.length) (himp : m.imports[0] = readImport)
    (hfuncs : (Universal.envFor m).funcs[0]? =
      some Project.Mergesort.WrapperProof.readHost) :
    readContractAt (hlc := hlc) m 0
      (fun ptr requested => [.i32 ptr, .i32 requested]) := by
  unfold readContractAt CallContract
    callExpr
  intro ptr requested buffer input output raised callerLocals stack code arity
    remainder controls calls s E Φ
  dsimp only
  let count := min requested.toNat input.length
  let Cont : HeapIProp := iprop(
    RuntimeContext m -∗
    Streams (input.drop count) output raised -∗
    ByteSlice ptr (input.take count ++ buffer.drop count) -∗
    ⌜count ≤ requested.toNat⌝ -∗
    ResumeWP [.i32 (UInt32.ofNat count)] callerLocals stack code arity
      remainder controls calls s E Φ)
  iintro ⟨Hruntime, ⟨Hstreams, ⟨Hslice, ⟨%hfacts, Hcont⟩⟩⟩⟩
  isimp only [RuntimeContext] at Hruntime
  icases Hruntime with ⟨Hmodule, Henv⟩
  iintuitionistic Henv
  isimp only [Streams] at Hstreams
  icases Hstreams with ⟨%random, Hhost⟩
  isimp only [Project.Mergesort.Representations.ByteSlice] at Hslice
  icases Hslice with ⟨%hnowrap, Hbytes⟩
  let host : Universal.State :=
    { stdio := { input := input, output := output }
      random := random
      oom := { raised := raised } }
  simp only [List.cons_append, List.nil_append]
  iapply twp_callHost m 0 readImport
      Project.Mergesort.WrapperProof.readHost himports himp
      (Universal.envFor m) hfuncs
      (iprop(hostStateOwn host ∗ pointsToBytes 0 ptr buffer ∗ Cont))
      (fun results => iprop(
        ⌜results = [.i32 (UInt32.ofNat
          (host.stdio.input.take requested.toNat).length)]⌝ ∗
        hostStateOwn (Project.Mergesort.WrapperProof.afterRead host
          (host.stdio.input.take requested.toNat).length) ∗
        pointsToBytes 0 ptr
          (host.stdio.input.take requested.toNat ++
            buffer.drop (host.stdio.input.take requested.toNat).length) ∗
        Cont))
      iprop(False) iprop(False) ⟨0⟩
      (fun store ns obs nt hmodule results postWasm hinvoke => by
        have hinvoke' : Project.Mergesort.WrapperProof.readHost.invoke
            store.wasm [.i32 requested, .i32 ptr] =
              .Return results postWasm := by
          simpa only [List.length_cons, List.length_nil, Nat.reduceAdd,
            List.take_succ_cons, List.take_zero, List.reverse_cons,
            List.reverse_nil, List.cons_append, List.nil_append] using hinvoke
        iintro ⟨⟨Hhost, ⟨Hbytes, Hcont⟩⟩, Hstate⟩
        imod Project.Mergesort.WrapperProof.readTransfer host ptr requested
            buffer hfacts.1.symm (by omega) hnowrap store ns obs nt
            results postWasm hinvoke' $$ [Hhost Hbytes Hstate] with
            ⟨Hresult, Hstate⟩
        · iframe
        icases Hresult with ⟨Hpure, Hhost, Hbytes⟩
        imodintro
        isplitl [Hpure Hhost Hbytes Hcont]
        · iframe
        · iexact Hstate)
      (fun store ns obs nt _hmodule postWasm msg hinvoke => by
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          List.take_succ_cons, List.take_zero, List.reverse_cons,
          List.reverse_nil, List.cons_append, List.nil_append] at hinvoke
        iintro ⟨⟨Hhost, ⟨Hbytes, _Hcont⟩⟩, Hstate⟩
        ihave %hhostEq : ⌜store.wasm.host = host⌝ $$ [Hstate Hhost]
        · iapply stateInterp_host_agree store ns obs nt host
          iframe Hstate Hhost
        ihave %hmem :
            ⌜∀ i b, buffer[i]? = some b →
              store.wasm.mem.read8 (ptr + UInt32.ofNat i) = b ∧
              (ptr + UInt32.ofNat i).toNat <
                store.wasm.mem.pages * 65536⌝ $$ [Hstate Hbytes]
        · imod stateInterp_pointsToBytes_agree store ns obs nt ptr buffer
              $$ [$Hstate $Hbytes] with %hmem
          ipureintro
          exact hmem
        have hbufferBound : ptr.toNat + buffer.length ≤
            store.wasm.mem.pages * 65536 :=
          pointsToBytes_facts_bound hmem (by omega) hnowrap
        have hincomingBound : ptr.toNat +
            (store.wasm.host.stdio.input.take requested.toNat).length ≤
              store.wasm.mem.pages * 65536 := by
          rw [hhostEq]
          change ptr.toNat + (input.take requested.toNat).length ≤ _
          have := List.length_take_le requested.toNat input
          omega
        have hreturn :=
          Project.Mergesort.WrapperProof.readHost_invoke_of_bound
            store.wasm requested ptr hincomingBound
        rw [hreturn] at hinvoke
        contradiction)
      (fun store ns obs nt _hmodule postWasm tag xs hinvoke => by
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          List.take_succ_cons, List.take_zero, List.reverse_cons,
          List.reverse_nil, List.cons_append, List.nil_append] at hinvoke
        iintro ⟨⟨Hhost, ⟨Hbytes, _Hcont⟩⟩, Hstate⟩
        ihave %hhostEq : ⌜store.wasm.host = host⌝ $$ [Hstate Hhost]
        · iapply stateInterp_host_agree store ns obs nt host
          iframe Hstate Hhost
        ihave %hmem :
            ⌜∀ i b, buffer[i]? = some b →
              store.wasm.mem.read8 (ptr + UInt32.ofNat i) = b ∧
              (ptr + UInt32.ofNat i).toNat <
                store.wasm.mem.pages * 65536⌝ $$ [Hstate Hbytes]
        · imod stateInterp_pointsToBytes_agree store ns obs nt ptr buffer
              $$ [$Hstate $Hbytes] with %hmem
          ipureintro
          exact hmem
        have hbufferBound : ptr.toNat + buffer.length ≤
            store.wasm.mem.pages * 65536 :=
          pointsToBytes_facts_bound hmem (by omega) hnowrap
        have hincomingBound : ptr.toNat +
            (store.wasm.host.stdio.input.take requested.toNat).length ≤
              store.wasm.mem.pages * 65536 := by
          rw [hhostEq]
          change ptr.toNat + (input.take requested.toNat).length ≤ _
          have := List.length_take_le requested.toNat input
          omega
        have hreturn :=
          Project.Mergesort.WrapperProof.readHost_invoke_of_bound
            store.wasm requested ptr hincomingBound
        rw [hreturn] at hinvoke
        contradiction)
      (params := callerLocals.params) (localValues := callerLocals.locals)
      (values := .i32 ptr :: .i32 requested :: stack)
      (code := code) (arity := arity) (remainder := remainder)
      (controls := controls) (calls := calls)
      $$ [$Hhost $Hbytes $Hcont] Hmodule Henv
  · iintro %preWasm %results %postWasm %hinvoke Hresult
    icases Hresult with ⟨⟨%hresults, Hhost, Hbytes, Hcont⟩, Hmodule⟩
    have hcount :
        (host.stdio.input.take requested.toNat).length = count := by
      simp [host, count]
    subst results
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero]
    rw [hcount]
    have htake : input.take requested.toNat = input.take count := by
      simp [count]
    have hnewLength :
        (input.take count ++ buffer.drop count).length = buffer.length := by
      simp [count, hfacts.1]
    ihave Hstreams : Streams (input.drop count) output raised $$ [Hhost]
    · unfold Streams
      iexists random
      isimp only [Project.Mergesort.WrapperProof.afterRead, host, hcount]
        at Hhost
      iexact Hhost
    ihave Hslice : ByteSlice ptr
        (input.take count ++ buffer.drop count) $$ [Hbytes]
    · unfold Project.Mergesort.Representations.ByteSlice
      isplitl []
      · ipureintro
        rw [hnewLength]
        exact hnowrap
      · rw [← htake, ← hcount]
        isimp only [host] at Hbytes
        iexact Hbytes
    isimp only [Cont, RuntimeContext, ResumeWP,
      resumeExpr, List.nil_append]
      at Hcont
    iapply Hcont $$ [Hmodule Henv] Hstreams Hslice
    · isplitl [Hmodule]
      · iexact Hmodule
      · iexact Henv
    · ipureintro
      exact Nat.min_le_left _ _
  · iintro %preWasm %postWasm %msg %hinvoke Hfalse
    iexfalso
    iexact Hfalse
  · iintro %preWasm %postWasm %tag %xs %hinvoke Hfalse
    iexfalso
    iexact Hfalse

/-- `stdio.write` (import 1) meets its contract in any module that imports it
at index 1 and resolves it to the universal write host. -/
theorem import1_correct [WasmSmallStepGS hlc Universal.State] (m : Module)
    (himports : 1 < m.imports.length) (himp : m.imports[1] = writeImport)
    (hfuncs : (Universal.envFor m).funcs[1]? =
      some Project.Mergesort.WrapperProof.writeHost) :
    writeContractAt (hlc := hlc) m 1
      (fun ptr requested => [.i32 ptr, .i32 requested]) := by
  unfold writeContractAt CallContract
    callExpr
  intro ptr requested bytes input output raised callerLocals stack code arity
    remainder controls calls s E Φ
  let Cont : HeapIProp := iprop(
    RuntimeContext m -∗
    Streams input (output ++ bytes) raised -∗
    ByteSlice ptr bytes -∗
    ResumeWP [] callerLocals stack code arity remainder controls calls s E Φ)
  iintro ⟨Hruntime, ⟨Hstreams, ⟨Hslice, ⟨%hfacts, Hcont⟩⟩⟩⟩
  isimp only [RuntimeContext] at Hruntime
  icases Hruntime with ⟨Hmodule, Henv⟩
  iintuitionistic Henv
  isimp only [Streams] at Hstreams
  icases Hstreams with ⟨%random, Hhost⟩
  isimp only [Project.Mergesort.Representations.ByteSlice] at Hslice
  icases Hslice with ⟨%hnowrap, Hbytes⟩
  let host : Universal.State :=
    { stdio := { input := input, output := output }
      random := random
      oom := { raised := raised } }
  simp only [List.cons_append, List.nil_append]
  iapply twp_callHost m 1 writeImport
      Project.Mergesort.WrapperProof.writeHost himports himp
      (Universal.envFor m) hfuncs
      (iprop(hostStateOwn host ∗ pointsToBytes 0 ptr bytes ∗ Cont))
      (fun results => iprop(
        ⌜results = []⌝ ∗
        hostStateOwn (Project.Mergesort.WrapperProof.afterWrite host bytes) ∗
        pointsToBytes 0 ptr bytes ∗ Cont))
      iprop(False) iprop(False) ⟨0⟩
      (fun store ns obs nt hmodule results postWasm hinvoke => by
        have hinvoke' : Project.Mergesort.WrapperProof.writeHost.invoke
            store.wasm [.i32 requested, .i32 ptr] =
              .Return results postWasm := by
          simpa only [List.length_cons, List.length_nil, Nat.reduceAdd,
            List.take_succ_cons, List.take_zero, List.reverse_cons,
            List.reverse_nil, List.cons_append, List.nil_append] using hinvoke
        iintro ⟨⟨Hhost, ⟨Hbytes, Hcont⟩⟩, Hstate⟩
        imod Project.Mergesort.WrapperProof.writeTransfer host ptr requested
            bytes hfacts.1 (by omega) hnowrap store ns obs nt results
            postWasm hinvoke' $$ [Hhost Hbytes Hstate] with
            ⟨Hresult, Hstate⟩
        · iframe
        icases Hresult with ⟨Hpure, Hhost, Hbytes⟩
        imodintro
        isplitl [Hpure Hhost Hbytes Hcont]
        · iframe
        · iexact Hstate)
      (fun store ns obs nt _hmodule postWasm msg hinvoke => by
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          List.take_succ_cons, List.take_zero, List.reverse_cons,
          List.reverse_nil, List.cons_append, List.nil_append] at hinvoke
        iintro ⟨⟨_Hhost, ⟨Hbytes, _Hcont⟩⟩, Hstate⟩
        ihave %hmem :
            ⌜∀ i b, bytes[i]? = some b →
              store.wasm.mem.read8 (ptr + UInt32.ofNat i) = b ∧
              (ptr + UInt32.ofNat i).toNat <
                store.wasm.mem.pages * 65536⌝ $$ [Hstate Hbytes]
        · imod stateInterp_pointsToBytes_agree store ns obs nt ptr bytes
              $$ [$Hstate $Hbytes] with %hmem
          ipureintro
          exact hmem
        have hbound : ptr.toNat + requested.toNat ≤
            store.wasm.mem.pages * 65536 := by
          rw [hfacts.1]
          exact pointsToBytes_facts_bound hmem (by omega) hnowrap
        have hreturn :=
          Project.Mergesort.WrapperProof.writeHost_invoke_of_bound
            store.wasm requested ptr hbound
        rw [hreturn] at hinvoke
        contradiction)
      (fun store ns obs nt _hmodule postWasm tag xs hinvoke => by
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          List.take_succ_cons, List.take_zero, List.reverse_cons,
          List.reverse_nil, List.cons_append, List.nil_append] at hinvoke
        iintro ⟨⟨_Hhost, ⟨Hbytes, _Hcont⟩⟩, Hstate⟩
        ihave %hmem :
            ⌜∀ i b, bytes[i]? = some b →
              store.wasm.mem.read8 (ptr + UInt32.ofNat i) = b ∧
              (ptr + UInt32.ofNat i).toNat <
                store.wasm.mem.pages * 65536⌝ $$ [Hstate Hbytes]
        · imod stateInterp_pointsToBytes_agree store ns obs nt ptr bytes
              $$ [$Hstate $Hbytes] with %hmem
          ipureintro
          exact hmem
        have hbound : ptr.toNat + requested.toNat ≤
            store.wasm.mem.pages * 65536 := by
          rw [hfacts.1]
          exact pointsToBytes_facts_bound hmem (by omega) hnowrap
        have hreturn :=
          Project.Mergesort.WrapperProof.writeHost_invoke_of_bound
            store.wasm requested ptr hbound
        rw [hreturn] at hinvoke
        contradiction)
      (params := callerLocals.params) (localValues := callerLocals.locals)
      (values := .i32 ptr :: .i32 requested :: stack)
      (code := code) (arity := arity) (remainder := remainder)
      (controls := controls) (calls := calls)
      $$ [$Hhost $Hbytes $Hcont] Hmodule Henv
  · iintro %preWasm %results %postWasm %hinvoke Hresult
    icases Hresult with ⟨⟨%hresults, Hhost, Hbytes, Hcont⟩, Hmodule⟩
    subst results
    simp only [List.length_nil, List.take_zero, List.length_cons,
      Nat.reduceAdd, List.drop_succ_cons, List.drop_zero,
      List.nil_append]
    ihave Hstreams : Streams input (output ++ bytes) raised $$ [Hhost]
    · unfold Streams
      iexists random
      isimp only [Project.Mergesort.WrapperProof.afterWrite, host] at Hhost
      iexact Hhost
    ihave Hslice : ByteSlice ptr bytes $$ [Hbytes]
    · unfold Project.Mergesort.Representations.ByteSlice
      isplitl []
      · ipureintro
        exact hnowrap
      · iexact Hbytes
    isimp only [Cont, RuntimeContext, ResumeWP,
      resumeExpr, List.nil_append]
      at Hcont
    iapply Hcont $$ [Hmodule Henv] Hstreams Hslice
    · isplitl [Hmodule]
      · iexact Hmodule
      · iexact Henv
  · iintro %preWasm %postWasm %msg %hinvoke Hfalse
    iexfalso
    iexact Hfalse
  · iintro %preWasm %postWasm %tag %xs %hinvoke Hfalse
    iexfalso
    iexact Hfalse


end Project.Mergesort.StdioImports
