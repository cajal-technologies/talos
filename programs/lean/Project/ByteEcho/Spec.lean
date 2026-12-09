import Project.ByteEcho.Program
import Interpreter.Wasm.Host.Universal

/-!
# Specification for `byte_echo`

The public contract supplies an arbitrary input stream through `stdio.read`
and requires the export to write its first byte, if any, through
`stdio.write`.
-/

namespace Project.ByteEcho.Spec

open Wasm

/-- The generated module imports standard I/O plus the allocator's terminal
OOM notification. -/
theorem module_imports : «module».imports = StdIO.imports ++ OOM.imports := by decide +kernel

/-- The bytes available on standard input. -/
abbrev Input := List UInt8

/-- The bytes `byte_echo` writes to standard output. -/
abbrev Output := List UInt8

/-- Encode one semantic input as the export's initial host state. -/
def args (input : Input) : ExportCall Universal.State :=
  ExportCall.ofHost «module» (Universal.State.ofInput input)

/-- Recognize the semantic output in the export's normal terminal state. -/
def result (output : Output) : ExportReturn Universal.State → Prop :=
  fun returned =>
    returned.values = [] ∧ returned.final.host.stdio.output = output

/-- Fuel-free execution of a named export in this compiled module. -/
abbrev Runs := Universal.RunsExport «module»

/-- For every input stream the compiled `byte_echo` export terminates normally,
and its output is the first input byte, or nothing when the input is empty. -/
@[spec_of "rust-exported" "byte_echo::byte_echo"]
def ByteEchoSpec : Prop :=
  ∀ input : Input,
    ∃ output : Output,
      Runs "byte_echo" (args input) (result output) ∧
      output = input.take 1

end Project.ByteEcho.Spec
