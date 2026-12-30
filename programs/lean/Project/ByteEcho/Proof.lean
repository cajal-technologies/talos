import Project.ByteEcho.Adequacy

/-!
# Correctness of the compiled byte echo

The public theorem is the total adequacy result: for every input stream the
export reads at most one byte into a freshly allocated buffer and writes back
exactly the bytes it read, so its output is `input.take 1`.
-/

namespace Project.ByteEcho.Proof

open Wasm

@[proves Project.ByteEcho.Spec.ByteEchoSpec]
theorem byte_echo_correct : Project.ByteEcho.Spec.ByteEchoSpec :=
  Project.ByteEcho.Adequacy.entry_adequacy

end Project.ByteEcho.Proof
