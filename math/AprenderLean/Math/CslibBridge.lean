import Cslib.Computability.Automata.DA.Basic
import Cslib.Foundations.Semantics.FLTS.Basic

/-!
# AprenderLean.Math.CslibBridge

Selective imports from `leanprover/cslib` (NEVER umbrella `import Cslib`)
providing deterministic automata (`Cslib.Automata.DA`) and finite labeled
transition systems (`Cslib.FLTS`) for verifying training loops, inference
session state machines, and streaming decoders.
-/

namespace AprenderLean.Math.CslibBridge

/-- A deterministic state transition step in a training or inference loop,
backed by `Cslib.Automata.DA`. -/
abbrev DeterministicLoop (State Symbol : Type*) := Cslib.Automata.DA State Symbol

/-- Running an empty input sequence leaves any deterministic loop in its start state. -/
theorem run_nil {State Symbol : Type*} (M : DeterministicLoop State Symbol) :
    M.run [] = M.start := rfl

end AprenderLean.Math.CslibBridge
