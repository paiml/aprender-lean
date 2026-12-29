/-!
# AprenderLean.Core.AprCode.PV002

PV-CODE-002: Prompt-consumption conservation and model-hash pinning contract for
`apr code`. Verifies that any silent prompt byte drop fails with
`errInputNotConsumed`, and that an `ok` verdict guarantees exact byte
conservation, prompt hash presence, and pinned model identity.
Zero external dependencies (pure Lean 4).
-/

namespace AprenderLean.Core.AprCode.PV002

/-- Accounting receipt recorded for a single agent turn. -/
structure TurnReceipt where
  inputBytesSent : Nat
  inputBytesConsumed : Nat
  promptHashPresent : Bool
  expectedModelHash : Nat
  actualModelHash : Nat
  deriving DecidableEq, Repr

/-- Validation verdict for a turn accounting receipt. -/
inductive TurnVerdict where
  | ok
  | errInputNotConsumed
  | errMissingPromptHash
  | errModelRerouteDetected
  deriving DecidableEq, Repr

/-- Validate byte conservation, prompt hash presence, and model-hash pinning. -/
def validateTurnReceipt (r : TurnReceipt) : TurnVerdict :=
  if r.inputBytesConsumed ≠ r.inputBytesSent then
    TurnVerdict.errInputNotConsumed
  else if !r.promptHashPresent then
    TurnVerdict.errMissingPromptHash
  else if r.actualModelHash ≠ r.expectedModelHash then
    TurnVerdict.errModelRerouteDetected
  else
    TurnVerdict.ok

/-- Any silent prompt byte drop fails loudly with `errInputNotConsumed`. -/
theorem drop_triggers_not_consumed (r : TurnReceipt)
    (hDrop : r.inputBytesConsumed < r.inputBytesSent) :
    validateTurnReceipt r = TurnVerdict.errInputNotConsumed := by
  unfold validateTurnReceipt
  have hne : r.inputBytesConsumed ≠ r.inputBytesSent := Nat.ne_of_lt hDrop
  simp [hne]

/-- An `ok` verdict guarantees exact byte conservation, prompt hash presence, and pinned model identity. -/
theorem ok_implies_integrity (r : TurnReceipt)
    (hOk : validateTurnReceipt r = TurnVerdict.ok) :
    r.inputBytesConsumed = r.inputBytesSent ∧
    r.promptHashPresent = true ∧
    r.actualModelHash = r.expectedModelHash := by
  unfold validateTurnReceipt at hOk
  by_cases h1 : r.inputBytesConsumed ≠ r.inputBytesSent
  · simp [h1] at hOk
  · cases hp : r.promptHashPresent
    · simp [h1, hp] at hOk
    · by_cases h3 : r.actualModelHash ≠ r.expectedModelHash
      · simp [h1, hp, h3] at hOk
      · exact ⟨by omega, rfl, by omega⟩

end AprenderLean.Core.AprCode.PV002
