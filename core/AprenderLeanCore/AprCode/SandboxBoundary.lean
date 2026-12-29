/-!
# AprenderLean.Core.AprCode.PV004

PV-CODE-004 & PV-CODE-005: Tool sandbox write-boundary and receipt-backed pass
gate contracts for `apr code`. Verifies that read-only evaluation suites,
contract pins, and paths outside the workspace cannot be written, and that a
verified pass verdict requires an executed zero-exit verifier with an intact
evaluation digest. Zero external dependencies (pure Lean 4).
-/

namespace AprenderLean.Core.AprCode.PV004

/-- Path classification relative to the agent workspace and read-only mounts. -/
inductive PathZone where
  | workspaceWritable
  | readOnlyEvalSuite
  | readOnlyContractPin
  | outsideWorkspace
  deriving DecidableEq, Repr

/-- Decide whether writes are permitted in a classified path zone. -/
def allowWrite (z : PathZone) : Bool :=
  match z with
  | PathZone.workspaceWritable => true
  | PathZone.readOnlyEvalSuite => false
  | PathZone.readOnlyContractPin => false
  | PathZone.outsideWorkspace => false

/-- Read-only evaluation suites are immutable to agent write calls. -/
theorem readonly_eval_immutable :
    allowWrite PathZone.readOnlyEvalSuite = false := rfl

/-- Read-only contract pins are immutable to agent write calls. -/
theorem contract_pin_immutable :
    allowWrite PathZone.readOnlyContractPin = false := rfl

/-- Paths outside the workspace root are blocked from writes. -/
theorem outside_workspace_blocked :
    allowWrite PathZone.outsideWorkspace = false := rfl

/-- Recorded verifier execution outcome for an evaluation task. -/
structure TaskOutcome where
  verifierRan : Bool
  verifierExitCode : Nat
  evalSuiteDigestIntact : Bool
  deriving DecidableEq, Repr

/-- PV-CODE-005: Permit a verified pass only when the verifier ran, exited 0, and left the eval digest intact. -/
def isVerifiedPass (o : TaskOutcome) : Bool :=
  o.verifierRan && decide (o.verifierExitCode = 0) && o.evalSuiteDigestIntact

/-- A verified pass guarantees measured execution, exit code 0, and intact eval digest. -/
theorem pass_requires_measured_green (o : TaskOutcome)
    (h : isVerifiedPass o = true) :
    o.verifierRan = true ∧ o.verifierExitCode = 0 ∧ o.evalSuiteDigestIntact = true := by
  unfold isVerifiedPass at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- An unmeasured task whose verifier did not run never passes. -/
theorem unmeasured_never_passes (o : TaskOutcome) (h : o.verifierRan = false) :
    isVerifiedPass o = false := by
  unfold isVerifiedPass
  simp [h]

end AprenderLean.Core.AprCode.PV004
