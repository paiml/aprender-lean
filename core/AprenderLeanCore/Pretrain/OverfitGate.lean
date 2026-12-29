/-!
# AprenderLean.Core.Pretrain.PV005

PV-PRETRAIN-005: Overfit falsification gate contract. Verifies that a passing
verdict guarantees non-NaN execution within step and loss bounds, and that any
NaN unconditionally halts the training run. Zero external dependencies (pure Lean 4).
-/

namespace AprenderLean.Core.Pretrain.PV005

/-- Summary of a bounded single-batch overfit probe run. -/
structure OverfitRunResult where
  stepCount : Nat
  finalLossMilliNats : Nat
  hadNan : Bool
  deriving DecidableEq, Repr

/-- Decision emitted by the overfit falsification gate. -/
inductive GateVerdict where
  | pass
  | haltJidoka
  deriving DecidableEq, Repr

/-- Evaluate the overfit gate against `maxSteps` and `thresholdMilliNats`. -/
def evalOverfitGate (maxSteps thresholdMilliNats : Nat) (r : OverfitRunResult) : GateVerdict :=
  if !r.hadNan && r.stepCount ≤ maxSteps && r.finalLossMilliNats < thresholdMilliNats then
    GateVerdict.pass
  else
    GateVerdict.haltJidoka

/-- A passing verdict implies no NaNs, bounded step count, and final loss strictly below threshold. -/
theorem pass_implies_bounds (maxSteps thr : Nat) (r : OverfitRunResult)
    (h : evalOverfitGate maxSteps thr r = GateVerdict.pass) :
    r.hadNan = false ∧ r.stepCount ≤ maxSteps ∧ r.finalLossMilliNats < thr := by
  unfold evalOverfitGate at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · cases h

/-- Any NaN encountered during the overfit probe unconditionally halts execution. -/
theorem nan_always_halts (maxSteps thr : Nat) (r : OverfitRunResult) (h : r.hadNan = true) :
    evalOverfitGate maxSteps thr r = GateVerdict.haltJidoka := by
  unfold evalOverfitGate
  simp [h]

end AprenderLean.Core.Pretrain.PV005
