/-!
# AprenderLean.Core.RLVR.BoundedReward
Zero-Mathlib universal `[0, 1000]` milli-reward verifier algebra with fail-closed
zeroing shared across code, WASM, and ASR verifiers (`PV-RLVR-001`, `PV-WAPR-005`, `PV-RUCHY-ML-005`).
-/

namespace AprenderLean.Core.RLVR

/-- Reusable bounded milli-reward carrying proof of `milli ≤ 1000` and fail-closed zeroing. -/
structure BoundedMilliReward where
  passed : Bool
  milli : Nat
  hBound : milli ≤ 1000
  hFailZero : passed = false → milli = 0
  deriving DecidableEq, Repr

/-- Construct a fail-closed bounded milli-reward from a gate boolean and raw score. -/
def gateReward (allGatesOk : Bool) (rawScore : Nat) : BoundedMilliReward :=
  if _h : allGatesOk = true then
    { passed := true
      milli := min rawScore 1000
      hBound := Nat.min_le_right rawScore 1000
      hFailZero := fun hf => by cases hf }
  else
    { passed := false
      milli := 0
      hBound := Nat.zero_le 1000
      hFailZero := fun _ => rfl }

/-- Conjunction of two independent verifier gates. -/
def combineGates (g1 g2 : Bool) : Bool := g1 && g2

/-- Conjunction of a list of verifier gates (true iff every gate passes). -/
def allGatesPass : List Bool → Bool
  | [] => true
  | g :: gs => g && allGatesPass gs

/-- Every gated reward is bounded above by `1000`. -/
theorem gateReward_le_1000 (ok : Bool) (raw : Nat) :
    (gateReward ok raw).milli ≤ 1000 :=
  (gateReward ok raw).hBound

/-- Any failed gate produces strictly zero milli-reward. -/
theorem gateReward_fail_zero (raw : Nat) :
    (gateReward false raw).milli = 0 := rfl

/-- Failure of the left gate zeroes the combined reward regardless of the right gate. -/
theorem left_gate_fail_zeroes (g2 : Bool) (raw : Nat) :
    (gateReward (combineGates false g2) raw).milli = 0 := rfl

/-- Failure of the right gate zeroes the combined reward regardless of the left gate. -/
theorem right_gate_fail_zeroes (g1 : Bool) (raw : Nat) :
    (gateReward (combineGates g1 false) raw).milli = 0 := by
  unfold combineGates; cases g1 <;> rfl

/-- Gate conjunction is commutative. -/
theorem combineGates_comm (g1 g2 : Bool) :
    combineGates g1 g2 = combineGates g2 g1 := by
  unfold combineGates; cases g1 <;> cases g2 <;> rfl

/-- Any `false` gate anywhere in a verifier list forces `allGatesPass` to `false` and zeroes reward. -/
theorem allGatesPass_false_zeroes (pre post : List Bool) (raw : Nat) :
    (gateReward (allGatesPass (pre ++ false :: post)) raw).milli = 0 := by
  have h : allGatesPass (pre ++ false :: post) = false := by
    induction pre with
    | nil => rfl
    | cons b bs ih => simp [allGatesPass, ih]
  rw [h]; rfl

end AprenderLean.Core.RLVR
