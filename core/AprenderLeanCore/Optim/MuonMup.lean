/-!
# AprenderLean.Core.Optim.MuonMup
Zero-Mathlib fixed-point μP width-scaling invariance (`PV-PRETRAIN-003`) and exact
integer Newton-Schulz cubic orthogonalization contraction bounds (`PV-PRETRAIN-004`).
-/

namespace AprenderLean.Core.Optim

/-- Effective μP update magnitude `width * lr` (preserved under width scaling). -/
def mupEffectiveStep (width lr : Nat) : Nat :=
  width * lr

/-- Unrounded Newton-Schulz cubic numerator `3 s^2 x - x^3` at fixed-point scale `s`. -/
def nsCubicNum (s x : Int) : Int :=
  3 * s * s * x - x * x * x

/-- Exact fixed-point Newton-Schulz step `⌊(3 s^2 x - x^3) / (2 s^2)⌋`. -/
def nsCubicStep (s x : Int) : Int :=
  nsCubicNum s x / (2 * s * s)

/-- μP width-scaling invariance: scaling width by `k` and dividing `lr` by `k`
    (when `k ∣ lr`) preserves the effective update magnitude. -/
theorem mup_width_invariant {width lr k : Nat} (_hk : 0 < k) (hdvd : k ∣ lr) :
    mupEffectiveStep (width * k) (lr / k) = mupEffectiveStep width lr := by
  unfold mupEffectiveStep
  rw [Nat.mul_assoc, Nat.mul_div_cancel' hdvd]

/-- Fixed point of Newton-Schulz at the unit scale `x = s`: `nsCubicNum s s = 2 s^3`. -/
theorem nsCubicNum_fixed_point (s : Int) :
    nsCubicNum s s = 2 * s * s * s := by
  unfold nsCubicNum; grind

/-- Exact contraction residual identity: `2 s^3 - (3 s^2 x - x^3) = (s - x)^2 * (2 s + x)`. -/
theorem nsCubicNum_residual_factor (s x : Int) :
    2 * s * s * s - nsCubicNum s x = (s - x) * (s - x) * (2 * s + x) := by
  unfold nsCubicNum; grind

/-- For `0 ≤ x ≤ s`, the Newton-Schulz numerator is bounded above by `2 s^3`. -/
theorem nsCubicNum_le_two_cube {s x : Int} (hx0 : 0 ≤ x) (hxs : x ≤ s) :
    nsCubicNum s x ≤ 2 * s * s * s := by
  have hfac := nsCubicNum_residual_factor s x
  have hsq : 0 ≤ (s - x) * (s - x) := Int.mul_nonneg (by omega) (by omega)
  have hnn : 0 ≤ (s - x) * (s - x) * (2 * s + x) := Int.mul_nonneg hsq (by omega)
  omega

/-- For `0 ≤ x ≤ s`, the Newton-Schulz numerator moves strictly upward or stays fixed: `2 s^2 x ≤ nsCubicNum s x`. -/
theorem nsCubicNum_ge_linear {s x : Int} (hx0 : 0 ≤ x) (hxs : x ≤ s) :
    2 * s * s * x ≤ nsCubicNum s x := by
  have hdiff : nsCubicNum s x - 2 * s * s * x = x * ((s - x) * (s + x)) := by
    unfold nsCubicNum; grind
  have hnn : 0 ≤ x * ((s - x) * (s + x)) :=
    Int.mul_nonneg hx0 (Int.mul_nonneg (by omega) (by omega))
  omega

/-- For `0 < s` and `0 ≤ x ≤ s`, the rounded fixed-point Newton-Schulz step stays bounded by `s`. -/
theorem nsCubicStep_le_scale {s x : Int} (hs : 0 < s) (hx0 : 0 ≤ x) (hxs : x ≤ s) :
    nsCubicStep s x ≤ s := by
  unfold nsCubicStep
  have hden : 0 < 2 * s * s := by
    have hss : 0 < s * s := Int.mul_pos hs hs
    have : 2 * s * s = 2 * (s * s) := Int.mul_assoc 2 s s
    omega
  have hle : nsCubicNum s x ≤ 2 * s * s * s := nsCubicNum_le_two_cube hx0 hxs
  have hdiv := Int.ediv_le_ediv hden hle
  have heq : 2 * s * s * s / (2 * s * s) = s := by
    rw [Int.mul_comm (2 * s * s) s, Int.mul_ediv_cancel s (by omega)]
  omega

end AprenderLean.Core.Optim
