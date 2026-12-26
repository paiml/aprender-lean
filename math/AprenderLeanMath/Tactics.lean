import AprenderLeanMath.RVec

/-!
# AprenderLean.Math.Tactics

Reusable Lean 4 tactic macros for real-valued clamping, ratio/contraction bounds,
convex-combination bounds, and finite real-vector sums. Every macro is exercised
by kernel-checked `example` smoke tests below.
-/

namespace AprenderLean.Math

/-- Close clamping goals `min hi (max lo x) ≤ hi`, `lo ≤ min hi (max lo x)`, or their conjunction. -/
macro "apl_clamp" : tactic =>
  `(tactic| first
    | exact min_le_left _ _
    | exact le_min (by assumption) (le_max_left _ _)
    | exact ⟨le_min (by assumption) (le_max_left _ _), min_le_left _ _⟩)

/-- Close ratio and contraction bounds (`0 ≤ a / b`, `a / b ≤ 1`, `x * r ≤ x`). -/
macro "apl_ratio" : tactic =>
  `(tactic| first
    | exact div_nonneg (by assumption) (le_of_lt (by assumption))
    | exact (div_le_one (by assumption)).2 (by assumption)
    | exact mul_le_of_le_one_right (by assumption) (by assumption)
    | positivity)

/-- Close convex-combination bounds `lo ≤ w * a + (1 - w) * b ∧ ... ≤ hi`. -/
macro "apl_weighted_bounds" : tactic =>
  `(tactic| (
    try apply And.intro
    all_goals nlinarith))

/-- Unfold `RVec.sum` and close non-negativity, monotonicity, or constant-sum goals. -/
macro "apl_rvec_sum" : tactic =>
  `(tactic| (
    unfold AprenderLean.Math.RVec.sum
    first
    | exact Finset.sum_nonneg (fun i _ => by solve_by_elim)
    | exact Finset.sum_le_sum (fun i _ => by solve_by_elim)
    | (simp [Finset.sum_const, nsmul_eq_mul]; done)))

-- Kernel-checked smoke tests exercising every macro above.

example (lo hi x : ℝ) (h : lo ≤ hi) : lo ≤ min hi (max lo x) ∧ min hi (max lo x) ≤ hi := by
  apl_clamp

example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  apl_ratio

example (a b : ℝ) (hab : a ≤ b) (hb : 0 < b) : a / b ≤ 1 := by
  apl_ratio

example (lo hi w a b : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha0 : lo ≤ a) (ha1 : a ≤ hi) (hb0 : lo ≤ b) (hb1 : b ≤ hi) :
    lo ≤ w * a + (1 - w) * b ∧ w * a + (1 - w) * b ≤ hi := by
  apl_weighted_bounds

example {n : ℕ} (v : RVec n) (hv : ∀ i, 0 ≤ v i) : 0 ≤ RVec.sum v := by
  apl_rvec_sum

example {n : ℕ} (c : ℝ) : RVec.sum (fun _ : Fin n => c) = (n : ℝ) * c := by
  apl_rvec_sum

end AprenderLean.Math
