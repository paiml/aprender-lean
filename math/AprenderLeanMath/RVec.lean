import AprenderLeanCore
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# AprenderLean.Math.RVec

Finite real vectors (`RVec n := Fin n → ℝ`), reductions (`sum`, `dot`, `normSq`),
monotonicity/nonnegativity theorems, and reusable Math tactic macros.
-/

open Finset

namespace AprenderLean.Math

/-- A finite vector of real numbers indexed by `Fin n`. -/
abbrev RVec (n : ℕ) := Fin n → ℝ

/-- Sum of all entries in a finite real vector. -/
noncomputable def RVec.sum {n : ℕ} (v : RVec n) : ℝ :=
  ∑ i : Fin n, v i

/-- Dot product of two finite real vectors. -/
noncomputable def RVec.dot {n : ℕ} (u v : RVec n) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm of a finite real vector. -/
noncomputable def RVec.normSq {n : ℕ} (v : RVec n) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

theorem RVec.sum_nonneg {n : ℕ} (v : RVec n) (hv : ∀ i, 0 ≤ v i) : 0 ≤ RVec.sum v :=
  Finset.sum_nonneg (fun i _ => hv i)

theorem RVec.sum_pos {n : ℕ} (v : RVec (n + 1)) (hv : ∀ i, 0 < v i) : 0 < RVec.sum v := by
  unfold RVec.sum
  exact Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty

theorem RVec.sum_le_sum {n : ℕ} (u v : RVec n) (h : ∀ i, u i ≤ v i) :
    RVec.sum u ≤ RVec.sum v :=
  Finset.sum_le_sum (fun i _ => h i)

theorem RVec.sum_const {n : ℕ} (c : ℝ) : RVec.sum (fun _ : Fin n => c) = (n : ℝ) * c := by
  unfold RVec.sum
  simp [Finset.sum_const, nsmul_eq_mul]

theorem RVec.dot_comm {n : ℕ} (u v : RVec n) : RVec.dot u v = RVec.dot v u := by
  unfold RVec.dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm (u i) (v i))

theorem RVec.normSq_nonneg {n : ℕ} (v : RVec n) : 0 ≤ RVec.normSq v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

theorem RVec.normSq_eq_dot {n : ℕ} (v : RVec n) : RVec.normSq v = RVec.dot v v := by
  unfold RVec.normSq RVec.dot
  exact Finset.sum_congr rfl (fun i _ => sq (v i))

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
    try constructor
    all_goals nlinarith))

/-- Unfold `RVec.sum` and close non-negativity, monotonicity, or constant-sum goals. -/
macro "apl_rvec_sum" : tactic =>
  `(tactic| (
    unfold AprenderLean.Math.RVec.sum
    first
    | exact Finset.sum_nonneg (fun i _ => by solve_by_elim)
    | exact Finset.sum_le_sum (fun i _ => by solve_by_elim)
    | simp [Finset.sum_const, nsmul_eq_mul]))

end AprenderLean.Math
