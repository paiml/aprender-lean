import AprenderLean.Math.RVec
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# AprenderLean.Math.Softmax

Canonical `softmax` and `log_softmax` definitions with kernel-checked
partition-of-unity, positivity, `(0, 1]` bounds, shift/max-subtraction
invariance, and monotonicity theorems.
-/

open Finset

namespace AprenderLean.Math

/-- Numerically standard softmax over `Fin n`. -/
noncomputable def softmax {n : ℕ} (x : RVec n) : RVec n :=
  fun i => Real.exp (x i) / ∑ j : Fin n, Real.exp (x j)

/-- Log-softmax over `Fin n`. -/
noncomputable def logSoftmax {n : ℕ} (x : RVec n) : RVec n :=
  fun i => Real.log (softmax x i)

/-- Partition function `∑ j, exp (x j)` is strictly positive for non-empty vectors. -/
theorem softmax_partition_pos {n : ℕ} (x : RVec (n + 1)) :
    0 < ∑ j : Fin (n + 1), Real.exp (x j) :=
  Finset.sum_pos (fun j _ => Real.exp_pos (x j)) Finset.univ_nonempty

/-- Every softmax output is strictly positive. -/
theorem softmax_pos {n : ℕ} (x : RVec (n + 1)) (i : Fin (n + 1)) :
    0 < softmax x i :=
  div_pos (Real.exp_pos (x i)) (softmax_partition_pos x)

/-- Every softmax output is at most `1`. -/
theorem softmax_le_one {n : ℕ} (x : RVec (n + 1)) (i : Fin (n + 1)) :
    softmax x i ≤ 1 := by
  unfold softmax
  have hpos := softmax_partition_pos x
  rw [div_le_one hpos]
  exact Finset.single_le_sum (f := fun j => Real.exp (x j))
    (fun j _ => le_of_lt (Real.exp_pos (x j))) (Finset.mem_univ i)

/-- Softmax outputs sum to `1` (partition of unity). -/
theorem softmax_sum_eq_one {n : ℕ} (x : RVec (n + 1)) :
    ∑ i : Fin (n + 1), softmax x i = 1 := by
  unfold softmax
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (softmax_partition_pos x))

/-- Softmax is invariant under uniform constant shifts `x_j ↦ x_j + c`. -/
theorem softmax_shift_invariant {n : ℕ} (x : RVec (n + 1)) (c : ℝ) (i : Fin (n + 1)) :
    softmax (fun j => x j + c) i = softmax x i := by
  unfold softmax
  have hexp : ∀ j : Fin (n + 1), Real.exp (x j + c) = Real.exp (x j) * Real.exp c :=
    fun j => Real.exp_add (x j) c
  simp_rw [hexp, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos c))

/-- Softmax is invariant under max-subtraction `x_j ↦ x_j - M`. -/
theorem softmax_max_sub_invariant {n : ℕ} (x : RVec (n + 1)) (M : ℝ) (i : Fin (n + 1)) :
    softmax (fun j => x j - M) i = softmax x i := by
  have h := softmax_shift_invariant x (-M) i
  simpa [sub_eq_add_neg] using h

/-- Softmax preserves ordering: `x i ≤ x j → softmax x i ≤ softmax x j`. -/
theorem softmax_mono {n : ℕ} (x : RVec (n + 1)) {i j : Fin (n + 1)} (h : x i ≤ x j) :
    softmax x i ≤ softmax x j := by
  unfold softmax
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h) (le_of_lt (softmax_partition_pos x))

/-- Log-softmax is non-positive (`logSoftmax x i ≤ 0`). -/
theorem logSoftmax_le_zero {n : ℕ} (x : RVec (n + 1)) (i : Fin (n + 1)) :
    logSoftmax x i ≤ 0 :=
  Real.log_nonpos (le_of_lt (softmax_pos x i)) (softmax_le_one x i)

end AprenderLean.Math
