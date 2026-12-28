import AprenderLeanMath.RVec
import Mathlib.Analysis.Real.Sqrt

/-!
# AprenderLean.Math.Norm

`RMSNorm` denominator (`rmsDenom`) and `LayerNorm` centering (`centered`) helpers with
kernel-checked denominator positivity (`ε > 0`), zero-epsilon scale homogeneity, and zero-mean centering theorems.
-/

open Finset

namespace AprenderLean.Math

/-- Arithmetic mean of a non-empty `RVec`. -/
noncomputable def rvecMean {n : ℕ} (x : RVec (n + 1)) : ℝ :=
  RVec.sum x / ((n + 1 : ℕ) : ℝ)

/-- Mean squared value of a non-empty `RVec`. -/
noncomputable def rvecMeanSq {n : ℕ} (x : RVec (n + 1)) : ℝ :=
  RVec.normSq x / ((n + 1 : ℕ) : ℝ)

/-- RMSNorm denominator `√(meanSq(x) + ε)`. -/
noncomputable def rmsDenom {n : ℕ} (x : RVec (n + 1)) (ε : ℝ) : ℝ :=
  Real.sqrt (rvecMeanSq x + ε)

/-- Centered vector `x_i - mean(x)`. -/
noncomputable def centered {n : ℕ} (x : RVec (n + 1)) : RVec (n + 1) :=
  fun i => x i - rvecMean x

/-- LayerNorm denominator `√(meanSq(centered x) + ε)`. -/
noncomputable def layerNormDenom {n : ℕ} (x : RVec (n + 1)) (ε : ℝ) : ℝ :=
  rmsDenom (centered x) ε

theorem rvecMeanSq_nonneg {n : ℕ} (x : RVec (n + 1)) : 0 ≤ rvecMeanSq x :=
  div_nonneg (RVec.normSq_nonneg x) (Nat.cast_nonneg (n + 1))

/-- RMSNorm denominator is strictly positive whenever `ε > 0`. -/
theorem rmsDenom_pos {n : ℕ} (x : RVec (n + 1)) {ε : ℝ} (hε : 0 < ε) :
    0 < rmsDenom x ε := by
  unfold rmsDenom
  exact Real.sqrt_pos.mpr (by linarith [rvecMeanSq_nonneg x])

/-- LayerNorm denominator is strictly positive whenever `ε > 0`. -/
theorem layerNormDenom_pos {n : ℕ} (x : RVec (n + 1)) {ε : ℝ} (hε : 0 < ε) :
    0 < layerNormDenom x ε :=
  rmsDenom_pos (centered x) hε

/-- Centered vector has zero sum (`∑ i, (x i - mean x) = 0`). -/
theorem centered_sum_zero {n : ℕ} (x : RVec (n + 1)) :
    RVec.sum (centered x) = 0 := by
  unfold RVec.sum centered rvecMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  unfold RVec.sum
  field_simp [hne]
  ring

/-- Centered vector has zero mean. -/
theorem centered_mean_zero {n : ℕ} (x : RVec (n + 1)) :
    rvecMean (centered x) = 0 := by
  unfold rvecMean
  rw [centered_sum_zero, zero_div]

/-- The RMSNorm denominator (`rmsDenom`) with `ε = 0` scales homogeneously by `|c|`. -/
theorem rmsDenom_zero_scale {n : ℕ} (c : ℝ) (x : RVec (n + 1)) :
    rmsDenom (fun i => c * x i) 0 = |c| * rmsDenom x 0 := by
  unfold rmsDenom rvecMeanSq RVec.normSq
  simp only [add_zero, mul_pow, ← Finset.mul_sum, mul_div_assoc]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end AprenderLean.Math
