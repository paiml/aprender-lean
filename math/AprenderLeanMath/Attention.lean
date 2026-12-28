import AprenderLeanMath.Softmax
import Mathlib.Analysis.Real.Sqrt

/-!
# AprenderLean.Math.Attention

Scaled dot-product attention scores, `√d` positivity,
ALiBi linear distance bias bounds/symmetry/decay, and attention-weight simplex invariants.
-/

open Finset

namespace AprenderLean.Math

/-- Scaled dot-product score between query `q` and key `k` with head dimension `d`. -/
noncomputable def scaledScore {d : ℕ} (q k : RVec d) : ℝ :=
  RVec.dot q k / Real.sqrt (d : ℝ)

/-- Attention weights obtained by applying `softmax` to a row of scores. -/
noncomputable def attentionWeights {n : ℕ} (scores : RVec n) : RVec n :=
  softmax scores

/-- ALiBi linear distance bias `-m * |i - j|` with slope `m > 0`. -/
def alibiBias (m : ℝ) (i j : ℤ) : ℝ :=
  -m * |(i - j : ℝ)|

theorem sqrt_headDim_pos {d : ℕ} (hd : 0 < d) : 0 < Real.sqrt (d : ℝ) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)

/-- Scaled dot-product score is symmetric in query and key (`q · k / √d = k · q / √d`). -/
theorem scaledScore_comm {d : ℕ} (q k : RVec d) : scaledScore q k = scaledScore k q := by
  unfold scaledScore
  rw [RVec.dot_comm]

theorem attentionWeights_pos {n : ℕ} (scores : RVec (n + 1)) (i : Fin (n + 1)) :
    0 < attentionWeights scores i :=
  softmax_pos scores i

theorem attentionWeights_sum_eq_one {n : ℕ} (scores : RVec (n + 1)) :
    ∑ i : Fin (n + 1), attentionWeights scores i = 1 :=
  softmax_sum_eq_one scores

/-- ALiBi bias is always non-positive for positive slope `m`. -/
theorem alibiBias_nonpos {m : ℝ} (hm : 0 ≤ m) (i j : ℤ) :
    alibiBias m i j ≤ 0 := by
  unfold alibiBias
  have habs : 0 ≤ |(i - j : ℝ)| := abs_nonneg _
  nlinarith

/-- ALiBi bias is zero on the diagonal (`i = j`). -/
theorem alibiBias_diag (m : ℝ) (i : ℤ) : alibiBias m i i = 0 := by
  unfold alibiBias
  simp

/-- ALiBi bias is symmetric in `(i, j)`. -/
theorem alibiBias_symm (m : ℝ) (i j : ℤ) : alibiBias m i j = alibiBias m j i := by
  unfold alibiBias
  rw [abs_sub_comm]

/-- ALiBi bias decays monotonically with distance when `m ≥ 0`. -/
theorem alibiBias_anti_dist {m : ℝ} (hm : 0 ≤ m) {i₁ j₁ i₂ j₂ : ℤ}
    (hd : |(i₁ - j₁ : ℝ)| ≤ |(i₂ - j₂ : ℝ)|) :
    alibiBias m i₂ j₂ ≤ alibiBias m i₁ j₁ := by
  unfold alibiBias
  nlinarith

end AprenderLean.Math
