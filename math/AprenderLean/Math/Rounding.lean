import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# AprenderLean.Math.Rounding

Real clamping `[lo, hi]`, nearest-integer rounding error `|x - round x| ≤ 1/2`,
and symmetric affine quantization error bounds.
-/

namespace AprenderLean.Math

/-- Real clamping into `[lo, hi]`. -/
def clampReal (lo hi x : ℝ) : ℝ :=
  min hi (max lo x)

theorem clampReal_le_hi (lo hi x : ℝ) : clampReal lo hi x ≤ hi :=
  min_le_left hi (max lo x)

theorem clampReal_ge_lo {lo hi x : ℝ} (h : lo ≤ hi) : lo ≤ clampReal lo hi x :=
  le_min h (le_max_left lo x)

theorem clampReal_mem {lo hi x : ℝ} (h : lo ≤ hi) :
    lo ≤ clampReal lo hi x ∧ clampReal lo hi x ≤ hi :=
  ⟨clampReal_ge_lo h, clampReal_le_hi lo hi x⟩

theorem clampReal_idempotent {lo hi x : ℝ} (h : lo ≤ hi) :
    clampReal lo hi (clampReal lo hi x) = clampReal lo hi x := by
  have ⟨hlo, hhi⟩ := clampReal_mem (x := x) h
  change min hi (max lo (clampReal lo hi x)) = clampReal lo hi x
  rw [max_eq_right hlo, min_eq_right hhi]

/-- Distance from any real `x` to `round x` is at most `1/2`. -/
theorem abs_sub_round_le_half (x : ℝ) : |x - (round x : ℝ)| ≤ 1 / 2 :=
  abs_sub_round x

/-- Uniform affine quantization (`q = round(x / s)`, dequant `q * s`) has error `≤ s / 2` for `s > 0`. -/
theorem affine_quant_error_le_half_scale {x s : ℝ} (hs : 0 < s) :
    |x - (round (x / s) : ℝ) * s| ≤ s / 2 := by
  have h1 : |x / s - (round (x / s) : ℝ)| ≤ 1 / 2 := abs_sub_round (x / s)
  have h2 : |x - (round (x / s) : ℝ) * s| = |x / s - (round (x / s) : ℝ)| * |s| := by
    rw [← abs_mul]
    congr 1
    field_simp [ne_of_gt hs]
  rw [h2, abs_of_pos hs]
  nlinarith

end AprenderLean.Math
