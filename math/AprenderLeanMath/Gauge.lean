import AprenderLeanMath.RVec
import AprenderLeanMath.Rounding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AprenderLean.Math.Gauge
2×2 RoPE centralizer & orthogonality, bilinear gauge invariance, unclipped AM-GM
scaling optimality, and clipped FP16/BF16 window `[lo, hi]` optimality.
-/

open Finset Matrix

namespace AprenderLean.Math

/-- 2×2 planar rotation matrix used in rotary position embeddings (RoPE). -/
noncomputable def ropeMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Real.cos θ
    | ⟨0, _⟩, ⟨1, _⟩ => -Real.sin θ
    | ⟨1, _⟩, ⟨0, _⟩ => Real.sin θ
    | ⟨1, _⟩, ⟨1, _⟩ => Real.cos θ

/-- RoPE rotation composition is additive in the angle. -/
theorem ropeMat_add (θ φ : ℝ) : ropeMat (θ + φ) = ropeMat θ * ropeMat φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ropeMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- RoPE rotation matrices are orthogonal: `R(θ)ᵀ * R(θ) = I`. -/
theorem ropeMat_transpose_mul (θ : ℝ) : (ropeMat θ)ᵀ * ropeMat θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ropeMat, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

/-- A 2×2 matrix commutes with a non-trivial RoPE rotation iff it is a scaled rotation. -/
theorem ropeMat_centralizer {θ : ℝ} (hsin : Real.sin θ ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ropeMat θ * A = A * ropeMat θ ↔ A 0 0 = A 1 1 ∧ A 0 1 = -A 1 0 := by
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    simp [ropeMat, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    have h1 : Real.sin θ * (A 1 0 + A 0 1) = 0 := by linarith
    have h2 : Real.sin θ * (A 0 0 - A 1 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h0 | h1'
    · exact absurd h0 hsin
    · rcases mul_eq_zero.mp h2 with h0 | h2'
      · exact absurd h0 hsin
      · exact ⟨by linarith, by linarith⟩
  · rintro ⟨hdiag, hoff⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ropeMat, Matrix.mul_apply, Fin.sum_univ_two, hdiag, hoff] <;> ring

/-- Coordinate-wise diagonal scaling of a real vector. -/
noncomputable def scaleVec {n : ℕ} (d x : RVec n) : RVec n := fun i => d i * x i

/-- Coordinate-wise inverse diagonal scaling of a real vector. -/
noncomputable def invScaleVec {n : ℕ} (d x : RVec n) : RVec n := fun i => (d i)⁻¹ * x i

/-- Bilinear inner product is invariant under dual diagonal scaling `(D x, D⁻¹ y)`. -/
theorem bilinear_gauge_invariant {n : ℕ} (d x y : RVec n) (hd : ∀ i, d i ≠ 0) :
    RVec.dot (scaleVec d x) (invScaleVec d y) = RVec.dot x y := by
  unfold RVec.dot scaleVec invScaleVec
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi := hd i; field_simp [hi]

/-- Dual-channel quantization scale balance cost `a * s + b / s`. -/
noncomputable def gaugeCost (a b s : ℝ) : ℝ := a * s + b / s

/-- Clipped optimal quantization scale in `[lo, hi]`. -/
noncomputable def clippedOptScale (lo hi a b : ℝ) : ℝ := clampReal lo hi (Real.sqrt (b / a))

/-- AM-GM lower bound: `2 √(a b) ≤ a * s + b / s` for `a, b ≥ 0` and `s > 0`. -/
theorem gaugeCost_ge_two_sqrt {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    2 * Real.sqrt (a * b) ≤ gaugeCost a b s := by
  unfold gaugeCost
  have h1 : 0 ≤ (Real.sqrt (a * s) - Real.sqrt (b / s)) ^ 2 := sq_nonneg _
  have has : 0 ≤ a * s := mul_nonneg ha (le_of_lt hs)
  have hbs : 0 ≤ b / s := div_nonneg hb (le_of_lt hs)
  have hprod : Real.sqrt (a * s) * Real.sqrt (b / s) = Real.sqrt (a * b) := by
    rw [← Real.sqrt_mul has]; congr 1; field_simp [ne_of_gt hs]
  nlinarith [Real.sq_sqrt has, Real.sq_sqrt hbs]

/-- Unclipped optimum `s* = √(b / a)` attains the AM-GM lower bound `2 √(a b)`. -/
theorem gaugeCost_opt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gaugeCost a b (Real.sqrt (b / a)) = 2 * Real.sqrt (a * b) := by
  unfold gaugeCost
  have hsq : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have h1 : a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
    calc a * Real.sqrt (b / a) = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by
          rw [Real.sqrt_sq (le_of_lt ha)]
      _ = Real.sqrt (a ^ 2 * (b / a)) := by rw [← Real.sqrt_mul (sq_nonneg a)]
      _ = Real.sqrt (a * b) := by congr 1; field_simp [ne_of_gt ha]
  have h2 : b / Real.sqrt (b / a) = Real.sqrt (a * b) := by
    rw [div_eq_iff (ne_of_gt hsq), ← Real.sqrt_mul (mul_nonneg (le_of_lt ha) (le_of_lt hb))]
    have hEq : a * b * (b / a) = b ^ 2 := by field_simp [ne_of_gt ha]
    rw [hEq, Real.sqrt_sq (le_of_lt hb)]
  linarith

/-- `gaugeCost` is monotone non-decreasing on `[√(b/a), ∞)`. -/
theorem gaugeCost_mono_right {a b s₁ s₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : Real.sqrt (b / a) ≤ s₁) (h12 : s₁ ≤ s₂) :
    gaugeCost a b s₁ ≤ gaugeCost a b s₂ := by
  have hs1 : 0 < s₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hb ha)) h1
  have hs2 : 0 < s₂ := lt_of_lt_of_le hs1 h12
  have hsq : b / a ≤ s₁ * s₂ := by
    have := mul_le_mul h1 (le_trans h1 h12) (le_of_lt (Real.sqrt_pos.mpr (div_pos hb ha))) (le_of_lt hs1)
    rwa [Real.mul_self_sqrt (le_of_lt (div_pos hb ha))] at this
  have hba : b ≤ a * (s₁ * s₂) := by linarith [(div_le_iff₀ ha).mp hsq]
  have hdiff : gaugeCost a b s₂ - gaugeCost a b s₁ =
      (s₂ - s₁) * (a * (s₁ * s₂) - b) / (s₁ * s₂) := by
    unfold gaugeCost; field_simp [ne_of_gt hs1, ne_of_gt hs2]; ring
  have hnn := div_nonneg (mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr hba)) (le_of_lt (mul_pos hs1 hs2))
  linarith

/-- `gaugeCost` is monotone non-increasing on `(0, √(b/a)]`. -/
theorem gaugeCost_anti_left {a b s₁ s₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs1 : 0 < s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ Real.sqrt (b / a)) :
    gaugeCost a b s₂ ≤ gaugeCost a b s₁ := by
  have hs2 : 0 < s₂ := lt_of_lt_of_le hs1 h12
  have hsq : s₁ * s₂ ≤ b / a := by
    have := mul_le_mul (le_trans h12 h2) h2 (le_of_lt hs2) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (le_of_lt (div_pos hb ha))] at this
  have hba : a * (s₁ * s₂) ≤ b := by linarith [(le_div_iff₀ ha).mp hsq]
  have hdiff : gaugeCost a b s₁ - gaugeCost a b s₂ =
      (s₂ - s₁) * (b - a * (s₁ * s₂)) / (s₁ * s₂) := by
    unfold gaugeCost; field_simp [ne_of_gt hs1, ne_of_gt hs2]; ring
  have hnn := div_nonneg (mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr hba)) (le_of_lt (mul_pos hs1 hs2))
  linarith

/-- Clamping `√(b / a)` to `[lo, hi]` achieves the global minimum of `gaugeCost` on `[lo, hi]`. -/
theorem gaugeCost_clippedOpt_le {lo hi a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : 0 < lo) (hlohi : lo ≤ hi) (hs_lo : lo ≤ s) (hs_hi : s ≤ hi) :
    gaugeCost a b (clippedOptScale lo hi a b) ≤ gaugeCost a b s := by
  set opt := Real.sqrt (b / a)
  unfold clippedOptScale clampReal
  by_cases h1 : opt ≤ lo
  · rw [max_eq_left h1, min_eq_right hlohi]; exact gaugeCost_mono_right ha hb h1 hs_lo
  · push Not at h1; rw [max_eq_right (le_of_lt h1)]
    by_cases h2 : hi ≤ opt
    · rw [min_eq_left h2]; exact gaugeCost_anti_left ha hb (lt_of_lt_of_le hlo hs_lo) hs_hi h2
    · push Not at h2; rw [min_eq_right (le_of_lt h2), gaugeCost_opt ha hb]
      exact gaugeCost_ge_two_sqrt (le_of_lt ha) (le_of_lt hb) (lt_of_lt_of_le hlo hs_lo)

end AprenderLean.Math
