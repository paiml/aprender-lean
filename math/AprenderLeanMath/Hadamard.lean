import AprenderLeanMath.RVec
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AprenderLean.Math.Hadamard
Inductive Walsh-Hadamard matrices `H_k` over `Fin (2 ^ k)`, normalized orthonormal
transforms `U_k = H_k / √(2 ^ k)`, Euclidean norm preservation, and incoherence bounds.
-/

open Finset Matrix

namespace AprenderLean.Math

/-- Inductive Walsh-Hadamard matrix `H_k ∈ {±1}^{2^k × 2^k}`. -/
noncomputable def hadamardMat : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ
  | 0 => Matrix.of fun _ _ => 1
  | k + 1 => Matrix.of fun i j =>
    (if i.val % 2 = 1 ∧ j.val % 2 = 1 then (-1 : ℝ) else 1) *
      hadamardMat k ⟨i.val / 2, by have := i.isLt; omega⟩ ⟨j.val / 2, by have := j.isLt; omega⟩

/-- Normalized orthonormal Walsh-Hadamard matrix `U_k = (1 / √(2^k)) • H_k`. -/
noncomputable def normHadamardMat (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
  (1 / Real.sqrt (2 ^ k : ℝ)) • hadamardMat k

/-- Apply the normalized Walsh-Hadamard transform `U_k` to a vector `x : RVec (2 ^ k)`. -/
noncomputable def hadamardApply (k : ℕ) (x : RVec (2 ^ k)) : RVec (2 ^ k) :=
  fun i => ∑ j : Fin (2 ^ k), normHadamardMat k i j * x j

private theorem sum_range_two_mul (g : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), g m =
      ∑ m ∈ Finset.range n, (g (2 * m) + g (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

private theorem sum_fin_two_pow_succ {k : ℕ} (f : Fin (2 ^ (k + 1)) → ℝ) :
    ∑ r : Fin (2 ^ (k + 1)), f r =
      ∑ q : Fin (2 ^ k), (f ⟨2 * q.val, by have := q.isLt; omega⟩ +
        f ⟨2 * q.val + 1, by have := q.isLt; omega⟩) := by
  let g : ℕ → ℝ := fun m => if h : m < 2 ^ (k + 1) then f ⟨m, h⟩ else 0
  have h1 : ∑ r : Fin (2 ^ (k + 1)), f r = ∑ m ∈ Finset.range (2 ^ (k + 1)), g m := by
    rw [← Fin.sum_univ_eq_sum_range g]; exact Finset.sum_congr rfl fun r _ => by simp [g, r.isLt]
  have h2 : ∑ q : Fin (2 ^ k), (f ⟨2 * q.val, by have := q.isLt; omega⟩ +
      f ⟨2 * q.val + 1, by have := q.isLt; omega⟩) =
      ∑ m ∈ Finset.range (2 ^ k), (g (2 * m) + g (2 * m + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => g (2 * m) + g (2 * m + 1))]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h0 : 2 * q.val < 2 ^ (k + 1) := by have := q.isLt; omega
    have h1' : 2 * q.val + 1 < 2 ^ (k + 1) := by have := q.isLt; omega
    simp [g, h0, h1']
  rw [h1, h2, show 2 ^ (k + 1) = 2 * 2 ^ k by ring, sum_range_two_mul]

/-- Every entry of `H_k` satisfies `(H_k i j)^2 = 1`. -/
theorem hadamardMat_entry_sq (k : ℕ) (i j : Fin (2 ^ k)) : (hadamardMat k i j) ^ 2 = 1 := by
  induction k with
  | zero => simp [hadamardMat]
  | succ k ih =>
    simp only [hadamardMat, Matrix.of_apply, mul_pow]
    rw [ih ⟨i.val / 2, by have := i.isLt; omega⟩ ⟨j.val / 2, by have := j.isLt; omega⟩]
    split_ifs <;> norm_num

/-- Every entry of `H_k` has unit absolute value `|H_k i j| = 1`. -/
theorem hadamardMat_entry_abs (k : ℕ) (i j : Fin (2 ^ k)) : |hadamardMat k i j| = 1 := by
  have hsq : |hadamardMat k i j| ^ 2 = 1 ^ 2 := by rw [sq_abs, hadamardMat_entry_sq]; norm_num
  nlinarith [abs_nonneg (hadamardMat k i j)]

/-- Walsh-Hadamard matrices are symmetric: `H_kᵀ = H_k`. -/
theorem hadamardMat_symm (k : ℕ) : (hadamardMat k)ᵀ = hadamardMat k := by
  induction k with
  | zero => ext i j; simp [hadamardMat]
  | succ k ih =>
    ext i j; simp only [Matrix.transpose_apply, hadamardMat, Matrix.of_apply]
    have hp := congr_fun (congr_fun ih ⟨i.val / 2, by have := i.isLt; omega⟩) ⟨j.val / 2, by have := j.isLt; omega⟩
    simp only [Matrix.transpose_apply] at hp; rw [hp]; simp [and_comm]

/-- Orthogonality of unnormalized Walsh-Hadamard matrices: `H_k * H_k = 2^k • I`. -/
theorem hadamardMat_mul_self (k : ℕ) :
    hadamardMat k * hadamardMat k = ((2 ^ k : ℝ)) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) := by
  induction k with
  | zero => ext i j; fin_cases i; fin_cases j; simp [hadamardMat, Matrix.mul_apply]
  | succ k ih =>
    ext i j; rw [Matrix.mul_apply, sum_fin_two_pow_succ]
    have hstep : ∀ q : Fin (2 ^ k),
        hadamardMat (k + 1) i ⟨2 * q.val, by have := q.isLt; omega⟩ *
          hadamardMat (k + 1) ⟨2 * q.val, by have := q.isLt; omega⟩ j +
        hadamardMat (k + 1) i ⟨2 * q.val + 1, by have := q.isLt; omega⟩ *
          hadamardMat (k + 1) ⟨2 * q.val + 1, by have := q.isLt; omega⟩ j =
        (if i.val % 2 = j.val % 2 then (2 : ℝ) else 0) *
          (hadamardMat k ⟨i.val / 2, by have := i.isLt; omega⟩ q *
           hadamardMat k q ⟨j.val / 2, by have := j.isLt; omega⟩) := by
      intro q; simp only [hadamardMat, Matrix.of_apply]
      have hq0 : (⟨(2 * q.val) / 2, by have := q.isLt; omega⟩ : Fin (2 ^ k)) = q := Fin.ext (by dsimp; omega)
      have hq1 : (⟨(2 * q.val + 1) / 2, by have := q.isLt; omega⟩ : Fin (2 ^ k)) = q := Fin.ext (by dsimp; omega)
      have hm0 : (2 * q.val) % 2 = 0 := by omega
      have hm1 : (2 * q.val + 1) % 2 = 1 := by omega
      simp only [hm0, hm1, hq0, hq1]
      rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with hi | hi <;>
        rcases (show j.val % 2 = 0 ∨ j.val % 2 = 1 by omega) with hj | hj <;>
        simp [hi, hj] <;> ring
    simp_rw [hstep, ← Finset.mul_sum]
    have hp := congr_fun (congr_fun ih ⟨i.val / 2, by have := i.isLt; omega⟩) ⟨j.val / 2, by have := j.isLt; omega⟩
    rw [Matrix.mul_apply] at hp; rw [hp]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hmod : i.val % 2 = j.val % 2
    · by_cases hdiv : (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin (2 ^ k)) = ⟨j.val / 2, by have := j.isLt; omega⟩
      · have hij : i = j := Fin.ext (by have := congr_arg Fin.val hdiv; dsimp at this; omega)
        simp [hij, pow_succ]; ring
      · have hij : i ≠ j := fun h => hdiv (by subst h; rfl); simp [hdiv, hij]
    · have hij : i ≠ j := fun h => hmod (by subst h; rfl); simp [hmod, hij]

/-- Normalized Walsh-Hadamard transform is orthonormal: `U_k * U_kᵀ = I`. -/
theorem normHadamardMat_mul_transpose (k : ℕ) : normHadamardMat k * (normHadamardMat k)ᵀ = 1 := by
  unfold normHadamardMat
  rw [Matrix.transpose_smul, hadamardMat_symm, Matrix.smul_mul, Matrix.mul_smul,
      hadamardMat_mul_self, smul_smul, smul_smul]
  have hpos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hsq : Real.sqrt (2 ^ k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : (1 / Real.sqrt (2 ^ k : ℝ)) * (1 / Real.sqrt (2 ^ k : ℝ)) * (2 ^ k : ℝ) = 1 := by
    have hsq2 := Real.sq_sqrt (le_of_lt hpos); field_simp [hsq]; linarith
  rw [h1, one_smul]

/-- Normalized Walsh-Hadamard transform preserves squared Euclidean norm: `‖U_k x‖₂² = ‖x‖₂²`. -/
theorem hadamardApply_normSq (k : ℕ) (x : RVec (2 ^ k)) :
    RVec.normSq (hadamardApply k x) = RVec.normSq x := by
  unfold RVec.normSq hadamardApply
  have hexp : ∀ i : Fin (2 ^ k), (∑ j : Fin (2 ^ k), normHadamardMat k i j * x j) ^ 2 =
      ∑ j : Fin (2 ^ k), ∑ l : Fin (2 ^ k), (normHadamardMat k i j * normHadamardMat k i l) * (x j * x l) := by
    intro i; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
  have hinner : ∀ l : Fin (2 ^ k),
      ∑ i : Fin (2 ^ k), (normHadamardMat k i j * normHadamardMat k i l) * (x j * x l) =
      (if j = l then (1 : ℝ) else 0) * (x j * x l) := by
    intro l; rw [← Finset.sum_mul]; congr 1
    have horth := congr_fun (congr_fun (normHadamardMat_mul_transpose k) j) l
    rw [Matrix.mul_apply, Matrix.one_apply] at horth
    have hsym : ∀ a b, normHadamardMat k a b = normHadamardMat k b a := by
      intro a b; unfold normHadamardMat; simp only [Matrix.smul_apply, smul_eq_mul]
      have hs := congr_fun (congr_fun (hadamardMat_symm k) a) b
      simp only [Matrix.transpose_apply] at hs; rw [hs]
    simpa [Matrix.transpose_apply, hsym] using horth
  simp_rw [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]; simp [sq]

/-- Walsh-Hadamard incoherence bound: `|(U_k x) i| ≤ ‖x‖₁ / √(2^k)`. -/
theorem hadamardApply_incoherence (k : ℕ) (x : RVec (2 ^ k)) (i : Fin (2 ^ k)) :
    |hadamardApply k x i| ≤ (∑ j : Fin (2 ^ k), |x j|) / Real.sqrt (2 ^ k : ℝ) := by
  unfold hadamardApply normHadamardMat
  have hpos : (0 : ℝ) < Real.sqrt (2 ^ k : ℝ) := Real.sqrt_pos.mpr (by positivity)
  calc |∑ j : Fin (2 ^ k), ((1 / Real.sqrt (2 ^ k : ℝ)) • hadamardMat k) i j * x j|
      ≤ ∑ j : Fin (2 ^ k), |((1 / Real.sqrt (2 ^ k : ℝ)) • hadamardMat k) i j * x j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (2 ^ k), |x j| / Real.sqrt (2 ^ k : ℝ) :=
        Finset.sum_congr rfl fun j _ => by
          simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_div, abs_one, abs_of_pos hpos,
            hadamardMat_entry_abs]; ring
    _ = (∑ j : Fin (2 ^ k), |x j|) / Real.sqrt (2 ^ k : ℝ) := by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

end AprenderLean.Math
