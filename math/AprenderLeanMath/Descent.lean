import AprenderLeanMath.RVec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AprenderLean.Math.Descent
1D smooth quadratic descent, abstract 2-block alternating Lyapunov monotonicity,
and linearized RLVR policy-gradient expected-reward variance identity over `RVec n`.
-/

open Finset

namespace AprenderLean.Math

/-- 1D `L`-smooth quadratic upper model `g * x + (L / 2) * x^2`. -/
noncomputable def quadObj (L g x : ℝ) : ℝ := g * x + (L / 2) * x ^ 2

/-- Optimal Newton/gradient step `x* = -g / L` achieves `-g^2 / (2 L)`. -/
theorem quadObj_opt_step {L g : ℝ} (hL : 0 < L) :
    quadObj L g (-g / L) = -(g ^ 2) / (2 * L) := by
  unfold quadObj; field_simp [ne_of_gt hL]; ring

/-- `x* = -g / L` is the global minimizer of `quadObj L g` for `L > 0`. -/
theorem quadObj_ge_opt {L g x : ℝ} (hL : 0 < L) :
    quadObj L g (-g / L) ≤ quadObj L g x := by
  have hdiff : quadObj L g x - quadObj L g (-g / L) = (L / 2) * (x + g / L) ^ 2 := by
    unfold quadObj; field_simp [ne_of_gt hL]; ring
  have hnn : 0 ≤ (L / 2) * (x + g / L) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Any step size `η ∈ [0, 2 / L]` yields non-positive quadratic change `quadObj L g (-η g) ≤ 0`. -/
theorem quadObj_step_le_zero {L g η : ℝ} (hL : 0 < L) (hη0 : 0 ≤ η) (hη2 : η ≤ 2 / L) :
    quadObj L g (-η * g) ≤ 0 := by
  have hLη : L * η ≤ 2 := by
    have := (le_div_iff₀ hL).mp hη2; linarith
  have hfac : quadObj L g (-η * g) = -(η * (2 - L * η) / 2) * g ^ 2 := by
    unfold quadObj; ring
  have hnn : 0 ≤ (η * (2 - L * η) / 2) * g ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hη0 (by linarith)) (by norm_num)) (sq_nonneg g)
  linarith

/-- Single sweep of a 2-block alternating update `(a, b) ↦ (a', uB a' b)`. -/
def altStep {α β : Type} (uA : α → β → α) (uB : α → β → β) (s : α × β) : α × β :=
  let a' := uA s.1 s.2
  (a', uB a' s.2)

/-- `k`-fold iteration of a 2-block alternating update. -/
def altIter {α β : Type} (uA : α → β → α) (uB : α → β → β) : ℕ → α × β → α × β
  | 0, s => s
  | k + 1, s => altStep uA uB (altIter uA uB k s)

/-- One alternating sweep is non-increasing in any blockwise Lyapunov function `Φ`. -/
theorem altStep_le {α β : Type} (Φ : α → β → ℝ) (uA : α → β → α) (uB : α → β → β)
    (hA : ∀ a b, Φ (uA a b) b ≤ Φ a b) (hB : ∀ a b, Φ a (uB a b) ≤ Φ a b) (s : α × β) :
    Φ (altStep uA uB s).1 (altStep uA uB s).2 ≤ Φ s.1 s.2 :=
  le_trans (hB (uA s.1 s.2) s.2) (hA s.1 s.2)

/-- `k` sweeps of an alternating update remain bounded above by the initial Lyapunov value. -/
theorem altIter_le {α β : Type} (Φ : α → β → ℝ) (uA : α → β → α) (uB : α → β → β)
    (hA : ∀ a b, Φ (uA a b) b ≤ Φ a b) (hB : ∀ a b, Φ a (uB a b) ≤ Φ a b)
    (k : ℕ) (s : α × β) :
    Φ (altIter uA uB k s).1 (altIter uA uB k s).2 ≤ Φ s.1 s.2 := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans (altStep_le Φ uA uB hA hB (altIter uA uB k s)) ih

/-- Reward variance under weights `p : RVec n`. -/
noncomputable def rlvrVar {n : ℕ} (p r : RVec n) : ℝ :=
  ∑ i : Fin n, p i * (r i - RVec.dot p r) ^ 2

/-- Linearized RLVR policy-gradient weight update `π_i = p_i (1 + η (r_i - E_p[r]))`. -/
noncomputable def rlvrPolicy {n : ℕ} (p r : RVec n) (η : ℝ) : RVec n :=
  fun i => p i * (1 + η * (r i - RVec.dot p r))

/-- Reward variance is non-negative for non-negative probability weights `p`. -/
theorem rlvrVar_nonneg {n : ℕ} {p r : RVec n} (hp : ∀ i, 0 ≤ p i) : 0 ≤ rlvrVar p r :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

/-- The linearized RLVR policy update preserves total probability mass `∑ π_i = 1`. -/
theorem rlvrPolicy_sum_eq_one {n : ℕ} {p r : RVec n} {η : ℝ} (hsum : RVec.sum p = 1) :
    RVec.sum (rlvrPolicy p r η) = 1 := by
  unfold RVec.sum rlvrPolicy
  have hexp : ∀ i : Fin n, p i * (1 + η * (r i - RVec.dot p r)) =
      p i + η * (p i * r i - p i * RVec.dot p r) := fun i => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change RVec.sum p + η * (RVec.dot p r - RVec.sum p * RVec.dot p r) = 1
  rw [hsum]; ring

/-- Expected reward gain under linearized RLVR equals `η * Var_p(r)`. -/
theorem rlvrPolicy_expected_reward_gain {n : ℕ} {p r : RVec n} {η : ℝ} (hsum : RVec.sum p = 1) :
    RVec.dot (rlvrPolicy p r η) r - RVec.dot p r = η * rlvrVar p r := by
  set μ := RVec.dot p r
  have hvar : rlvrVar p r = (∑ i : Fin n, p i * r i ^ 2) - μ ^ 2 := by
    change ∑ i : Fin n, p i * (r i - μ) ^ 2 = (∑ i : Fin n, p i * r i ^ 2) - μ ^ 2
    have h1 : ∀ i : Fin n, p i * (r i - μ) ^ 2 =
        p i * r i ^ 2 - 2 * μ * (p i * r i) + μ ^ 2 * p i := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdot : ∑ i : Fin n, p i * r i = μ := rfl
    have hp1 : ∑ i : Fin n, p i = 1 := hsum
    rw [hdot, hp1]; ring
  have hdot' : RVec.dot (rlvrPolicy p r η) r =
      μ + η * ((∑ i : Fin n, p i * r i ^ 2) - μ ^ 2) := by
    change ∑ i : Fin n, p i * (1 + η * (r i - μ)) * r i =
      μ + η * ((∑ i : Fin n, p i * r i ^ 2) - μ ^ 2)
    have h2 : ∀ i : Fin n, p i * (1 + η * (r i - μ)) * r i =
        p i * r i + η * (p i * r i ^ 2 - μ * (p i * r i)) := fun i => by ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdot : ∑ i : Fin n, p i * r i = μ := rfl
    rw [hdot]; ring
  rw [hdot', hvar]; ring

/-- For `η ≥ 0` and probability weights `p`, linearized RLVR never decreases expected reward. -/
theorem rlvrPolicy_expected_reward_nonneg {n : ℕ} {p r : RVec n} {η : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : RVec.sum p = 1) (hη : 0 ≤ η) :
    RVec.dot p r ≤ RVec.dot (rlvrPolicy p r η) r := by
  have hgain := rlvrPolicy_expected_reward_gain (p := p) (r := r) (η := η) hsum
  have hnn : 0 ≤ η * rlvrVar p r := mul_nonneg hη (rlvrVar_nonneg hp)
  linarith

end AprenderLean.Math
