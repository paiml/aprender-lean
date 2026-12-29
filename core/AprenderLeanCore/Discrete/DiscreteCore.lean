/-!
# AprenderLean.Core.Discrete.DiscreteCore
Zero-Mathlib modular congruence, divisibility, GCD, and triangular-number combinatorics
seed lemmas for Wave 4 sovereign prover training and benchmarks (`PV-MATH-001/002`).
-/

namespace AprenderLean.Core.Discrete

/-- Congruence modulo `m`: `a % m = b % m`. -/
def modCongr (m a b : Nat) : Prop :=
  a % m = b % m

/-- Triangular sum `triSum n = n * (n + 1) / 2`. -/
def triSum (n : Nat) : Nat :=
  n * (n + 1) / 2

/-- Congruence modulo `m` is reflexive. -/
theorem modCongr_refl (m a : Nat) : modCongr m a a := rfl

/-- Congruence modulo `m` is preserved by addition. -/
theorem modCongr_add {m a b c d : Nat} (hab : modCongr m a b) (hcd : modCongr m c d) :
    modCongr m (a + c) (b + d) := by
  unfold modCongr at hab hcd ⊢
  rw [Nat.add_mod, hab, hcd, ← Nat.add_mod]

/-- Congruence modulo `m` is preserved by multiplication. -/
theorem modCongr_mul {m a b c d : Nat} (hab : modCongr m a b) (hcd : modCongr m c d) :
    modCongr m (a * c) (b * d) := by
  unfold modCongr at hab hcd ⊢
  rw [Nat.mul_mod, hab, hcd, ← Nat.mul_mod]

/-- Congruence modulo `m` is preserved by natural-number exponentiation. -/
theorem modCongr_pow {m a b : Nat} (hab : modCongr m a b) (k : Nat) :
    modCongr m (a ^ k) (b ^ k) := by
  induction k with
  | zero => exact modCongr_refl m 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact modCongr_mul ih hab

/-- If `d ∣ a`, then `d ∣ (a + b)` iff `d ∣ b`. -/
theorem dvd_add_iff_right_of_dvd {d a b : Nat} (ha : d ∣ a) :
    d ∣ (a + b) ↔ d ∣ b :=
  Nat.dvd_add_right ha

/-- `Nat.gcd a b` divides the sum `a + b`. -/
theorem gcd_dvd_add (a b : Nat) : Nat.gcd a b ∣ (a + b) :=
  Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

/-- Closed-form identity: `2 * triSum n = n * (n + 1)`. -/
theorem two_mul_triSum (n : Nat) : 2 * triSum n = n * (n + 1) := by
  unfold triSum
  have heven : 2 ∣ n * (n + 1) := by
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0 | h1
    · have hn : 2 * (n / 2) = n := by omega
      exact ⟨(n / 2) * (n + 1), by rw [← Nat.mul_assoc, hn]⟩
    · have hn : 2 * ((n + 1) / 2) = n + 1 := by omega
      exact ⟨n * ((n + 1) / 2), by rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc, hn]⟩
  exact Nat.mul_div_cancel' heven

/-- Recurrence identity: `triSum (n + 1) = triSum n + (n + 1)`. -/
theorem triSum_succ (n : Nat) : triSum (n + 1) = triSum n + (n + 1) := by
  have h1 := two_mul_triSum (n + 1)
  have h2 := two_mul_triSum n
  grind

end AprenderLean.Core.Discrete
