/-!
# AprenderLean.Core.Config.Budget
Zero-Mathlib basis-point mixture conservation (`sum = 10000`), alignment-to-N,
WSD learning-rate schedule bounds, and repository diet budgets (`PV-RUCHY-ML-001/002`).
-/

namespace AprenderLean.Core.Config

/-- Sum of basis-point weights in a mixture configuration. -/
def bpsSum : List Nat → Nat
  | [] => 0
  | w :: ws => w + bpsSum ws

/-- A valid data mixture has basis-point weights summing to exactly `10000` (100%). -/
def ValidMixture (ws : List Nat) : Prop :=
  bpsSum ws = 10000

/-- Round `n` up to the next multiple of alignment `a` (returns `n` when `a = 0`). -/
def alignUp (n a : Nat) : Nat :=
  if a = 0 then n else ((n + a - 1) / a) * a

/-- Warmup-Stable-Decay (WSD) schedule value in basis points, clamped to `[0, maxBps]`. -/
def wsdLrBps (maxBps warmupSteps stableEnd totalSteps step : Nat) : Nat :=
  if step < warmupSteps then
    if warmupSteps = 0 then 0 else min maxBps (maxBps * step / warmupSteps)
  else if step < stableEnd then
    maxBps
  else if step < totalSteps then
    if totalSteps ≤ stableEnd then 0
    else min maxBps (maxBps * (totalSteps - step) / (totalSteps - stableEnd))
  else
    0

/-- Repository diet budget invariant: LOC and dependency count stay within caps. -/
def WithinDiet (loc deps maxLoc maxDeps : Nat) : Prop :=
  loc ≤ maxLoc ∧ deps ≤ maxDeps

/-- Basis-point sums are additive over list concatenation. -/
theorem bpsSum_append (xs ys : List Nat) : bpsSum (xs ++ ys) = bpsSum xs + bpsSum ys := by
  induction xs with
  | nil => simp [bpsSum]
  | cons x xs ih => simp [bpsSum, ih, Nat.add_assoc]

/-- Two complementary sub-mixtures summing to `10000` form a valid mixture. -/
theorem validMixture_of_append {xs ys : List Nat} (h : bpsSum xs + bpsSum ys = 10000) :
    ValidMixture (xs ++ ys) := by
  unfold ValidMixture
  rw [bpsSum_append, h]

/-- `alignUp n a` is always at least `n` for any positive alignment `a`. -/
theorem alignUp_ge {n a : Nat} (ha : 0 < a) : n ≤ alignUp n a := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  have hmod := Nat.div_add_mod (n + a - 1) a
  have hlt : (n + a - 1) % a < a := Nat.mod_lt _ ha
  have hcomm : ((n + a - 1) / a) * a = a * ((n + a - 1) / a) := Nat.mul_comm _ _
  omega

/-- `alignUp n a` is divisible by `a` for any positive alignment `a`. -/
theorem alignUp_dvd {n a : Nat} (ha : 0 < a) : a ∣ alignUp n a := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  exact ⟨(n + a - 1) / a, Nat.mul_comm _ _⟩

/-- `alignUp n a` overshoots `n` by strictly less than `a`. -/
theorem alignUp_lt_add {n a : Nat} (ha : 0 < a) : alignUp n a < n + a := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  have hle : ((n + a - 1) / a) * a ≤ n + a - 1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (n + a - 1) a
  omega

/-- The WSD schedule never exceeds `maxBps` at any training step. -/
theorem wsdLrBps_le_max (maxBps warmupSteps stableEnd totalSteps step : Nat) :
    wsdLrBps maxBps warmupSteps stableEnd totalSteps step ≤ maxBps := by
  unfold wsdLrBps
  split
  · split
    · exact Nat.zero_le _
    · exact Nat.min_le_left _ _
  · split
    · exact Nat.le_refl _
    · split
      · split
        · exact Nat.zero_le _
        · exact Nat.min_le_left _ _
      · exact Nat.zero_le _

/-- Tighter LOC and dependency counts preserve the repository diet invariant. -/
theorem withinDiet_mono {loc loc' deps deps' maxLoc maxDeps : Nat}
    (h : WithinDiet loc deps maxLoc maxDeps) (hloc : loc' ≤ loc) (hdeps : deps' ≤ deps) :
    WithinDiet loc' deps' maxLoc maxDeps :=
  ⟨Nat.le_trans hloc h.1, Nat.le_trans hdeps h.2⟩

end AprenderLean.Core.Config
