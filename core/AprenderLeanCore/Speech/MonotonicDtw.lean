set_option autoImplicit false

/-!
# Exact Integer-Cost Monotonic DTW Alignment (`whisper-align-dtw-v1`)

Formalizes the pure dynamic programming recurrence used by `whisper.apr`
forced alignment (`src/timestamps/alignment/dtw.rs`, `#236` and `#176`):
- `prefixMin_le` and `prefixArgmin_achieves`: prefix minimum correctness.
- `prefixArgmin_earliest`: earliest-frame deterministic tie-breaking.
- `dp_le_pathCost`: DP table lower-bounds every monotonic path.
- `backtrack_monotonic`, `backtrack_le_end`, `backtrack_cost`: backtracked path
  is monotonic, bounded, and achieves the exact DP cost.
- `optimalPath_global_min`: global optimality over all bounded monotonic paths.
- `clampedStart_bound` and `clampedStart_strict_mono`: non-overlapping strictly
  positive token frame spans whenever `nTokens ≤ nFrames`.
-/

namespace AprenderLean.Core.Speech

private theorem int_min_le_left (a b : Int) : min a b ≤ a := by
  omega

private theorem int_min_le_right (a b : Int) : min a b ≤ b := by
  omega

private theorem int_min_eq_left {a b : Int} (h : a ≤ b) : min a b = a := by
  omega

private theorem int_min_eq_right {a b : Int} (h : b ≤ a) : min a b = b := by
  omega

/-- Running minimum of `g` on `{0, ..., f}`. -/
def prefixMin (g : Nat → Int) : Nat → Int
  | 0 => g 0
  | f + 1 => min (prefixMin g f) (g (f + 1))

/-- Earliest index in `{0, ..., f}` achieving `prefixMin g f`. -/
def prefixArgmin (g : Nat → Int) : Nat → Nat
  | 0 => 0
  | f + 1 =>
    if g (f + 1) < prefixMin g f then f + 1 else prefixArgmin g f

theorem prefixMin_le (g : Nat → Int) : ∀ f k, k ≤ f → prefixMin g f ≤ g k
  | 0, k, hk => by
    have h0 : k = 0 := by omega
    subst h0
    exact Int.le_refl _
  | f + 1, k, hk => by
    by_cases h : k = f + 1
    · subst h
      exact int_min_le_right _ _
    · have hkf : k ≤ f := by omega
      exact Int.le_trans (int_min_le_left _ _) (prefixMin_le g f k hkf)

theorem prefixArgmin_le (g : Nat → Int) : ∀ f, prefixArgmin g f ≤ f
  | 0 => Nat.le_refl 0
  | f + 1 => by
    simp only [prefixArgmin]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (prefixArgmin_le g f) (Nat.le_succ f)

theorem prefixArgmin_achieves (g : Nat → Int) :
    ∀ f, g (prefixArgmin g f) = prefixMin g f
  | 0 => rfl
  | f + 1 => by
    simp only [prefixArgmin, prefixMin]
    split
    · rename_i hlt
      exact (int_min_eq_right (by omega)).symm
    · rename_i hnot
      rw [prefixArgmin_achieves g f]
      exact (int_min_eq_left (by omega)).symm

/-- Earliest-frame tie-breaking: every strictly earlier frame has strictly larger cost. -/
theorem prefixArgmin_earliest (g : Nat → Int) :
    ∀ f k, k < prefixArgmin g f → prefixMin g f < g k
  | 0, _, hk => by
    simp only [prefixArgmin] at hk
    omega
  | f + 1, k, hk => by
    simp only [prefixArgmin] at hk
    simp only [prefixMin]
    split at hk
    · rename_i hlt
      have hkf : k ≤ f := by omega
      have hle := prefixMin_le g f k hkf
      rw [int_min_eq_right (by omega)]
      omega
    · rename_i hnot
      rw [int_min_eq_left (by omega)]
      exact prefixArgmin_earliest g f k hk

/-- Integer-cost monotonic DTW table: `dp C t f` is minimum cost for tokens `0..t` ending at `f`. -/
def dp (C : Nat → Nat → Int) : Nat → Nat → Int
  | 0, f => C 0 f
  | t + 1, f => prefixMin (dp C t) f + C (t + 1) f

/-- Exact integer cost of path `p` over tokens `0..T`. -/
def pathCost (C : Nat → Nat → Int) (p : Nat → Nat) : Nat → Int
  | 0 => C 0 (p 0)
  | t + 1 => pathCost C p t + C (t + 1) (p (t + 1))

/-- Non-decreasing frame indices on `{0, ..., T}`. -/
def MonotonicUpTo (p : Nat → Nat) (T : Nat) : Prop :=
  ∀ t, t < T → p t ≤ p (t + 1)

theorem pathCost_congr (C : Nat → Nat → Int) (p q : Nat → Nat) :
    ∀ T, (∀ t, t ≤ T → p t = q t) → pathCost C p T = pathCost C q T
  | 0, h => by
    simp only [pathCost, h 0 (Nat.le_refl 0)]
  | T + 1, h => by
    simp only [pathCost]
    rw [pathCost_congr C p q T (fun t ht => h t (Nat.le_succ_of_le ht))]
    rw [h (T + 1) (Nat.le_refl _)]

/-- DP lower bound: every monotonic path ending at `p T` has cost at least `dp C T (p T)`. -/
theorem dp_le_pathCost (C : Nat → Nat → Int) (p : Nat → Nat) :
    ∀ T, MonotonicUpTo p T → dp C T (p T) ≤ pathCost C p T
  | 0, _ => Int.le_refl _
  | T + 1, hmono => by
    have hmonoT : MonotonicUpTo p T := fun t ht => hmono t (Nat.lt_succ_of_lt ht)
    have hstep : p T ≤ p (T + 1) := hmono T (Nat.lt_succ_self T)
    have h1 := prefixMin_le (dp C T) (p (T + 1)) (p T) hstep
    have h2 := dp_le_pathCost C p T hmonoT
    simp only [dp, pathCost]
    omega

/-- Backtracked monotonic path for tokens `0..T` ending at frame `endF`. -/
def backtrack (C : Nat → Nat → Int) : Nat → Nat → Nat → Nat
  | 0, endF, _ => endF
  | T + 1, endF, t =>
    if t ≤ T then backtrack C T (prefixArgmin (dp C T) endF) t else endF

theorem backtrack_end (C : Nat → Nat → Int) :
    ∀ T endF, backtrack C T endF T = endF
  | 0, _ => rfl
  | T + 1, endF => by
    simp only [backtrack]
    have hnot : ¬(T + 1 ≤ T) := by omega
    simp [hnot]

theorem backtrack_le_end (C : Nat → Nat → Int) :
    ∀ T endF t, t ≤ T → backtrack C T endF t ≤ endF
  | 0, endF, _, _ => Nat.le_refl endF
  | T + 1, endF, t, _ => by
    simp only [backtrack]
    split
    · rename_i hle
      exact Nat.le_trans
        (backtrack_le_end C T (prefixArgmin (dp C T) endF) t hle)
        (prefixArgmin_le (dp C T) endF)
    · exact Nat.le_refl endF

theorem backtrack_monotonic (C : Nat → Nat → Int) :
    ∀ T endF, MonotonicUpTo (backtrack C T endF) T
  | 0, _, _, ht => by omega
  | T + 1, endF, t, ht => by
    have hle : t ≤ T := by omega
    simp only [backtrack, hle, ↓reduceIte]
    split
    · rename_i hle2
      have hlt : t < T := by omega
      exact backtrack_monotonic C T (prefixArgmin (dp C T) endF) t hlt
    · exact Nat.le_trans
        (backtrack_le_end C T (prefixArgmin (dp C T) endF) t hle)
        (prefixArgmin_le (dp C T) endF)

theorem backtrack_cost (C : Nat → Nat → Int) :
    ∀ T endF, pathCost C (backtrack C T endF) T = dp C T endF
  | 0, _ => rfl
  | T + 1, endF => by
    simp only [pathCost, dp]
    rw [backtrack_end]
    have hcongr :
        pathCost C (backtrack C (T + 1) endF) T =
        pathCost C (backtrack C T (prefixArgmin (dp C T) endF)) T :=
      pathCost_congr C _ _ T (fun t ht => by simp only [backtrack, ht, ↓reduceIte])
    rw [hcongr, backtrack_cost C T (prefixArgmin (dp C T) endF), prefixArgmin_achieves (dp C T) endF]

/-- Optimal terminal frame in `{0, ..., lastF}` for `T + 1` tokens (`lastF + 1` frames). -/
def optimalEnd (C : Nat → Nat → Int) (T lastF : Nat) : Nat :=
  prefixArgmin (dp C T) lastF

/-- Globally optimal monotonic path over `{0, ..., lastF}` for tokens `0..T`. -/
def optimalPath (C : Nat → Nat → Int) (T lastF : Nat) : Nat → Nat :=
  backtrack C T (optimalEnd C T lastF)

theorem optimalPath_monotonic (C : Nat → Nat → Int) (T lastF : Nat) :
    MonotonicUpTo (optimalPath C T lastF) T :=
  backtrack_monotonic C T (optimalEnd C T lastF)

theorem optimalPath_bounded (C : Nat → Nat → Int) (T lastF t : Nat) (ht : t ≤ T) :
    optimalPath C T lastF t ≤ lastF :=
  Nat.le_trans
    (backtrack_le_end C T (optimalEnd C T lastF) t ht)
    (prefixArgmin_le (dp C T) lastF)

/-- Global optimality: `optimalPath` achieves minimum integer cost over all monotonic paths in `{0..lastF}`. -/
theorem optimalPath_global_min (C : Nat → Nat → Int) (T lastF : Nat) (p : Nat → Nat)
    (hmono : MonotonicUpTo p T) (hbound : p T ≤ lastF) :
    pathCost C (optimalPath C T lastF) T ≤ pathCost C p T := by
  unfold optimalPath optimalEnd
  rw [backtrack_cost, prefixArgmin_achieves (dp C T) lastF]
  exact Int.le_trans (prefixMin_le (dp C T) lastF (p T) hbound) (dp_le_pathCost C p T hmono)

/-- Clamping helper matching `p.max(min_start).min(max_start)` in `dtw_token_spans`. -/
def clampNat (x lo hi : Nat) : Nat :=
  let y := if x ≤ lo then lo else x
  if hi ≤ y then hi else y

theorem clampNat_le_hi (x lo hi : Nat) : clampNat x lo hi ≤ hi := by
  unfold clampNat
  dsimp only
  split <;> split <;> omega

theorem lo_le_clampNat (x lo hi : Nat) (h : lo ≤ hi) : lo ≤ clampNat x lo hi := by
  unfold clampNat
  dsimp only
  split <;> split <;> omega

/-- Clamped token start frames for `nTokens ≤ nFrames`. -/
def clampedStart (p : Nat → Nat) (nTokens nFrames : Nat) : Nat → Nat
  | 0 => clampNat (p 0) 0 (nFrames - nTokens)
  | i + 1 =>
    clampNat (p (i + 1)) (clampedStart p nTokens nFrames i + 1) (nFrames - (nTokens - (i + 1)))

theorem clampedStart_bound (p : Nat → Nat) (nTokens nFrames : Nat) :
    ∀ i, i < nTokens → nTokens ≤ nFrames →
      clampedStart p nTokens nFrames i ≤ nFrames - (nTokens - i)
  | 0, _, _ => by
    simp only [clampedStart, Nat.sub_zero]
    exact clampNat_le_hi _ _ _
  | i + 1, _, _ => by
    simp only [clampedStart]
    exact clampNat_le_hi _ _ _

/-- Strictly increasing token start frames guarantee non-empty, non-overlapping spans. -/
theorem clampedStart_strict_mono (p : Nat → Nat) (nTokens nFrames i : Nat)
    (hi : i + 1 < nTokens) (hle : nTokens ≤ nFrames) :
    clampedStart p nTokens nFrames i < clampedStart p nTokens nFrames (i + 1) := by
  have hb := clampedStart_bound p nTokens nFrames i (by omega) hle
  have hlo : clampedStart p nTokens nFrames i + 1 ≤ nFrames - (nTokens - (i + 1)) := by omega
  have hcl :=
    lo_le_clampNat (p (i + 1)) (clampedStart p nTokens nFrames i + 1) (nFrames - (nTokens - (i + 1)))
      hlo
  simp only [clampedStart]
  omega

end AprenderLean.Core.Speech
