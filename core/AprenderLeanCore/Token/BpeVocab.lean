/-!
# AprenderLean.Core.Token.BpeVocab
Zero-Mathlib formalization of byte-level BPE vocabulary partitioning and
single-step pair-merge invariants (`PV-TOK-001`):
- 3-way disjoint token-ID partition: byte `[0, 256)`, merge `[256, 256 + mergeCount)`,
  and special `[256 + mergeCount, vocabSize)` tokens,
- single-step greedy merge `applyMerge` length monotonicity, strict length decrease
  (termination measure), fixed-point soundness, symbol provenance, non-emptiness,
  and valid-ID upper-bound preservation.
-/

namespace AprenderLean.Core.Token

/-- Fixed number of base byte tokens (all 8-bit values `0..255`). -/
def baseBytes : Nat := 256

/-- Specification of a byte-level BPE vocabulary with `baseBytes = 256` base byte
    tokens, `mergeCount` learned merge tokens, and `specialCount` special tokens. -/
structure VocabSpec where
  mergeCount : Nat
  specialCount : Nat
  deriving Repr, DecidableEq

/-- Total vocabulary size: `baseBytes + mergeCount + specialCount`. -/
def VocabSpec.vocabSize (v : VocabSpec) : Nat :=
  baseBytes + v.mergeCount + v.specialCount

/-- Token ID `id` lies in the base byte region `[0, 256)`. -/
def isByteToken (id : Nat) : Prop :=
  id < baseBytes

/-- Token ID `id` lies in the BPE merge region `[256, 256 + mergeCount)`. -/
def isMergeToken (v : VocabSpec) (id : Nat) : Prop :=
  baseBytes ≤ id ∧ id < baseBytes + v.mergeCount

/-- Token ID `id` lies in the special-token region `[256 + mergeCount, vocabSize)`. -/
def isSpecialToken (v : VocabSpec) (id : Nat) : Prop :=
  baseBytes + v.mergeCount ≤ id ∧ id < v.vocabSize

/-- Token ID `id` is a valid vocabulary index (`id < v.vocabSize`). -/
def isValidToken (v : VocabSpec) (id : Nat) : Prop :=
  id < v.vocabSize

/-- Single left-to-right greedy BPE merge pass replacing every non-overlapping
    adjacent occurrence of `(a, b)` with `merged`. -/
def applyMerge (a b merged : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x = a ∧ y = b then
      merged :: applyMerge a b merged rest
    else
      x :: applyMerge a b merged (y :: rest)

/-- Propositional predicate asserting that adjacent pair `(a, b)` occurs in `xs`. -/
def hasAdjacentPair (a b : Nat) : List Nat → Prop
  | [] => False
  | [_] => False
  | x :: y :: rest => (x = a ∧ y = b) ∨ hasAdjacentPair a b (y :: rest)

/-- Every BPE vocabulary contains at least the `256` base byte tokens. -/
theorem vocabSize_ge_baseBytes (v : VocabSpec) : baseBytes ≤ v.vocabSize := by
  unfold VocabSpec.vocabSize
  omega

/-- Byte tokens `[0, 256)` and merge tokens `[256, 256 + mergeCount)` are disjoint. -/
theorem byte_merge_disjoint (v : VocabSpec) {id : Nat}
    (hb : isByteToken id) : ¬ isMergeToken v id := by
  unfold isByteToken isMergeToken at *
  omega

/-- Byte tokens `[0, 256)` and special tokens `[256 + mergeCount, vocabSize)` are disjoint. -/
theorem byte_special_disjoint (v : VocabSpec) {id : Nat}
    (hb : isByteToken id) : ¬ isSpecialToken v id := by
  unfold isByteToken isSpecialToken at *
  omega

/-- Merge tokens and special tokens are disjoint. -/
theorem merge_special_disjoint (v : VocabSpec) {id : Nat}
    (hm : isMergeToken v id) : ¬ isSpecialToken v id := by
  unfold isMergeToken isSpecialToken at *
  omega

/-- Exact 3-way partition: a token ID is valid (`< vocabSize`) iff it is a byte token,
    a merge token, or a special token. -/
theorem validToken_iff_partition (v : VocabSpec) (id : Nat) :
    isValidToken v id ↔ isByteToken id ∨ isMergeToken v id ∨ isSpecialToken v id := by
  unfold isValidToken isByteToken isMergeToken isSpecialToken VocabSpec.vocabSize
  omega

/-- Single-step BPE merge never increases the token sequence length. -/
theorem applyMerge_length_le (a b merged : Nat) :
    ∀ xs : List Nat, (applyMerge a b merged xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 1
  | x :: y :: rest => by
    unfold applyMerge
    split
    · have ih := applyMerge_length_le a b merged rest
      simp only [List.length_cons]
      omega
    · have ih := applyMerge_length_le a b merged (y :: rest)
      simp only [List.length_cons] at ih ⊢
      omega

/-- Termination measure: whenever adjacent pair `(a, b)` occurs in `xs`,
    `applyMerge a b merged xs` strictly decreases the sequence length. -/
theorem applyMerge_length_lt_of_hasAdjacentPair (a b merged : Nat) :
    ∀ xs : List Nat, hasAdjacentPair a b xs → (applyMerge a b merged xs).length < xs.length
  | [], h => False.elim h
  | [_], h => False.elim h
  | x :: y :: rest, h => by
    unfold applyMerge
    split
    · have hle := applyMerge_length_le a b merged rest
      simp only [List.length_cons]
      omega
    · rename_i hne
      unfold hasAdjacentPair at h
      rcases h with hhead | htail
      · exact False.elim (hne hhead)
      · have ih := applyMerge_length_lt_of_hasAdjacentPair a b merged (y :: rest) htail
        simp only [List.length_cons] at ih ⊢
        omega

/-- Fixed-point soundness: if `(a, b)` does not occur adjacently in `xs`,
    `applyMerge` leaves `xs` unchanged. -/
theorem applyMerge_eq_self_of_not_hasAdjacentPair (a b merged : Nat) :
    ∀ xs : List Nat, ¬ hasAdjacentPair a b xs → applyMerge a b merged xs = xs
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, h => by
    unfold hasAdjacentPair at h
    have hhead : ¬ (x = a ∧ y = b) := fun hh => h (Or.inl hh)
    have htail : ¬ hasAdjacentPair a b (y :: rest) := fun ht => h (Or.inr ht)
    unfold applyMerge
    split
    · rename_i hh
      exact False.elim (hhead hh)
    · rw [applyMerge_eq_self_of_not_hasAdjacentPair a b merged (y :: rest) htail]

/-- Exact characterization of strict length decrease under a single BPE merge pass. -/
theorem applyMerge_length_lt_iff (a b merged : Nat) (xs : List Nat) :
    (applyMerge a b merged xs).length < xs.length ↔ hasAdjacentPair a b xs := by
  constructor
  · intro hlt
    by_cases h : hasAdjacentPair a b xs
    · exact h
    · rw [applyMerge_eq_self_of_not_hasAdjacentPair a b merged xs h] at hlt
      exact False.elim (Nat.lt_irrefl _ hlt)
  · exact applyMerge_length_lt_of_hasAdjacentPair a b merged xs

/-- Symbol provenance: every token in `applyMerge a b merged xs` is either the
    newly merged token `merged` or an existing token from `xs`. -/
theorem applyMerge_mem_or_eq (a b merged : Nat) :
    ∀ (xs : List Nat) {y : Nat}, y ∈ applyMerge a b merged xs → y = merged ∨ y ∈ xs
  | [], _, hy => by
    simp [applyMerge] at hy
  | [x], _, hy => by
    simp [applyMerge] at hy
    exact Or.inr (by simp [hy])
  | x :: y :: rest, z, hz => by
    unfold applyMerge at hz
    split at hz
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hrest
      · exact Or.inl rfl
      · rcases applyMerge_mem_or_eq a b merged rest hrest with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x (List.mem_cons_of_mem y hmem))
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hrest
      · exact Or.inr (List.mem_cons_self)
      · rcases applyMerge_mem_or_eq a b merged (y :: rest) hrest with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hmem)

/-- Vocabulary upper-bound preservation: if `merged < v.vocabSize` and every token in `xs`
    is `< v.vocabSize`, then every token produced by `applyMerge` remains `< v.vocabSize`. -/
theorem applyMerge_preserves_valid (v : VocabSpec) {a b merged : Nat}
    (hm : isValidToken v merged) (xs : List Nat) (hxs : ∀ x ∈ xs, isValidToken v x) :
    ∀ y ∈ applyMerge a b merged xs, isValidToken v y := by
  intro y hy
  rcases applyMerge_mem_or_eq a b merged xs hy with rfl | hmem
  · exact hm
  · exact hxs y hmem

/-- Non-emptiness preservation: merging a non-empty token sequence never yields `[]`. -/
theorem applyMerge_nonempty_of_nonempty (a b merged : Nat) :
    ∀ {xs : List Nat}, xs ≠ [] → applyMerge a b merged xs ≠ []
  | [], hne => False.elim (hne rfl)
  | [_], _ => by simp [applyMerge]
  | _ :: _ :: _, _ => by
    unfold applyMerge
    split <;> simp

end AprenderLean.Core.Token
