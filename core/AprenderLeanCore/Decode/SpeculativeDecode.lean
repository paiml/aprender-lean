/-!
# AprenderLean.Core.Decode.SpeculativeDecode
Zero-Mathlib formal verification of greedy speculative decoding (`PV-SPEC-001`):
longest matching draft/target prefix length, strict per-step forward progress,
KV-cache rollback length exactness, and greedy-decoding prefix equivalence.
-/

namespace AprenderLean.Core.Decode

/-- Length of the longest matching token prefix between `draft` and `target`. -/
def acceptedPrefixLen : List Nat → List Nat → Nat
  | d :: ds, t :: ts => if d = t then 1 + acceptedPrefixLen ds ts else 0
  | _, _ => 0

/-- Tokens emitted in a single speculative step: all accepted draft tokens
plus one target bonus/correction token. -/
def emittedTokens (draft target : List Nat) : Nat :=
  acceptedPrefixLen draft target + 1

/-- Rolled-back KV-cache length after verifying `draft` against `target` from
pre-step length `baseLen`, retaining accepted draft entries plus the bonus token. -/
def kvLenAfter (baseLen : Nat) (draft target : List Nat) : Nat :=
  baseLen + acceptedPrefixLen draft target + 1

/-- Number of speculative draft KV-cache entries rolled back after verification. -/
def kvRollbackCount (draft target : List Nat) : Nat :=
  draft.length - acceptedPrefixLen draft target

/-- Accepted token prefix emitted from `draft` before appending the target bonus token. -/
def emittedPrefix (draft target : List Nat) : List Nat :=
  draft.take (acceptedPrefixLen draft target)

/-- Accepted prefix length never exceeds the draft length. -/
theorem acceptedPrefixLen_le_draft (draft target : List Nat) :
    acceptedPrefixLen draft target ≤ draft.length := by
  induction draft generalizing target with
  | nil =>
    simp [acceptedPrefixLen]
  | cons d ds ih =>
    cases target with
    | nil =>
      simp [acceptedPrefixLen]
    | cons t ts =>
      simp only [acceptedPrefixLen, List.length_cons]
      split
      · have h := ih ts
        omega
      · omega

/-- Accepted prefix length never exceeds the target length. -/
theorem acceptedPrefixLen_le_target (draft target : List Nat) :
    acceptedPrefixLen draft target ≤ target.length := by
  induction draft generalizing target with
  | nil =>
    simp [acceptedPrefixLen]
  | cons d ds ih =>
    cases target with
    | nil =>
      simp [acceptedPrefixLen]
    | cons t ts =>
      simp only [acceptedPrefixLen, List.length_cons]
      split
      · have h := ih ts
        omega
      · omega

/-- When `draft` equals `target`, every draft token is accepted. -/
theorem acceptedPrefixLen_eq_of_eq {draft target : List Nat} (h : draft = target) :
    acceptedPrefixLen draft target = draft.length := by
  subst h
  induction draft with
  | nil =>
    simp [acceptedPrefixLen]
  | cons d ds ih =>
    simp [acceptedPrefixLen, ih, Nat.add_comm]

/-- Longest matching prefix length is symmetric in `draft` and `target`. -/
theorem acceptedPrefixLen_symm (draft target : List Nat) :
    acceptedPrefixLen draft target = acceptedPrefixLen target draft := by
  induction draft generalizing target with
  | nil =>
    cases target <;> simp [acceptedPrefixLen]
  | cons d ds ih =>
    cases target with
    | nil =>
      simp [acceptedPrefixLen]
    | cons t ts =>
      simp only [acceptedPrefixLen]
      by_cases hdt : d = t
      · subst hdt
        simp [ih ts]
      · have htd : t ≠ d := fun h => hdt h.symm
        simp [hdt, htd]

/-- Every speculative decoding step guarantees strict forward progress of at least 1 token. -/
theorem one_le_emittedTokens (draft target : List Nat) :
    1 ≤ emittedTokens draft target := by
  unfold emittedTokens
  omega

/-- A speculative step emits at most `draft.length + 1` tokens. -/
theorem emittedTokens_le_draft_succ (draft target : List Nat) :
    emittedTokens draft target ≤ draft.length + 1 := by
  unfold emittedTokens
  have h := acceptedPrefixLen_le_draft draft target
  omega

/-- After rollback and bonus-token commit, KV-cache length strictly exceeds `baseLen`. -/
theorem kvLenAfter_gt_base (baseLen : Nat) (draft target : List Nat) :
    baseLen < kvLenAfter baseLen draft target := by
  unfold kvLenAfter
  omega

/-- After rollback and bonus-token commit, KV-cache length never exceeds
`baseLen + draft.length + 1`. -/
theorem kvLenAfter_le_max (baseLen : Nat) (draft target : List Nat) :
    kvLenAfter baseLen draft target ≤ baseLen + draft.length + 1 := by
  unfold kvLenAfter
  have h := acceptedPrefixLen_le_draft draft target
  omega

/-- Exact KV-cache length conservation: post-step length equals `baseLen + emittedTokens`. -/
theorem kvLenAfter_eq_base_add_emitted (baseLen : Nat) (draft target : List Nat) :
    kvLenAfter baseLen draft target = baseLen + emittedTokens draft target := by
  unfold kvLenAfter emittedTokens
  omega

/-- Accepted draft entries plus rolled-back draft entries partition `draft.length` exactly. -/
theorem accepted_add_rollback_eq_draft (draft target : List Nat) :
    acceptedPrefixLen draft target + kvRollbackCount draft target = draft.length := by
  unfold kvRollbackCount
  have h := acceptedPrefixLen_le_draft draft target
  omega

/-- Greedy-decoding equivalence: the emitted accepted prefix of `draft` is
token-for-token identical to `target.take (acceptedPrefixLen draft target)`. -/
theorem emittedPrefix_eq_target_take (draft target : List Nat) :
    emittedPrefix draft target = target.take (acceptedPrefixLen draft target) := by
  unfold emittedPrefix
  induction draft generalizing target with
  | nil =>
    simp [acceptedPrefixLen]
  | cons d ds ih =>
    cases target with
    | nil =>
      simp [acceptedPrefixLen]
    | cons t ts =>
      simp only [acceptedPrefixLen]
      split
      · rename_i hdt
        subst hdt
        rw [Nat.add_comm 1, List.take_succ_cons, List.take_succ_cons, ih ts]
      · simp

/-- Maximality of `acceptedPrefixLen`: whenever `draft` and `target` agree on their
first `k` positions (`k ≤ draft.length`, `k ≤ target.length`), at least `k` tokens
are accepted. -/
theorem le_acceptedPrefixLen_of_take_eq {k : Nat} {draft target : List Nat}
    (hd : k ≤ draft.length) (ht : k ≤ target.length)
    (heq : draft.take k = target.take k) :
    k ≤ acceptedPrefixLen draft target := by
  induction k generalizing draft target with
  | zero =>
    omega
  | succ k ih =>
    cases draft with
    | nil =>
      simp at hd
    | cons d ds =>
      cases target with
      | nil =>
        simp at ht
      | cons t ts =>
        simp only [List.take_succ_cons, List.cons.injEq] at heq
        rcases heq with ⟨hdt, htail⟩
        simp only [List.length_cons] at hd ht
        simp only [acceptedPrefixLen, hdt, ↓reduceIte]
        have hk := ih (by omega) (by omega) htail
        omega

end AprenderLean.Core.Decode
