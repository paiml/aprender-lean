/-!
# AprenderLean.Core.Batch.ContinuousBatch
Zero-Mathlib continuous batching scheduler invariants (`PV-BATCH-001`):
admission control over sequence and token-step budgets, token conservation,
budget-tightening monotonicity, decode sequence-length bounds with strict
progress until `maxSeqLen`, and finished-sequence eviction bounds.
-/

namespace AprenderLean.Core.Batch

/-- Continuous batching scheduler budget with positive batch and token-step limits. -/
structure BatchBudget where
  maxBatch : Nat
  maxTokensPerStep : Nat
  maxSeqLen : Nat
  hBatchPos : 0 < maxBatch
  hTokPos : 0 < maxTokensPerStep

/-- Per-step execution plan partitioning prefill and decode sequences and tokens. -/
structure StepPlan where
  prefillSeqs : Nat
  decodeSeqs : Nat
  prefillTokens : Nat
  decodeTokens : Nat

/-- Total sequences scheduled in a step (`prefillSeqs + decodeSeqs`). -/
def totalSeqs (p : StepPlan) : Nat :=
  p.prefillSeqs + p.decodeSeqs

/-- Total tokens scheduled in a step (`prefillTokens + decodeTokens`). -/
def totalTokens (p : StepPlan) : Nat :=
  p.prefillTokens + p.decodeTokens

/-- Remaining token headroom in a step after scheduling `p`. -/
def remainingTokens (b : BatchBudget) (p : StepPlan) : Nat :=
  b.maxTokensPerStep - totalTokens p

/-- Admission control gate: sequences within `maxBatch` and tokens within `maxTokensPerStep`. -/
def canAdmit (b : BatchBudget) (p : StepPlan) : Bool :=
  decide (totalSeqs p ≤ b.maxBatch ∧ totalTokens p ≤ b.maxTokensPerStep)

/-- Add a single incoming prefill request with `promptTokens` to a step plan. -/
def admitRequest (p : StepPlan) (promptTokens : Nat) : StepPlan :=
  { p with
    prefillSeqs := p.prefillSeqs + 1
    prefillTokens := p.prefillTokens + promptTokens }

/-- Advance a decoding sequence length by one token, saturating at `maxSeqLen`. -/
def advanceDecodeLen (b : BatchBudget) (seqLen : Nat) : Nat :=
  if seqLen < b.maxSeqLen then seqLen + 1 else b.maxSeqLen

/-- A sequence is finished once EOS is emitted or `seqLen` reaches `maxSeqLen`. -/
def isFinished (b : BatchBudget) (seqLen : Nat) (eos : Bool) : Bool :=
  eos || decide (b.maxSeqLen ≤ seqLen)

/-- Evict `finishedSeqs` completed sequences from `activeSeqs`. -/
def evictFinished (activeSeqs finishedSeqs : Nat) : Nat :=
  activeSeqs - finishedSeqs

/-- Admission gate succeeds if and only if both sequence and token budgets hold. -/
theorem canAdmit_iff (b : BatchBudget) (p : StepPlan) :
    canAdmit b p = true ↔ totalSeqs p ≤ b.maxBatch ∧ totalTokens p ≤ b.maxTokensPerStep := by
  unfold canAdmit
  exact decide_eq_true_iff

/-- Any admitted step plan keeps `prefillSeqs + decodeSeqs ≤ maxBatch`. -/
theorem canAdmit_seqs_le_maxBatch (b : BatchBudget) (p : StepPlan)
    (h : canAdmit b p = true) :
    p.prefillSeqs + p.decodeSeqs ≤ b.maxBatch :=
  ((canAdmit_iff b p).mp h).1

/-- Any admitted step plan keeps `prefillTokens + decodeTokens ≤ maxTokensPerStep`. -/
theorem canAdmit_tokens_le_maxTokens (b : BatchBudget) (p : StepPlan)
    (h : canAdmit b p = true) :
    p.prefillTokens + p.decodeTokens ≤ b.maxTokensPerStep :=
  ((canAdmit_iff b p).mp h).2

/-- Token conservation: scheduled prefill + decode + remaining headroom equals `maxTokensPerStep`. -/
theorem token_budget_conservation (b : BatchBudget) (p : StepPlan)
    (h : canAdmit b p = true) :
    p.prefillTokens + p.decodeTokens + remainingTokens b p = b.maxTokensPerStep := by
  have hTok : totalTokens p ≤ b.maxTokensPerStep := ((canAdmit_iff b p).mp h).2
  unfold remainingTokens totalTokens at *
  omega

/-- Budget monotonicity: tightening a budget cannot accept any plan rejected under the looser budget. -/
theorem canAdmit_mono_budget (b₁ b₂ : BatchBudget) (p : StepPlan)
    (hBatch : b₁.maxBatch ≤ b₂.maxBatch)
    (hTok : b₁.maxTokensPerStep ≤ b₂.maxTokensPerStep)
    (hAdmit : canAdmit b₁ p = true) :
    canAdmit b₂ p = true := by
  have h := (canAdmit_iff b₁ p).mp hAdmit
  exact (canAdmit_iff b₂ p).mpr ⟨Nat.le_trans h.1 hBatch, Nat.le_trans h.2 hTok⟩

/-- If admitting a new prefill request fits the budget, the prior step plan also fits. -/
theorem canAdmit_of_admitRequest (b : BatchBudget) (p : StepPlan) (promptTokens : Nat)
    (h : canAdmit b (admitRequest p promptTokens) = true) :
    canAdmit b p = true := by
  have h' := (canAdmit_iff b (admitRequest p promptTokens)).mp h
  dsimp [admitRequest, totalSeqs, totalTokens] at h'
  apply (canAdmit_iff b p).mpr
  dsimp [totalSeqs, totalTokens]
  omega

/-- Positive batch and token-step budgets guarantee a single-token decode step is always admissible. -/
theorem canAdmit_single_decode_liveness (b : BatchBudget) :
    canAdmit b { prefillSeqs := 0, decodeSeqs := 1, prefillTokens := 0, decodeTokens := 1 } = true := by
  apply (canAdmit_iff b _).mpr
  dsimp [totalSeqs, totalTokens]
  have hB : 0 < b.maxBatch := b.hBatchPos
  have hT : 0 < b.maxTokensPerStep := b.hTokPos
  omega

/-- Advancing a sequence length never exceeds `maxSeqLen`. -/
theorem advanceDecodeLen_le_maxSeqLen (b : BatchBudget) (seqLen : Nat) :
    advanceDecodeLen b seqLen ≤ b.maxSeqLen := by
  unfold advanceDecodeLen
  split <;> omega

/-- Below `maxSeqLen`, every decode step makes strict forward progress in sequence length. -/
theorem advanceDecodeLen_strict_progress (b : BatchBudget) (seqLen : Nat)
    (hRem : seqLen < b.maxSeqLen) :
    seqLen < advanceDecodeLen b seqLen := by
  unfold advanceDecodeLen
  simp [hRem]

/-- A sequence is marked finished if and only if EOS is set or `maxSeqLen ≤ seqLen`. -/
theorem isFinished_iff (b : BatchBudget) (seqLen : Nat) (eos : Bool) :
    isFinished b seqLen eos = true ↔ eos = true ∨ b.maxSeqLen ≤ seqLen := by
  unfold isFinished
  rw [Bool.or_eq_true, decide_eq_true_iff]

/-- Evicting at least one completed sequence strictly decreases the active sequence count. -/
theorem evictFinished_lt_of_pos (activeSeqs finishedSeqs : Nat)
    (hPos : 0 < finishedSeqs) (hLe : finishedSeqs ≤ activeSeqs) :
    evictFinished activeSeqs finishedSeqs < activeSeqs := by
  unfold evictFinished
  omega

/-- Evicting finished sequences preserves the `activeSeqs ≤ maxBatch` invariant. -/
theorem evictFinished_preserves_le_maxBatch (b : BatchBudget) (activeSeqs finishedSeqs : Nat)
    (hValid : activeSeqs ≤ b.maxBatch) :
    evictFinished activeSeqs finishedSeqs ≤ b.maxBatch := by
  unfold evictFinished
  omega

end AprenderLean.Core.Batch
