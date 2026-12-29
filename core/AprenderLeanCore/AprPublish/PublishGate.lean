/-!
# AprenderLean.Core.AprPublish.PV001

PV-PUB-001 & PV-PUB-002: Receipt-gated publishing and zero-unmeasured-claims
contracts for `apr publish`. Verifies that an upload is permitted only when
every `pv` contract passes, zero ground-truth tests are skipped, Lean 4
verification passes without escapes, the canonical `.apr` artifact is present,
every published metric is receipt-hashed, Apache-2.0 compliance holds, and no
double-quantization occurred. Zero external dependencies (pure Lean 4).
-/

namespace AprenderLean.Core.AprPublish.PV001

/-- Pre-publish gate inputs collected from local verification receipts. -/
structure PublishCheck where
  failedPvCount : Nat
  skippedGroundTruthCount : Nat
  leanZeroSorry : Bool
  hasCanonicalApr : Bool
  allMetricsHashed : Bool
  apache20Compliant : Bool
  noDoubleQuant : Bool
  deriving DecidableEq, Repr

/-- Verdict returned by the pre-publish Jidoka gate. -/
inductive PublishVerdict where
  | allowUpload
  | haltJidoka
  deriving DecidableEq, Repr

/-- Evaluate all PV-PUB-001 and PV-PUB-002 release gates fail-closed. -/
def evalPublishGate (c : PublishCheck) : PublishVerdict :=
  if decide (c.failedPvCount = 0) &&
     decide (c.skippedGroundTruthCount = 0) &&
     c.leanZeroSorry &&
     c.hasCanonicalApr &&
     c.allMetricsHashed &&
     c.apache20Compliant &&
     c.noDoubleQuant then
    PublishVerdict.allowUpload
  else
    PublishVerdict.haltJidoka

/-- Allowing upload guarantees every pre-publish contract gate is green. -/
theorem allow_implies_all_gates_green (c : PublishCheck)
    (h : evalPublishGate c = PublishVerdict.allowUpload) :
    c.failedPvCount = 0 ∧
    c.skippedGroundTruthCount = 0 ∧
    c.leanZeroSorry = true ∧
    c.hasCanonicalApr = true ∧
    c.allMetricsHashed = true ∧
    c.apache20Compliant = true ∧
    c.noDoubleQuant = true := by
  unfold evalPublishGate at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.1.1.1.1, hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  · cases h

/-- Any failed `pv` contract unconditionally halts upload. -/
theorem failed_pv_blocks_upload (c : PublishCheck) (h : 0 < c.failedPvCount) :
    evalPublishGate c = PublishVerdict.haltJidoka := by
  unfold evalPublishGate
  have hne : c.failedPvCount ≠ 0 := Nat.ne_of_gt h
  simp [hne]

/-- Any skipped ground-truth test unconditionally halts upload. -/
theorem skipped_tests_block_upload (c : PublishCheck) (h : 0 < c.skippedGroundTruthCount) :
    evalPublishGate c = PublishVerdict.haltJidoka := by
  unfold evalPublishGate
  have hne : c.skippedGroundTruthCount ≠ 0 := Nat.ne_of_gt h
  simp [hne]

/-- Any unhashed metric in the release bundle unconditionally halts upload. -/
theorem unhashed_metric_blocks_upload (c : PublishCheck) (h : c.allMetricsHashed = false) :
    evalPublishGate c = PublishVerdict.haltJidoka := by
  unfold evalPublishGate
  simp [h]

end AprenderLean.Core.AprPublish.PV001
