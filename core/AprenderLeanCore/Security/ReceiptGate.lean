/-!
# AprenderLean.Core.Security.ReceiptGate
Zero-Mathlib air-gap, L22 prompt byte conservation, hash pinning, and zero-skip
publish receipt gate combinators (`PV-CODE-001/002/004/005`, `PV-PUB-001/004`).
-/

namespace AprenderLean.Core.Security

/-- Policy inputs checked before approving an air-gapped agent or publish receipt. -/
structure ReceiptPolicy where
  bytesSent : Nat
  bytesConsumed : Nat
  expectedHash : Nat
  actualHash : Nat
  telemetryEnabled : Bool
  failedPvCount : Nat
  skippedTests : Nat
  deriving DecidableEq, Repr

/-- Fail-closed boolean receipt gate combining byte conservation, hash match,
    zero telemetry, zero failed `pv` checks, and zero skipped tests. -/
def receiptApproved (p : ReceiptPolicy) : Bool :=
  decide (p.bytesConsumed = p.bytesSent) &&
  decide (p.actualHash = p.expectedHash) &&
  !p.telemetryEnabled &&
  decide (p.failedPvCount = 0) &&
  decide (p.skippedTests = 0)

/-- An approved receipt guarantees every integrity, air-gap, and verification invariant. -/
theorem approved_implies_full_integrity (p : ReceiptPolicy)
    (h : receiptApproved p = true) :
    p.bytesConsumed = p.bytesSent ∧
    p.actualHash = p.expectedHash ∧
    p.telemetryEnabled = false ∧
    p.failedPvCount = 0 ∧
    p.skippedTests = 0 := by
  unfold receiptApproved at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Any enabled telemetry forces receipt rejection (`PV-CODE-001`). -/
theorem telemetry_rejects_receipt (p : ReceiptPolicy) (h : p.telemetryEnabled = true) :
    receiptApproved p = false := by
  unfold receiptApproved; simp [h]

/-- Any skipped test forces receipt rejection (`PV-PUB-001`). -/
theorem skipped_test_rejects_receipt (p : ReceiptPolicy) (h : 0 < p.skippedTests) :
    receiptApproved p = false := by
  unfold receiptApproved
  have hne : p.skippedTests ≠ 0 := Nat.ne_of_gt h
  simp [hne]

/-- Any prompt byte drop (`bytesConsumed < bytesSent`) forces receipt rejection (`PV-CODE-002`). -/
theorem byte_drop_rejects_receipt (p : ReceiptPolicy) (h : p.bytesConsumed < p.bytesSent) :
    receiptApproved p = false := by
  unfold receiptApproved
  have hne : p.bytesConsumed ≠ p.bytesSent := Nat.ne_of_lt h
  simp [hne]

/-- Any model hash mismatch forces receipt rejection (`PV-CODE-002`). -/
theorem hash_mismatch_rejects_receipt (p : ReceiptPolicy) (h : p.actualHash ≠ p.expectedHash) :
    receiptApproved p = false := by
  unfold receiptApproved; simp [h]

/-- Any failing `pv` contract check forces receipt rejection (`PV-PUB-004`). -/
theorem failed_pv_rejects_receipt (p : ReceiptPolicy) (h : 0 < p.failedPvCount) :
    receiptApproved p = false := by
  unfold receiptApproved
  have hne : p.failedPvCount ≠ 0 := Nat.ne_of_gt h
  simp [hne]

end AprenderLean.Core.Security
