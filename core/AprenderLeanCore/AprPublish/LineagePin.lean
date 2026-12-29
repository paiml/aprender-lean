/-!
# AprenderLean.Core.AprPublish.PV004

PV-PUB-004: Immutable tag and `model_sha256` lineage integrity contract for
`apr publish`. Verifies that a consistent release pin guarantees exact hash
equality between the uploaded `.apr` artifact and the provenance receipt while
requiring an immutable release tag. Zero external dependencies (pure Lean 4).
-/

namespace AprenderLean.Core.AprPublish.PV004

/-- Cryptographic digest pin and tag immutability flag for a Hub release. -/
structure HubReleasePin where
  expectedModelHash : Nat
  uploadedAprHash : Nat
  receiptModelHash : Nat
  tagImmutable : Bool
  deriving DecidableEq, Repr

/-- Check that uploaded and receipt hashes match the expected digest under an immutable tag. -/
def lineageConsistent (p : HubReleasePin) : Bool :=
  decide (p.uploadedAprHash = p.expectedModelHash) &&
  decide (p.receiptModelHash = p.expectedModelHash) &&
  p.tagImmutable

/-- Lineage consistency implies exact hash equality between upload and receipt plus tag immutability. -/
theorem consistent_implies_exact_hash_match (p : HubReleasePin)
    (h : lineageConsistent p = true) :
    p.uploadedAprHash = p.receiptModelHash ∧ p.tagImmutable = true := by
  unfold lineageConsistent at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.trans h.1.2.symm, h.2⟩

end AprenderLean.Core.AprPublish.PV004
