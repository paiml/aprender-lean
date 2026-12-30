/-!
# AprenderLean.Core.Mask.CausalDoc
Zero-Mathlib causal + document-boundary attention mask algebra (`PV-PRETRAIN-002`),
proving zero future leakage, zero cross-document leakage, reflexivity, and transitivity.
-/

namespace AprenderLean.Core.Mask

/-- Causal + document-boundary attention mask: query `q` may attend to key `k`
    iff `k ≤ q` and both tokens belong to the same packed document. -/
def canAttend (docId : Nat → Nat) (q k : Nat) : Bool :=
  decide (k ≤ q) && decide (docId q = docId k)

/-- Exact propositional characterization of `canAttend`. -/
theorem canAttend_iff (docId : Nat → Nat) (q k : Nat) :
    canAttend docId q k = true ↔ k ≤ q ∧ docId q = docId k := by
  unfold canAttend
  simp [Bool.and_eq_true, decide_eq_true_eq]

/-- Zero future leakage: no query `q` can attend to a strictly future key `k > q`. -/
theorem canAttend_no_future_leak (docId : Nat → Nat) {q k : Nat} (h : q < k) :
    canAttend docId q k = false := by
  unfold canAttend
  have hnot : ¬(k ≤ q) := Nat.not_le_of_gt h
  simp [hnot]

/-- Zero cross-document leakage: tokens from distinct packed documents cannot attend. -/
theorem canAttend_no_cross_doc (docId : Nat → Nat) {q k : Nat} (h : docId q ≠ docId k) :
    canAttend docId q k = false := by
  unfold canAttend
  simp [h]

/-- Self-attention reflexivity: every token can attend to itself. -/
theorem canAttend_refl (docId : Nat → Nat) (i : Nat) :
    canAttend docId i i = true := by
  rw [canAttend_iff]
  exact ⟨Nat.le_refl i, rfl⟩

/-- Transitivity: if `q` attends to `m` and `m` attends to `k`, then `q` attends to `k`. -/
theorem canAttend_trans (docId : Nat → Nat) {q m k : Nat}
    (hqm : canAttend docId q m = true) (hmk : canAttend docId m k = true) :
    canAttend docId q k = true := by
  rw [canAttend_iff] at hqm hmk ⊢
  exact ⟨Nat.le_trans hmk.1 hqm.1, hqm.2.trans hmk.2⟩

/-- Antisymmetry: mutual attention implies identical token positions. -/
theorem canAttend_antisymm_idx (docId : Nat → Nat) {q k : Nat}
    (hqk : canAttend docId q k = true) (hkq : canAttend docId k q = true) :
    q = k := by
  rw [canAttend_iff] at hqk hkq
  exact Nat.le_antisymm hkq.1 hqk.1

end AprenderLean.Core.Mask
