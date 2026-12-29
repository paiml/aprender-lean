/-!
# AprenderLean.Core.Pretrain.PV002

PV-PRETRAIN-002: Causal and document-boundary attention mask soundness for
packed pre-training sequences. Zero external dependencies (pure Lean 4).
-/

namespace AprenderLean.Core.Pretrain.PV002

/-- Query position `q` may attend to key position `k` iff `k ≤ q` and both belong to the same document. -/
def canAttend (docId : Nat → Nat) (q k : Nat) : Bool :=
  decide (k ≤ q) && decide (docId k = docId q)

/-- Masked attention weight: preserves `rawWeight q k` when `canAttend` holds, and zeroes it otherwise. -/
def maskedWeight (docId : Nat → Nat) (rawWeight : Nat → Nat → Int) (q k : Nat) : Int :=
  if canAttend docId q k then rawWeight q k else 0

/-- No query position can attend to a strictly future key position. -/
theorem no_future_attention (docId : Nat → Nat) (q k : Nat) (h : q < k) :
    canAttend docId q k = false := by
  unfold canAttend
  have hnot : ¬ (k ≤ q) := Nat.not_le.mpr h
  simp [hnot]

/-- No query position can attend to a key position from a different packed document. -/
theorem no_cross_doc_attention (docId : Nat → Nat) (q k : Nat) (h : docId k ≠ docId q) :
    canAttend docId q k = false := by
  unfold canAttend
  simp [h]

/-- Every token position is allowed to attend to itself. -/
theorem self_attention_allowed (docId : Nat → Nat) (t : Nat) :
    canAttend docId t t = true := by
  unfold canAttend
  simp

/-- Strictly future key positions always receive zero masked attention weight. -/
theorem future_weight_zero (docId : Nat → Nat) (w : Nat → Nat → Int) (q k : Nat) (h : q < k) :
    maskedWeight docId w q k = 0 := by
  unfold maskedWeight
  rw [no_future_attention docId q k h]
  rfl

/-- Cross-document key positions always receive zero masked attention weight. -/
theorem cross_doc_weight_zero (docId : Nat → Nat) (w : Nat → Nat → Int) (q k : Nat)
    (h : docId k ≠ docId q) :
    maskedWeight docId w q k = 0 := by
  unfold maskedWeight
  rw [no_cross_doc_attention docId q k h]
  rfl

end AprenderLean.Core.Pretrain.PV002
