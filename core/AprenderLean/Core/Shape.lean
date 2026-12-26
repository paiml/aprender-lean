/-!
# AprenderLean.Core.Shape

Zero-dependency Lean 4 definitions and kernel-checked theorems for tensor
shapes, element counts, ceiling-division tiling, head-dimension / GQA
divisibility, and broadcast compatibility.
-/

namespace AprenderLean.Core

/-- A tensor shape as a list of dimension extents. -/
abbrev Shape := List Nat

/-- Total number of elements in a shape (product of extents). -/
def numElements : Shape → Nat
  | [] => 1
  | d :: ds => d * numElements ds

/-- Ceiling division `⌈a / b⌉` for natural numbers. -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Broadcast compatibility of two single-axis extents (`1` broadcasts to any extent). -/
def axisBroadcastCompat (a b : Nat) : Prop :=
  a = b ∨ a = 1 ∨ b = 1

/-- Result extent of broadcasting two axes. -/
def axisBroadcastDim (a b : Nat) : Nat :=
  if a = 1 then b else a

theorem numElements_nil : numElements [] = 1 := rfl

theorem numElements_cons (d : Nat) (ds : Shape) :
    numElements (d :: ds) = d * numElements ds := rfl

theorem numElements_pos : ∀ (s : Shape), (∀ d ∈ s, 0 < d) → 0 < numElements s
  | [], _ => Nat.zero_lt_one
  | d :: ds, h => by
    have hd : 0 < d := h d (by simp)
    have hds : 0 < numElements ds := numElements_pos ds (fun x hx => h x (by simp [hx]))
    exact Nat.mul_pos hd hds

theorem numElements_append : ∀ (s₁ s₂ : Shape),
    numElements (s₁ ++ s₂) = numElements s₁ * numElements s₂
  | [], s₂ => by simp [numElements]
  | d :: ds, s₂ => by
    simp [numElements, numElements_append ds s₂, Nat.mul_assoc]

/-- `ceilDiv a b * b ≥ a` whenever `b > 0` (tiling covers every element). -/
theorem ceilDiv_mul_ge {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm b _
  omega

/-- `ceilDiv` is monotone in its numerator. -/
theorem ceilDiv_mono {a₁ a₂ b : Nat} (h : a₁ ≤ a₂) : ceilDiv a₁ b ≤ ceilDiv a₂ b := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

/-- Exact multiples divide cleanly under `ceilDiv`. -/
theorem ceilDiv_mul_cancel {k b : Nat} (hb : 0 < b) : ceilDiv (k * b) b = k := by
  unfold ceilDiv
  cases k with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  | succ k' =>
    have h1 : (k' + 1) * b + b - 1 = k' * b + (b - 1) + b := by
      have : (k' + 1) * b = k' * b + b := Nat.succ_mul k' b
      omega
    rw [h1, Nat.add_div_right _ hb]
    have h2 : k' * b + (b - 1) = (b - 1) + b * k' := by rw [Nat.mul_comm]; omega
    rw [h2, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega)]
    omega

/-- Multi-head attention divisibility: `numHeads * headDim = hiddenSize` implies `headDim > 0` when `hiddenSize > 0`. -/
theorem headDim_pos_of_hidden_pos {hiddenSize numHeads headDim : Nat}
    (hh : 0 < hiddenSize) (hmul : numHeads * headDim = hiddenSize) :
    0 < headDim := by
  cases headDim with
  | zero => simp at hmul; omega
  | succ _ => exact Nat.succ_pos _

/-- Grouped-query attention (GQA): `numKvHeads * groupSize = numHeads` implies `numKvHeads ≤ numHeads` when `groupSize > 0`. -/
theorem gqa_kv_heads_le {numHeads numKvHeads groupSize : Nat}
    (hg : 0 < groupSize) (hmul : numKvHeads * groupSize = numHeads) :
    numKvHeads ≤ numHeads := by
  have : numKvHeads * 1 ≤ numKvHeads * groupSize := Nat.mul_le_mul_left numKvHeads hg
  omega

theorem axisBroadcastCompat_refl (a : Nat) : axisBroadcastCompat a a := Or.inl rfl

theorem axisBroadcastCompat_symm {a b : Nat} (h : axisBroadcastCompat a b) :
    axisBroadcastCompat b a := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

theorem axisBroadcastDim_comm {a b : Nat} (h : axisBroadcastCompat a b) :
    axisBroadcastDim a b = axisBroadcastDim b a := by
  unfold axisBroadcastDim
  rcases h with rfl | rfl | rfl
  · rfl
  · simp
  · by_cases ha : a = 1 <;> simp [ha]

end AprenderLean.Core
