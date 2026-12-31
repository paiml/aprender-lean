/-!
# AprenderLean.Core.Lora.AdapterRank

Zero-Mathlib low-rank adapter (LoRA / QLoRA) parameter-count bounds, strict
compression conditions, rank monotonicity, rank-zero identity, rank-merge shape
preservation, frozen-base parameter invariance, and multi-adapter slot
isolation, capacity, and lookup determinism (`PV-LORA-001`).
-/

namespace AprenderLean.Core.Lora

/-- Low-rank adapter layer geometry (`dIn × dOut` base linear map with adapter `rank`). -/
structure LoraConfig where
  dIn : Nat
  dOut : Nat
  rank : Nat
  hInPos : 0 < dIn
  hOutPos : 0 < dOut

/-- Two-dimensional matrix shape `(rows, cols)`. -/
structure MatrixShape where
  rows : Nat
  cols : Nat

/-- Layer state separating frozen base weights from trainable low-rank adapter weights. -/
structure FrozenBaseLayer where
  baseParams : List Nat
  adapterParams : List Nat

/-- Dense linear layer parameter count `dIn * dOut`. -/
def denseParams (dIn dOut : Nat) : Nat :=
  dIn * dOut

/-- Parameter count of the down-projection factor `A : rank × dIn`. -/
def adapterAParams (dIn rank : Nat) : Nat :=
  rank * dIn

/-- Parameter count of the up-projection factor `B : dOut × rank`. -/
def adapterBParams (dOut rank : Nat) : Nat :=
  dOut * rank

/-- Combined low-rank adapter parameter count `rank * (dIn + dOut)`. -/
def adapterParams (dIn dOut rank : Nat) : Nat :=
  rank * (dIn + dOut)

/-- Strict parameter compression holds when the adapter has strictly fewer parameters than the dense layer. -/
def isStrictCompression (dIn dOut rank : Nat) : Prop :=
  adapterParams dIn dOut rank < denseParams dIn dOut

/-- Matrix shape of the down-projection `A : rank × dIn`. -/
def shapeA (cfg : LoraConfig) : MatrixShape :=
  ⟨cfg.rank, cfg.dIn⟩

/-- Matrix shape of the up-projection `B : dOut × rank`. -/
def shapeB (cfg : LoraConfig) : MatrixShape :=
  ⟨cfg.dOut, cfg.rank⟩

/-- Output matrix shape of the merged low-rank update `B · A`. -/
def mergedShape (cfg : LoraConfig) : MatrixShape :=
  ⟨(shapeB cfg).rows, (shapeA cfg).cols⟩

/-- Update only the trainable adapter weights while leaving frozen base weights untouched. -/
def updateAdapter (layer : FrozenBaseLayer) (newAdapter : List Nat) : FrozenBaseLayer :=
  { layer with adapterParams := newAdapter }

/-- Total parameter count of a frozen-base layer plus its attached adapter. -/
def totalLayerParams (layer : FrozenBaseLayer) : Nat :=
  layer.baseParams.length + layer.adapterParams.length

/-- Install or evict an adapter at `slot` in a multi-adapter serving table. -/
def setSlot (table : Nat → Option Nat) (slot : Nat) (adapterId : Option Nat) : Nat → Option Nat :=
  fun s => if s = slot then adapterId else table s

/-- Deterministic slot lookup in a multi-adapter serving table. -/
def lookupSlot (table : Nat → Option Nat) (slot : Nat) : Option Nat :=
  table slot

/-- Active adapter count after a registration attempt bounded by `maxSlots`. -/
def registerAdapterCount (activeCount maxSlots : Nat) : Nat :=
  if activeCount < maxSlots then activeCount + 1 else activeCount

/-- The combined parameter count of factors `A` and `B` equals `rank * (dIn + dOut)`. -/
theorem adapterParams_eq_sum_factors (dIn dOut rank : Nat) :
    adapterAParams dIn rank + adapterBParams dOut rank = adapterParams dIn dOut rank := by
  unfold adapterAParams adapterBParams adapterParams
  rw [Nat.mul_comm dOut rank, ← Nat.mul_add]

/-- Any rank strictly below half of both `dIn` and `dOut` achieves strict parameter compression. -/
theorem strictCompression_of_two_rank_lt {dIn dOut rank : Nat}
    (hIn : 2 * rank < dIn) (hOut : 2 * rank < dOut) :
    isStrictCompression dIn dOut rank := by
  unfold isStrictCompression adapterParams denseParams
  have hInPos : 0 < dIn := by omega
  have hOutPos : 0 < dOut := by omega
  have h1 : 2 * rank * dIn < dOut * dIn := Nat.mul_lt_mul_of_pos_right hOut hInPos
  have h2 : 2 * rank * dOut < dIn * dOut := Nat.mul_lt_mul_of_pos_right hIn hOutPos
  have hComm : dOut * dIn = dIn * dOut := Nat.mul_comm dOut dIn
  have hDist : rank * (dIn + dOut) = rank * dIn + rank * dOut := Nat.mul_add rank dIn dOut
  have hTwo1 : 2 * rank * dIn = 2 * (rank * dIn) := Nat.mul_assoc 2 rank dIn
  have hTwo2 : 2 * rank * dOut = 2 * (rank * dOut) := Nat.mul_assoc 2 rank dOut
  omega

/-- Strict parameter compression requires the adapter rank to be strictly smaller than both `dIn` and `dOut`. -/
theorem strictCompression_implies_rank_lt_dims {dIn dOut rank : Nat}
    (hComp : isStrictCompression dIn dOut rank) :
    rank < dIn ∧ rank < dOut := by
  unfold isStrictCompression adapterParams denseParams at hComp
  have hDist : rank * (dIn + dOut) = rank * dIn + rank * dOut := Nat.mul_add rank dIn dOut
  constructor
  · by_cases h : rank < dIn
    · exact h
    · have hGe : dIn ≤ rank := by omega
      have hMul : dIn * dOut ≤ rank * dOut := Nat.mul_le_mul_right dOut hGe
      omega
  · by_cases h : rank < dOut
    · exact h
    · have hGe : dOut ≤ rank := by omega
      have hMul : dIn * dOut ≤ dIn * rank := Nat.mul_le_mul_left dIn hGe
      have hComm : dIn * rank = rank * dIn := Nat.mul_comm dIn rank
      omega

/-- Adapter parameter count is monotonically non-decreasing in rank `r`. -/
theorem adapterParams_mono_rank {dIn dOut r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    adapterParams dIn dOut r₁ ≤ adapterParams dIn dOut r₂ := by
  unfold adapterParams
  exact Nat.mul_le_mul_right (dIn + dOut) h

/-- A rank-zero adapter adds zero trainable parameters (identity update). -/
theorem adapterParams_rank_zero (dIn dOut : Nat) :
    adapterParams dIn dOut 0 = 0 := by
  unfold adapterParams
  exact Nat.zero_mul (dIn + dOut)

/-- Inner dimensions of `B : dOut × rank` and `A : rank × dIn` match for matrix multiplication `B · A`. -/
theorem adapterFactor_inner_dim_match (cfg : LoraConfig) :
    (shapeB cfg).cols = (shapeA cfg).rows :=
  rfl

/-- Merging `B · A` preserves the exact base weight matrix shape `dOut × dIn` regardless of rank. -/
theorem mergedShape_preserves_base_dims (cfg : LoraConfig) :
    mergedShape cfg = ⟨cfg.dOut, cfg.dIn⟩ :=
  rfl

/-- Updating the adapter weights leaves the frozen base parameters strictly unchanged. -/
theorem updateAdapter_preserves_baseParams (layer : FrozenBaseLayer) (newAdapter : List Nat) :
    (updateAdapter layer newAdapter).baseParams = layer.baseParams :=
  rfl

/-- Replacing adapter weights with an equal-length tensor preserves total layer parameter count. -/
theorem updateAdapter_preserves_totalLayerParams (layer : FrozenBaseLayer) (newAdapter : List Nat)
    (hLen : newAdapter.length = layer.adapterParams.length) :
    totalLayerParams (updateAdapter layer newAdapter) = totalLayerParams layer := by
  unfold totalLayerParams updateAdapter
  simp [hLen]

/-- Multi-adapter slot isolation: modifying `slot₁` never alters the adapter bound to any distinct `slot₂`. -/
theorem setSlot_isolates_other_slots (table : Nat → Option Nat)
    (slot₁ slot₂ : Nat) (adapterId : Option Nat) (hNe : slot₂ ≠ slot₁) :
    lookupSlot (setSlot table slot₁ adapterId) slot₂ = lookupSlot table slot₂ := by
  unfold lookupSlot setSlot
  simp [hNe]

/-- Multi-adapter pool capacity bound: registration never exceeds `maxSlots`. -/
theorem registerAdapterCount_le_maxSlots {activeCount maxSlots : Nat} (hCap : activeCount ≤ maxSlots) :
    registerAdapterCount activeCount maxSlots ≤ maxSlots := by
  unfold registerAdapterCount
  split <;> omega

/-- Multi-adapter lookup determinism: querying a slot immediately returns the exact adapter installed there. -/
theorem lookupSlot_after_setSlot (table : Nat → Option Nat) (slot : Nat) (adapterId : Option Nat) :
    lookupSlot (setSlot table slot adapterId) slot = adapterId := by
  unfold lookupSlot setSlot
  simp

end AprenderLean.Core.Lora
