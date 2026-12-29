/-!
# AprenderLean.Core.Kernel.ChunkWindow
Zero-Mathlib exact-cover GPU tile-index bounds (`PV-RUCHY-ML-004`) and monotonic
streaming chunk cursor bounds (`PV-WAPR-003`).
-/

namespace AprenderLean.Core.Kernel

/-- Exact-cover GPU grid/tile launch geometry (`gridBlocks * tileDim = totalLen`). -/
structure ExactTileLaunch where
  gridBlocks : Nat
  tileDim : Nat
  totalLen : Nat
  hExactCover : gridBlocks * tileDim = totalLen

/-- Flat 1D thread index `blockIdx * tileDim + threadIdx`. -/
def flatThreadIndex (tileDim blockIdx threadIdx : Nat) : Nat :=
  blockIdx * tileDim + threadIdx

/-- Every valid `(blockIdx, threadIdx)` in an exact-cover launch maps strictly inside `totalLen`. -/
theorem flatThreadIndex_in_bounds (L : ExactTileLaunch) (blockIdx threadIdx : Nat)
    (hBlock : blockIdx < L.gridBlocks) (hThread : threadIdx < L.tileDim) :
    flatThreadIndex L.tileDim blockIdx threadIdx < L.totalLen := by
  unfold flatThreadIndex
  rw [← L.hExactCover]
  have h1 : (blockIdx + 1) * L.tileDim ≤ L.gridBlocks * L.tileDim :=
    Nat.mul_le_mul_right L.tileDim hBlock
  have h2 : blockIdx * L.tileDim + threadIdx < (blockIdx + 1) * L.tileDim := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hThread (blockIdx * L.tileDim)
  exact Nat.lt_of_lt_of_le h2 h1

/-- Distinct `(blockIdx, threadIdx)` pairs within `tileDim` produce distinct flat indices. -/
theorem flatThreadIndex_injective {tileDim b₁ t₁ b₂ t₂ : Nat}
    (ht₁ : t₁ < tileDim) (ht₂ : t₂ < tileDim)
    (h : flatThreadIndex tileDim b₁ t₁ = flatThreadIndex tileDim b₂ t₂) :
    b₁ = b₂ ∧ t₁ = t₂ := by
  unfold flatThreadIndex at h
  have hpos : 0 < tileDim := Nat.lt_of_le_of_lt (Nat.zero_le t₁) ht₁
  have hdiv : (b₁ * tileDim + t₁) / tileDim = (b₂ * tileDim + t₂) / tileDim := congrArg (· / tileDim) h
  have hmod : (b₁ * tileDim + t₁) % tileDim = (b₂ * tileDim + t₂) % tileDim := congrArg (· % tileDim) h
  rw [Nat.mul_comm b₁ tileDim, Nat.mul_comm b₂ tileDim,
      Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt ht₁, Nat.div_eq_of_lt ht₂, Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_comm b₁ tileDim, Nat.mul_comm b₂ tileDim,
      Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hmod
  exact ⟨hdiv, hmod⟩

/-- Streaming encoder window parameters (`0 < maxEncoderFrames`). -/
structure ChunkWindow where
  totalFrames : Nat
  maxEncoderFrames : Nat
  hMaxPos : 0 < maxEncoderFrames

/-- Exclusive end frame of the window starting at `pos`. -/
def chunkEnd (w : ChunkWindow) (pos : Nat) : Nat :=
  min (pos + w.maxEncoderFrames) w.totalFrames

/-- Frame length of the window starting at `pos`. -/
def chunkLen (w : ChunkWindow) (pos : Nat) : Nat :=
  chunkEnd w pos - pos

/-- Advance a streaming chunk cursor with guaranteed progress and zero overshoot. -/
def advanceChunk (w : ChunkWindow) (pos decodedFrames : Nat) : Nat :=
  if pos < w.totalFrames then
    pos + max 1 (min decodedFrames (chunkLen w pos))
  else
    w.totalFrames

/-- Window end never exceeds `totalFrames`. -/
theorem chunkEnd_le_total (w : ChunkWindow) (pos : Nat) :
    chunkEnd w pos ≤ w.totalFrames :=
  Nat.min_le_right _ _

/-- Window length never exceeds `maxEncoderFrames`. -/
theorem chunkLen_le_max (w : ChunkWindow) (pos : Nat) :
    chunkLen w pos ≤ w.maxEncoderFrames := by
  unfold chunkLen chunkEnd
  have h1 : min (pos + w.maxEncoderFrames) w.totalFrames ≤ pos + w.maxEncoderFrames :=
    Nat.min_le_left _ _
  omega

/-- Whenever frames remain (`pos < totalFrames`), `advanceChunk` makes strict forward progress. -/
theorem advanceChunk_strict_progress (w : ChunkWindow) (pos decodedFrames : Nat)
    (hRem : pos < w.totalFrames) :
    pos < advanceChunk w pos decodedFrames := by
  unfold advanceChunk
  simp [hRem]
  omega

/-- `advanceChunk` never overshoots `totalFrames`. -/
theorem advanceChunk_no_overshoot (w : ChunkWindow) (pos decodedFrames : Nat)
    (_hValid : pos ≤ w.totalFrames) :
    advanceChunk w pos decodedFrames ≤ w.totalFrames := by
  unfold advanceChunk chunkLen chunkEnd
  split
  · have hMax : 0 < w.maxEncoderFrames := w.hMaxPos
    omega
  · exact Nat.le_refl w.totalFrames

end AprenderLean.Core.Kernel
