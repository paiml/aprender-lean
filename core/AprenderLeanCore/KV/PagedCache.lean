/-!
# AprenderLean.Core.KV.PagedCache

Zero-Mathlib paged KV-cache layout bounds, injective physical slot indexing,
prefix-sharing reference-count eviction safety, and monotonic KV byte budgets
(`PV-KV-001`).
-/

namespace AprenderLean.Core.KV

/-- Paged KV-cache pool geometry (`0 < blockSize` tokens per physical block). -/
structure PagedKVCacheLayout where
  numBlocks : Nat
  blockSize : Nat
  hBlockPos : 0 < blockSize
  kvBytesPerToken : Nat

/-- Total addressable token slots across all physical blocks in the cache pool. -/
def totalSlots (layout : PagedKVCacheLayout) : Nat :=
  layout.numBlocks * layout.blockSize

/-- Physical token slot index `blockIdx * blockSize + slotOffset`. -/
def physSlot (blockSize blockIdx slotOffset : Nat) : Nat :=
  blockIdx * blockSize + slotOffset

/-- A physical KV block may be evicted only when its prefix-sharing refcount is zero. -/
def canEvict (refCount : Nat) : Bool :=
  refCount == 0

/-- Acquire a prefix-sharing reference to a physical KV block. -/
def acquireRef (refCount : Nat) : Nat :=
  refCount + 1

/-- Release a prefix-sharing reference to a physical KV block (saturating at zero). -/
def releaseRef (refCount : Nat) : Nat :=
  refCount - 1

/-- Total KV-cache byte budget `numBlocks * blockSize * kvBytesPerToken`. -/
def kvCacheBytes (numBlocks blockSize kvBytesPerToken : Nat) : Nat :=
  numBlocks * blockSize * kvBytesPerToken

/-- Every valid `(blockIdx, slotOffset)` maps strictly inside `totalSlots layout`. -/
theorem physSlot_lt_totalSlots (layout : PagedKVCacheLayout) (blockIdx slotOffset : Nat)
    (hBlock : blockIdx < layout.numBlocks) (hSlot : slotOffset < layout.blockSize) :
    physSlot layout.blockSize blockIdx slotOffset < totalSlots layout := by
  unfold physSlot totalSlots
  have h1 : (blockIdx + 1) * layout.blockSize ≤ layout.numBlocks * layout.blockSize :=
    Nat.mul_le_mul_right layout.blockSize hBlock
  have h2 : (blockIdx + 1) * layout.blockSize = blockIdx * layout.blockSize + layout.blockSize :=
    Nat.succ_mul blockIdx layout.blockSize
  omega

/-- Physical block recovery: `physSlot blockSize blockIdx slotOffset / blockSize = blockIdx` when `slotOffset < blockSize`. -/
theorem physSlot_div {blockSize blockIdx slotOffset : Nat} (hSlot : slotOffset < blockSize) :
    physSlot blockSize blockIdx slotOffset / blockSize = blockIdx := by
  unfold physSlot
  have hpos : 0 < blockSize := Nat.lt_of_le_of_lt (Nat.zero_le slotOffset) hSlot
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hSlot, Nat.zero_add]

/-- In-block slot recovery: `physSlot blockSize blockIdx slotOffset % blockSize = slotOffset` when `slotOffset < blockSize`. -/
theorem physSlot_mod {blockSize blockIdx slotOffset : Nat} (hSlot : slotOffset < blockSize) :
    physSlot blockSize blockIdx slotOffset % blockSize = slotOffset := by
  unfold physSlot
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSlot]

/-- Distinct `(blockIdx, slotOffset)` coordinates within `blockSize` never alias the same physical KV slot. -/
theorem physSlot_injective {blockSize b₁ s₁ b₂ s₂ : Nat}
    (hs₁ : s₁ < blockSize) (hs₂ : s₂ < blockSize)
    (heq : physSlot blockSize b₁ s₁ = physSlot blockSize b₂ s₂) :
    b₁ = b₂ ∧ s₁ = s₂ := by
  constructor
  · have h1 := physSlot_div (blockIdx := b₁) hs₁
    have h2 := physSlot_div (blockIdx := b₂) hs₂
    rw [heq] at h1
    exact h1.symm.trans h2
  · have h1 := physSlot_mod (blockIdx := b₁) hs₁
    have h2 := physSlot_mod (blockIdx := b₂) hs₂
    rw [heq] at h1
    exact h1.symm.trans h2

/-- A physical KV block is evictable if and only if its prefix-sharing reference count is zero. -/
theorem canEvict_iff (refCount : Nat) :
    canEvict refCount = true ↔ refCount = 0 := by
  unfold canEvict
  simp

/-- Acquiring a prefix-sharing reference unconditionally prevents block eviction. -/
theorem acquireRef_blocks_evict (refCount : Nat) :
    canEvict (acquireRef refCount) = false := by
  unfold canEvict acquireRef
  simp

/-- Releasing immediately after acquiring restores the exact prior reference count. -/
theorem releaseRef_acquireRef (refCount : Nat) :
    releaseRef (acquireRef refCount) = refCount := by
  unfold releaseRef acquireRef
  omega

/-- Releasing a reference never increases the reference count and remains non-negative. -/
theorem releaseRef_le_self (refCount : Nat) :
    0 ≤ releaseRef refCount ∧ releaseRef refCount ≤ refCount := by
  unfold releaseRef
  omega

/-- Releasing one reference from a shared block (`refCount ≥ 2`) still blocks eviction. -/
theorem releaseRef_blocks_evict_of_gt_one {refCount : Nat} (hShared : 2 ≤ refCount) :
    canEvict (releaseRef refCount) = false := by
  unfold canEvict releaseRef
  have hne : refCount - 1 ≠ 0 := by omega
  simp [hne]

/-- Total KV-cache byte budget is monotonically non-decreasing in `numBlocks`. -/
theorem kvCacheBytes_mono_blocks {n₁ n₂ blockSize kvBytesPerToken : Nat} (h : n₁ ≤ n₂) :
    kvCacheBytes n₁ blockSize kvBytesPerToken ≤ kvCacheBytes n₂ blockSize kvBytesPerToken := by
  unfold kvCacheBytes
  exact Nat.mul_le_mul_right kvBytesPerToken (Nat.mul_le_mul_right blockSize h)

/-- Total KV-cache byte budget is monotonically non-decreasing in `blockSize`. -/
theorem kvCacheBytes_mono_blockSize {numBlocks b₁ b₂ kvBytesPerToken : Nat} (h : b₁ ≤ b₂) :
    kvCacheBytes numBlocks b₁ kvBytesPerToken ≤ kvCacheBytes numBlocks b₂ kvBytesPerToken := by
  unfold kvCacheBytes
  exact Nat.mul_le_mul_right kvBytesPerToken (Nat.mul_le_mul_left numBlocks h)

/-- A non-empty paged KV-cache layout with positive bytes per token requires strictly positive byte capacity. -/
theorem kvCacheBytes_pos (layout : PagedKVCacheLayout)
    (hBlocks : 0 < layout.numBlocks) (hBytes : 0 < layout.kvBytesPerToken) :
    0 < kvCacheBytes layout.numBlocks layout.blockSize layout.kvBytesPerToken := by
  unfold kvCacheBytes
  exact Nat.mul_pos (Nat.mul_pos hBlocks layout.hBlockPos) hBytes

end AprenderLean.Core.KV
