/-!
# AprenderLean.Core.Parallel.TensorShard
Zero-Mathlib tensor-parallel sharding partition, `(rank, localIdx) ↔ globalIdx`
bijection, disjoint rank-shard write safety, and ring AllReduce byte-volume bounds
(`PV-TP-001`).
-/

namespace AprenderLean.Core.Parallel

/-- Tensor-parallel sharding configuration with positive TP degree dividing `totalDim`. -/
structure TPConfig where
  tpSize : Nat
  totalDim : Nat
  hTpPos : 0 < tpSize
  hDiv : tpSize ∣ totalDim

/-- Elements owned by each tensor-parallel rank (`totalDim / tpSize`). -/
def shardWidth (cfg : TPConfig) : Nat :=
  cfg.totalDim / cfg.tpSize

/-- Inclusive starting global index of `rank`'s shard. -/
def shardStart (cfg : TPConfig) (rank : Nat) : Nat :=
  rank * shardWidth cfg

/-- Exclusive ending global index of `rank`'s shard. -/
def shardEnd (cfg : TPConfig) (rank : Nat) : Nat :=
  (rank + 1) * shardWidth cfg

/-- Map a `(rank, localIdx)` shard coordinate to its global dimension index. -/
def globalIdx (cfg : TPConfig) (rank localIdx : Nat) : Nat :=
  shardStart cfg rank + localIdx

/-- Owning tensor-parallel rank of global index `gIdx`. -/
def ownerRank (cfg : TPConfig) (gIdx : Nat) : Nat :=
  gIdx / shardWidth cfg

/-- Local offset within the owning rank's shard for global index `gIdx`. -/
def localOffset (cfg : TPConfig) (gIdx : Nat) : Nat :=
  gIdx % shardWidth cfg

/-- Exact ring AllReduce communication volume per rank: `2 * (tpSize - 1) * chunkBytes`
(reduce-scatter plus all-gather across `tpSize - 1` ring hops). -/
def ringAllReduceBytes (tpSize chunkBytes : Nat) : Nat :=
  2 * (tpSize - 1) * chunkBytes

/-- Exact partition: `tpSize * shardWidth = totalDim`. -/
theorem tpSize_mul_shardWidth (cfg : TPConfig) :
    cfg.tpSize * shardWidth cfg = cfg.totalDim := by
  unfold shardWidth
  exact Nat.mul_div_cancel' cfg.hDiv

/-- Every shard with positive width has strictly ordered endpoints (`shardStart < shardEnd`). -/
theorem shardStart_lt_shardEnd (cfg : TPConfig) (rank : Nat)
    (hW : 0 < shardWidth cfg) :
    shardStart cfg rank < shardEnd cfg rank := by
  unfold shardStart shardEnd
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.lt_add_of_pos_right hW

/-- Every valid rank's shard ends within `totalDim`. -/
theorem shardEnd_le_totalDim (cfg : TPConfig) (rank : Nat)
    (hRank : rank < cfg.tpSize) :
    shardEnd cfg rank ≤ cfg.totalDim := by
  unfold shardEnd
  have h1 : (rank + 1) * shardWidth cfg ≤ cfg.tpSize * shardWidth cfg :=
    Nat.mul_le_mul_right (shardWidth cfg) hRank
  rw [tpSize_mul_shardWidth] at h1
  exact h1

/-- Bounds elision: every valid `(rank, localIdx)` maps strictly inside `totalDim`. -/
theorem globalIdx_lt_totalDim (cfg : TPConfig) (rank localIdx : Nat)
    (hRank : rank < cfg.tpSize) (hLocal : localIdx < shardWidth cfg) :
    globalIdx cfg rank localIdx < cfg.totalDim := by
  unfold globalIdx shardStart
  have h1 : rank * shardWidth cfg + localIdx < shardEnd cfg rank := by
    unfold shardEnd
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hLocal (rank * shardWidth cfg)
  exact Nat.lt_of_lt_of_le h1 (shardEnd_le_totalDim cfg rank hRank)

/-- Every global index in `[0, totalDim)` belongs to a valid rank `< tpSize`. -/
theorem ownerRank_lt_tpSize (cfg : TPConfig) (gIdx : Nat)
    (hW : 0 < shardWidth cfg) (hG : gIdx < cfg.totalDim) :
    ownerRank cfg gIdx < cfg.tpSize := by
  unfold ownerRank
  rw [Nat.div_lt_iff_lt_mul hW, tpSize_mul_shardWidth]
  exact hG

/-- Every global index maps to a valid local offset `< shardWidth` when `0 < shardWidth`. -/
theorem localOffset_lt_shardWidth (cfg : TPConfig) (gIdx : Nat)
    (hW : 0 < shardWidth cfg) :
    localOffset cfg gIdx < shardWidth cfg :=
  Nat.mod_lt gIdx hW

/-- Forward bijection (rank): `ownerRank (globalIdx rank localIdx) = rank`. -/
theorem ownerRank_globalIdx (cfg : TPConfig) (rank localIdx : Nat)
    (hLocal : localIdx < shardWidth cfg) :
    ownerRank cfg (globalIdx cfg rank localIdx) = rank := by
  unfold ownerRank globalIdx shardStart
  have hW : 0 < shardWidth cfg := Nat.lt_of_le_of_lt (Nat.zero_le localIdx) hLocal
  rw [Nat.mul_comm rank (shardWidth cfg), Nat.mul_add_div hW,
      Nat.div_eq_of_lt hLocal, Nat.add_zero]

/-- Forward bijection (offset): `localOffset (globalIdx rank localIdx) = localIdx`. -/
theorem localOffset_globalIdx (cfg : TPConfig) (rank localIdx : Nat)
    (hLocal : localIdx < shardWidth cfg) :
    localOffset cfg (globalIdx cfg rank localIdx) = localIdx := by
  unfold localOffset globalIdx shardStart
  rw [Nat.mul_comm rank (shardWidth cfg), Nat.mul_add_mod, Nat.mod_eq_of_lt hLocal]

/-- Inverse bijection: reconstructing `globalIdx` from `(ownerRank, localOffset)` yields `gIdx`. -/
theorem globalIdx_owner_local (cfg : TPConfig) (gIdx : Nat) :
    globalIdx cfg (ownerRank cfg gIdx) (localOffset cfg gIdx) = gIdx := by
  unfold globalIdx shardStart ownerRank localOffset
  rw [Nat.mul_comm]
  exact Nat.div_add_mod gIdx (shardWidth cfg)

/-- Disjoint rank shards: distinct ranks never collide on any global index (safe for parallel writes). -/
theorem shards_disjoint (cfg : TPConfig) (rank₁ local₁ rank₂ local₂ : Nat)
    (hL₁ : local₁ < shardWidth cfg) (hL₂ : local₂ < shardWidth cfg)
    (hNe : rank₁ ≠ rank₂) :
    globalIdx cfg rank₁ local₁ ≠ globalIdx cfg rank₂ local₂ := by
  intro hEq
  have hRankEq : ownerRank cfg (globalIdx cfg rank₁ local₁) =
      ownerRank cfg (globalIdx cfg rank₂ local₂) :=
    congrArg (ownerRank cfg) hEq
  rw [ownerRank_globalIdx cfg rank₁ local₁ hL₁,
      ownerRank_globalIdx cfg rank₂ local₂ hL₂] at hRankEq
  exact hNe hRankEq

/-- Ring AllReduce byte-volume identity: `2 * (tpSize - 1) * chunkBytes + 2 * chunkBytes = 2 * tpSize * chunkBytes`
for `0 < tpSize` (bandwidth approaches `2 * totalMsgBytes` from below as `tpSize` grows). -/
theorem ringAllReduceBytes_add_two_chunks (tpSize chunkBytes : Nat)
    (hTpPos : 0 < tpSize) :
    ringAllReduceBytes tpSize chunkBytes + 2 * chunkBytes =
      2 * tpSize * chunkBytes := by
  unfold ringAllReduceBytes
  cases tpSize with
  | zero => exact absurd hTpPos (Nat.lt_irrefl 0)
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_mul]

/-- Monotonicity of ring AllReduce byte volume in both TP degree and chunk size. -/
theorem ringAllReduceBytes_mono {tp₁ tp₂ chunk₁ chunk₂ : Nat}
    (hTp : tp₁ ≤ tp₂) (hChunk : chunk₁ ≤ chunk₂) :
    ringAllReduceBytes tp₁ chunk₁ ≤ ringAllReduceBytes tp₂ chunk₂ := by
  unfold ringAllReduceBytes
  have hSub : tp₁ - 1 ≤ tp₂ - 1 := Nat.sub_le_sub_right hTp 1
  have hMul1 : 2 * (tp₁ - 1) ≤ 2 * (tp₂ - 1) := Nat.mul_le_mul_left 2 hSub
  exact Nat.mul_le_mul hMul1 hChunk

end AprenderLean.Core.Parallel
