/-!
# AprenderLean.Core.Data.LinearCursor
Zero-Mathlib `(epoch, shard, offset) ↔ Nat` cursor bijection and resume equivalence (`PV-PRETRAIN-001`).
-/

namespace AprenderLean.Core.Data

/-- Layout parameters for a sharded sequential dataset. -/
structure ShardLayout where
  shardCount : Nat
  itemsPerShard : Nat
  hShardPos : 0 < shardCount
  hItemPos : 0 < itemsPerShard

/-- Cursor identifying an exact `(epoch, shardIdx, itemOffset)` position. -/
structure ShardCursor where
  epoch : Nat
  shardIdx : Nat
  itemOffset : Nat
  deriving DecidableEq, Repr

/-- Validity invariant for a shard cursor under `L`. -/
def ValidCursor (L : ShardLayout) (c : ShardCursor) : Prop :=
  c.shardIdx < L.shardCount ∧ c.itemOffset < L.itemsPerShard

/-- Map a structured shard cursor to its 1D linear item offset. -/
def toLinear (L : ShardLayout) (c : ShardCursor) : Nat :=
  L.itemsPerShard * (L.shardCount * c.epoch + c.shardIdx) + c.itemOffset

/-- Decode a 1D linear item offset into a valid shard cursor. -/
def ofLinear (L : ShardLayout) (pos : Nat) : ShardCursor :=
  let totalShards := pos / L.itemsPerShard
  { epoch := totalShards / L.shardCount
    shardIdx := totalShards % L.shardCount
    itemOffset := pos % L.itemsPerShard }

/-- Advance a shard cursor by `delta` items via linear offset arithmetic. -/
def advance (L : ShardLayout) (c : ShardCursor) (delta : Nat) : ShardCursor :=
  ofLinear L (toLinear L c + delta)

/-- Every decoded linear position produces a valid cursor. -/
theorem ofLinear_valid (L : ShardLayout) (pos : Nat) :
    ValidCursor L (ofLinear L pos) :=
  ⟨Nat.mod_lt _ L.hShardPos, Nat.mod_lt _ L.hItemPos⟩

/-- Advancing any cursor always yields a valid cursor. -/
theorem advance_valid (L : ShardLayout) (c : ShardCursor) (delta : Nat) :
    ValidCursor L (advance L c delta) :=
  ofLinear_valid L (toLinear L c + delta)

/-- Linear round-trip: `toLinear L (ofLinear L pos) = pos`. -/
theorem toLinear_ofLinear (L : ShardLayout) (pos : Nat) :
    toLinear L (ofLinear L pos) = pos := by
  unfold toLinear ofLinear
  have h1 : L.shardCount * (pos / L.itemsPerShard / L.shardCount) +
      (pos / L.itemsPerShard) % L.shardCount = pos / L.itemsPerShard :=
    Nat.div_add_mod (pos / L.itemsPerShard) L.shardCount
  rw [h1]
  exact Nat.div_add_mod pos L.itemsPerShard

/-- Cursor round-trip: `ofLinear L (toLinear L c) = c` for valid cursors. -/
theorem ofLinear_toLinear (L : ShardLayout) (c : ShardCursor) (hv : ValidCursor L c) :
    ofLinear L (toLinear L c) = c := by
  rcases c with ⟨e, sh, off⟩
  rcases hv with ⟨hsh, hoff⟩
  unfold ofLinear toLinear
  have hdiv1 : (L.itemsPerShard * (L.shardCount * e + sh) + off) / L.itemsPerShard =
      L.shardCount * e + sh := by
    rw [Nat.mul_add_div L.hItemPos, Nat.div_eq_of_lt hoff, Nat.add_zero]
  have hmod1 : (L.itemsPerShard * (L.shardCount * e + sh) + off) % L.itemsPerShard = off := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  have hdiv2 : (L.shardCount * e + sh) / L.shardCount = e := by
    rw [Nat.mul_add_div L.hShardPos, Nat.div_eq_of_lt hsh, Nat.add_zero]
  have hmod2 : (L.shardCount * e + sh) % L.shardCount = sh := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsh]
  simp [hdiv1, hmod1, hdiv2, hmod2]

/-- Checkpoint resume equivalence: advancing by `m` then `n` equals advancing by `m + n`. -/
theorem resume_equiv_continuous (L : ShardLayout) (c : ShardCursor) (m n : Nat) :
    advance L (advance L c m) n = advance L c (m + n) := by
  unfold advance
  rw [toLinear_ofLinear, Nat.add_assoc]

end AprenderLean.Core.Data
