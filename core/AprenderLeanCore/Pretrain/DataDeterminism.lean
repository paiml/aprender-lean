/-!
# AprenderLean.Core.Pretrain.PV001

PV-PRETRAIN-001: Deterministic cursor bijection and resume equivalence for
sharded pre-training data loaders. Zero external dependencies (pure Lean 4).
-/

namespace AprenderLean.Core.Pretrain.PV001

/-- Sharded corpus layout with positive shard count and positive tokens per shard. -/
structure ShardSpec where
  shardCount : Nat
  tokensPerShard : Nat
  hShardPos : 0 < shardCount
  hTokPos : 0 < tokensPerShard

/-- Structured data-loader cursor `(epoch, shardIdx, tokenOffset)`. -/
structure Cursor where
  epoch : Nat
  shardIdx : Nat
  tokenOffset : Nat
  deriving DecidableEq, Repr

/-- A cursor is valid when `shardIdx < shardCount` and `tokenOffset < tokensPerShard`. -/
def ValidCursor (s : ShardSpec) (c : Cursor) : Prop :=
  c.shardIdx < s.shardCount ∧ c.tokenOffset < s.tokensPerShard

/-- Flatten a structured cursor into a 0-based linear token offset. -/
def toLinear (s : ShardSpec) (c : Cursor) : Nat :=
  s.tokensPerShard * (s.shardCount * c.epoch + c.shardIdx) + c.tokenOffset

/-- Decode a 0-based linear token offset into a structured cursor. -/
def ofLinear (s : ShardSpec) (pos : Nat) : Cursor :=
  let totalShards := pos / s.tokensPerShard
  { epoch := totalShards / s.shardCount
    shardIdx := totalShards % s.shardCount
    tokenOffset := pos % s.tokensPerShard }

/-- Advance a cursor by `batchTokens` tokens via linear offset arithmetic. -/
def advance (s : ShardSpec) (c : Cursor) (batchTokens : Nat) : Cursor :=
  ofLinear s (toLinear s c + batchTokens)

/-- Every decoded linear offset yields a valid cursor. -/
theorem ofLinear_valid (s : ShardSpec) (pos : Nat) :
    ValidCursor s (ofLinear s pos) :=
  ⟨Nat.mod_lt _ s.hShardPos, Nat.mod_lt _ s.hTokPos⟩

/-- `toLinear` is a left inverse of `ofLinear` on all linear offsets. -/
theorem toLinear_ofLinear (s : ShardSpec) (pos : Nat) :
    toLinear s (ofLinear s pos) = pos := by
  unfold toLinear ofLinear
  have h1 : s.shardCount * (pos / s.tokensPerShard / s.shardCount) +
      (pos / s.tokensPerShard) % s.shardCount = pos / s.tokensPerShard :=
    Nat.div_add_mod (pos / s.tokensPerShard) s.shardCount
  rw [h1]
  exact Nat.div_add_mod pos s.tokensPerShard

/-- `ofLinear` is a left inverse of `toLinear` on all valid cursors. -/
theorem ofLinear_toLinear (s : ShardSpec) (c : Cursor) (hv : ValidCursor s c) :
    ofLinear s (toLinear s c) = c := by
  rcases c with ⟨e, sh, off⟩
  rcases hv with ⟨hsh, hoff⟩
  unfold ofLinear toLinear
  have hdiv1 : (s.tokensPerShard * (s.shardCount * e + sh) + off) / s.tokensPerShard =
      s.shardCount * e + sh := by
    rw [Nat.mul_add_div s.hTokPos, Nat.div_eq_of_lt hoff, Nat.add_zero]
  have hmod1 : (s.tokensPerShard * (s.shardCount * e + sh) + off) % s.tokensPerShard = off := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  have hdiv2 : (s.shardCount * e + sh) / s.shardCount = e := by
    rw [Nat.mul_add_div s.hShardPos, Nat.div_eq_of_lt hsh, Nat.add_zero]
  have hmod2 : (s.shardCount * e + sh) % s.shardCount = sh := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsh]
  simp [hdiv1, hmod1, hdiv2, hmod2]

/-- Resuming after `m` tokens and stepping `n` tokens equals a single uninterrupted run of `m + n` tokens. -/
theorem resume_equiv_continuous (s : ShardSpec) (c : Cursor) (m n : Nat) :
    advance s (advance s c m) n = advance s c (m + n) := by
  unfold advance
  rw [toLinear_ofLinear, Nat.add_assoc]

end AprenderLean.Core.Pretrain.PV001
