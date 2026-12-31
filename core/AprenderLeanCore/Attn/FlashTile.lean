/-!
# AprenderLean.Core.Attn.FlashTile

Zero-Mathlib online FlashAttention tiled execution bounds: `Br × Bc` Q/K/V
tile partition exact-cover (`ceilDiv`), tile-count monotonicity, valid index
bounds, causal block-skipping soundness, online running-max monotonicity and
associativity across tile merges, and SRAM tile workspace capacity bounds
(`PV-ATTN-001`).
-/

namespace AprenderLean.Core.Attn

/-- FlashAttention tiled execution geometry (`0 < br` Q-tile rows, `0 < bc` KV-tile columns, `0 < headDim`). -/
structure FlashTileConfig where
  seqLen : Nat
  br : Nat
  bc : Nat
  headDim : Nat
  elemBytes : Nat
  hBrPos : 0 < br
  hBcPos : 0 < bc
  hHeadDimPos : 0 < headDim

/-- Ceiling division `⌈n / tileSize⌉` for natural numbers. -/
def ceilDiv (n tileSize : Nat) : Nat :=
  (n + tileSize - 1) / tileSize

/-- Number of Q tiles of height `br` required to cover `seqLen` query rows. -/
def qTileCount (seqLen br : Nat) : Nat :=
  ceilDiv seqLen br

/-- Number of K/V tiles of width `bc` required to cover `seqLen` key/value columns. -/
def kvTileCount (seqLen bc : Nat) : Nat :=
  ceilDiv seqLen bc

/-- Starting token index of tile `tileIdx` with tile extent `tileSize`. -/
def tileStart (tileSize tileIdx : Nat) : Nat :=
  tileIdx * tileSize

/-- Clamped active length of tile `tileIdx` within sequence length `seqLen`. -/
def tileLen (seqLen tileSize tileIdx : Nat) : Nat :=
  min tileSize (seqLen - tileStart tileSize tileIdx)

/-- Causal block-skipping predicate: skip a KV tile starting at `kvStart` when it lies strictly past `qEnd`. -/
def causalSkip (qEnd kvStart : Nat) : Bool :=
  if qEnd < kvStart then true else false

/-- Online softmax running-max update across a tile merge (`m_new = max m_old m_tile`). -/
def mergeRunningMax (mOld mTile : Int) : Int :=
  max mOld mTile

/-- On-chip SRAM workspace bytes for a `br × bc` tile (`Q_i`, `K_j`, `V_j`, and score block `S_ij`). -/
def sramBytes (br bc headDim elemBytes : Nat) : Nat :=
  (br * headDim + 2 * bc * headDim + br * bc) * elemBytes

/-- A `br × bc` FlashAttention tile fits within on-chip SRAM capacity `sramCap`. -/
def sramFits (br bc headDim elemBytes sramCap : Nat) : Prop :=
  sramBytes br bc headDim elemBytes ≤ sramCap

/-- Q-tile partition exact cover: `qTileCount seqLen br * br ≥ seqLen` whenever `0 < br`. -/
theorem qTileCount_covers_seqLen (cfg : FlashTileConfig) :
    cfg.seqLen ≤ qTileCount cfg.seqLen cfg.br * cfg.br := by
  unfold qTileCount ceilDiv
  have hdiv := Nat.div_add_mod (cfg.seqLen + cfg.br - 1) cfg.br
  have hmod := Nat.mod_lt (cfg.seqLen + cfg.br - 1) cfg.hBrPos
  have hmul : cfg.br * ((cfg.seqLen + cfg.br - 1) / cfg.br) =
      ((cfg.seqLen + cfg.br - 1) / cfg.br) * cfg.br := Nat.mul_comm cfg.br _
  omega

/-- KV-tile partition exact cover: `kvTileCount seqLen bc * bc ≥ seqLen` whenever `0 < bc`. -/
theorem kvTileCount_covers_seqLen (cfg : FlashTileConfig) :
    cfg.seqLen ≤ kvTileCount cfg.seqLen cfg.bc * cfg.bc := by
  unfold kvTileCount ceilDiv
  have hdiv := Nat.div_add_mod (cfg.seqLen + cfg.bc - 1) cfg.bc
  have hmod := Nat.mod_lt (cfg.seqLen + cfg.bc - 1) cfg.hBcPos
  have hmul : cfg.bc * ((cfg.seqLen + cfg.bc - 1) / cfg.bc) =
      ((cfg.seqLen + cfg.bc - 1) / cfg.bc) * cfg.bc := Nat.mul_comm cfg.bc _
  omega

/-- Tile count (`ceilDiv`) is monotonically non-decreasing in sequence length. -/
theorem tileCount_mono_seqLen {n₁ n₂ tileSize : Nat} (h : n₁ ≤ n₂) :
    ceilDiv n₁ tileSize ≤ ceilDiv n₂ tileSize := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

/-- Any local index inside a clamped tile yields a valid in-bounds global token index and local offset. -/
theorem tile_index_bounds {seqLen tileSize tileIdx localIdx : Nat}
    (hLocal : localIdx < tileLen seqLen tileSize tileIdx) :
    tileStart tileSize tileIdx + localIdx < seqLen ∧ localIdx < tileSize := by
  unfold tileLen at hLocal
  omega

/-- Causal block-skipping skips a KV tile if and only if `kvStart > qEnd`. -/
theorem causalSkip_iff (qEnd kvStart : Nat) :
    causalSkip qEnd kvStart = true ↔ kvStart > qEnd := by
  unfold causalSkip
  by_cases h : qEnd < kvStart
  · simp [h]
  · simp [h]

/-- Causal block-skipping soundness: every `(q, k)` pair in a skipped KV tile is strictly upper-triangular (`q < k`). -/
theorem causalSkip_strictly_upper {qEnd kvStart q k : Nat}
    (hSkip : causalSkip qEnd kvStart = true) (hq : q ≤ qEnd) (hk : kvStart ≤ k) :
    q < k := by
  have hlt : qEnd < kvStart := (causalSkip_iff qEnd kvStart).mp hSkip
  omega

/-- Any tile pair containing a diagonal position `i` (`i ≤ qEnd` and `kvStart ≤ i`) is never skipped. -/
theorem causalSkip_keeps_diagonal {qEnd kvStart i : Nat}
    (hq : i ≤ qEnd) (hk : kvStart ≤ i) :
    causalSkip qEnd kvStart = false := by
  unfold causalSkip
  have hnot : ¬ (qEnd < kvStart) := by omega
  simp [hnot]

/-- Online running-max update is monotonically non-decreasing (`m_old ≤ max m_old m_tile`). -/
theorem mergeRunningMax_ge_old (mOld mTile : Int) :
    mOld ≤ mergeRunningMax mOld mTile := by
  unfold mergeRunningMax
  omega

/-- Online running-max update dominates the incoming tile maximum (`m_tile ≤ max m_old m_tile`). -/
theorem mergeRunningMax_ge_tile (mOld mTile : Int) :
    mTile ≤ mergeRunningMax mOld mTile := by
  unfold mergeRunningMax
  omega

/-- Online running-max merge is associative across sequential KV tile reductions. -/
theorem mergeRunningMax_assoc (m₁ m₂ m₃ : Int) :
    mergeRunningMax (mergeRunningMax m₁ m₂) m₃ =
    mergeRunningMax m₁ (mergeRunningMax m₂ m₃) := by
  unfold mergeRunningMax
  omega

/-- SRAM tile workspace byte footprint is monotonically non-decreasing in `br`, `bc`, `headDim`, and `elemBytes`. -/
theorem sramBytes_mono {br₁ br₂ bc₁ bc₂ d₁ d₂ e₁ e₂ : Nat}
    (hBr : br₁ ≤ br₂) (hBc : bc₁ ≤ bc₂) (hD : d₁ ≤ d₂) (hE : e₁ ≤ e₂) :
    sramBytes br₁ bc₁ d₁ e₁ ≤ sramBytes br₂ bc₂ d₂ e₂ := by
  unfold sramBytes
  have h1 : br₁ * d₁ ≤ br₂ * d₂ := Nat.mul_le_mul hBr hD
  have h2 : 2 * bc₁ * d₁ ≤ 2 * bc₂ * d₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hBc) hD
  have h3 : br₁ * bc₁ ≤ br₂ * bc₂ := Nat.mul_le_mul hBr hBc
  exact Nat.mul_le_mul (by omega) hE

/-- Shrinking tile dimensions preserves the SRAM tile workspace capacity bound `sramBytes ≤ sramCap`. -/
theorem sramFits_of_le_cap {br₁ br₂ bc₁ bc₂ headDim elemBytes sramCap : Nat}
    (hBr : br₁ ≤ br₂) (hBc : bc₁ ≤ bc₂)
    (hFit : sramFits br₂ bc₂ headDim elemBytes sramCap) :
    sramFits br₁ bc₁ headDim elemBytes sramCap := by
  unfold sramFits at *
  have hMono : sramBytes br₁ bc₁ headDim elemBytes ≤ sramBytes br₂ bc₂ headDim elemBytes :=
    sramBytes_mono hBr hBc (Nat.le_refl headDim) (Nat.le_refl elemBytes)
  exact Nat.le_trans hMono hFit

end AprenderLean.Core.Attn
