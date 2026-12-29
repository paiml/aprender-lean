import AprenderLeanCore.Shape
import AprenderLeanCore.Indexing

/-!
# AprenderLean.Core.Tile

Zero-dependency Lean 4 definitions and kernel-checked theorems for
1D and 2D loop tiling: full-block + tail partitioning, bounds elision
for tiled loops, disjoint tile injectivity, and 2D tiled flat-index
safety.
-/

namespace AprenderLean.Core

/-- Total number of tiles (`⌈n / tileSize⌉`) covering `n` elements. -/
def tileCount (n tileSize : Nat) : Nat :=
  ceilDiv n tileSize

/-- Number of full (unclamped) tiles of size `tileSize` within `n`. -/
def fullTiles (n tileSize : Nat) : Nat :=
  n / tileSize

/-- Length of the trailing partial tile (`n mod tileSize`). -/
def tailLen (n tileSize : Nat) : Nat :=
  n % tileSize

/-- Starting element offset of tile `tileIdx` with stride `tileSize`. -/
def tileStart (tileSize tileIdx : Nat) : Nat :=
  tileIdx * tileSize

/-- Clamped length of tile `tileIdx` within an extent of `n` elements. -/
def tileLen (n tileSize tileIdx : Nat) : Nat :=
  min tileSize (n - tileStart tileSize tileIdx)

/-- Full tiles plus the trailing partial tile partition `n` exactly. -/
theorem fullTiles_mul_add_tailLen (n tileSize : Nat) :
    fullTiles n tileSize * tileSize + tailLen n tileSize = n := by
  unfold fullTiles tailLen
  rw [Nat.mul_comm]
  exact Nat.div_add_mod n tileSize

/-- The trailing partial tile is strictly shorter than `tileSize` when `tileSize > 0`. -/
theorem tailLen_lt {n tileSize : Nat} (ht : 0 < tileSize) :
    tailLen n tileSize < tileSize :=
  Nat.mod_lt n ht

/-- Every full tile is accounted for in `tileCount`. -/
theorem fullTiles_le_tileCount {n tileSize : Nat} (ht : 0 < tileSize) :
    fullTiles n tileSize ≤ tileCount n tileSize := by
  unfold fullTiles tileCount ceilDiv
  exact Nat.div_le_div_right (by omega)

/-- Tiled coverage: `tileCount n tileSize * tileSize ≥ n` whenever `tileSize > 0`. -/
theorem tileCount_mul_ge {n tileSize : Nat} (ht : 0 < tileSize) :
    n ≤ tileCount n tileSize * tileSize :=
  ceilDiv_mul_ge ht

/-- Bounds elision for full-tile inner loops: `tileIdx < fullTiles` and `localIdx < tileSize`
implies `tileStart + localIdx < n`. -/
theorem fullTile_elem_lt {n tileSize tileIdx localIdx : Nat}
    (ht : tileIdx < fullTiles n tileSize) (hl : localIdx < tileSize) :
    tileStart tileSize tileIdx + localIdx < n := by
  unfold tileStart fullTiles at *
  have h1 : (tileIdx + 1) * tileSize ≤ (n / tileSize) * tileSize :=
    Nat.mul_le_mul_right tileSize (Nat.succ_le_of_lt ht)
  have h2 : (n / tileSize) * tileSize ≤ n := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le n tileSize
  have h3 : (tileIdx + 1) * tileSize = tileIdx * tileSize + tileSize :=
    Nat.succ_mul tileIdx tileSize
  omega

/-- Bounds elision for the trailing tail loop: `localIdx < tailLen` implies
`tileStart tileSize (fullTiles n tileSize) + localIdx < n`. -/
theorem tail_elem_lt {n tileSize localIdx : Nat}
    (hl : localIdx < tailLen n tileSize) :
    tileStart tileSize (fullTiles n tileSize) + localIdx < n := by
  unfold tileStart
  have hpart := fullTiles_mul_add_tailLen n tileSize
  omega

/-- Unified clamped-tile bounds elision: any `localIdx < tileLen n tileSize tileIdx`
indexes strictly within `n`. -/
theorem tile_elem_lt {n tileSize tileIdx localIdx : Nat}
    (hl : localIdx < tileLen n tileSize tileIdx) :
    tileStart tileSize tileIdx + localIdx < n := by
  unfold tileLen at hl
  omega

/-- Every clamped tile has length at most `tileSize`. -/
theorem tileLen_le_tileSize (n tileSize tileIdx : Nat) :
    tileLen n tileSize tileIdx ≤ tileSize :=
  Nat.min_le_left _ _

/-- Disjoint tiles: equal global offsets within valid local indices imply identical
tile and local coordinates (safe for parallel tile writes). -/
theorem tile_index_injective {tileSize t₁ l₁ t₂ l₂ : Nat}
    (hl₁ : l₁ < tileSize) (hl₂ : l₂ < tileSize)
    (h : tileStart tileSize t₁ + l₁ = tileStart tileSize t₂ + l₂) :
    t₁ = t₂ ∧ l₁ = l₂ := by
  unfold tileStart at h
  exact flatIdx2D_injective hl₁ hl₂ h

/-- 2D tiled flat-index safety: valid local coordinates inside clamped 2D tiles
map strictly within `rows * cols`. -/
theorem tile2D_flatIdx_lt {rows cols tileR tileC tr tc lr lc : Nat}
    (hr : lr < tileLen rows tileR tr) (hc : lc < tileLen cols tileC tc) :
    flatIdx2D cols (tileStart tileR tr + lr) (tileStart tileC tc + lc) < rows * cols :=
  flatIdx2D_lt (tile_elem_lt hr) (tile_elem_lt hc)

end AprenderLean.Core
