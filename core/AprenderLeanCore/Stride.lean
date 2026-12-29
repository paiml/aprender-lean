import AprenderLeanCore.Indexing

/-!
# AprenderLean.Core.Stride

Zero-dependency Lean 4 definitions and kernel-checked theorems for
strided 1D/2D indexing, transposed layouts, and packed tile scratch
buffers: bounds elision and injectivity (disjoint writes).
-/

namespace AprenderLean.Core

/-- 1D strided element offset `base + i * stride`. -/
def stridedIdx (base stride i : Nat) : Nat :=
  base + i * stride

/-- 2D strided element offset `r * rowStride + c * colStride`. -/
def strided2D (rowStride colStride r c : Nat) : Nat :=
  r * rowStride + c * colStride

/-- Transposed 2D flat offset `(r, c) ↦ c * rows + r` (column-major / transposed layout). -/
def transposeIdx (rows r c : Nat) : Nat :=
  c * rows + r

/-- Packed tile scratch-buffer offset `((tr * tilesPerRow + tc) * tileElems) + localIdx`. -/
def packedTileIdx (tilesPerRow tileElems tr tc localIdx : Nat) : Nat :=
  (tr * tilesPerRow + tc) * tileElems + localIdx

theorem stridedIdx_zero (base stride : Nat) :
    stridedIdx base stride 0 = base := by
  simp [stridedIdx]

theorem stridedIdx_step (base stride i : Nat) :
    stridedIdx base stride (i + 1) = stridedIdx base stride i + stride := by
  unfold stridedIdx
  rw [Nat.succ_mul]
  omega

/-- Bounds elision for 1D strided loops: `i < n` and `base + n * stride ≤ cap` imply
`stridedIdx base stride i < cap` whenever `stride > 0`. -/
theorem stridedIdx_lt {base stride i n cap : Nat}
    (hi : i < n) (hs : 0 < stride) (hcap : base + n * stride ≤ cap) :
    stridedIdx base stride i < cap := by
  unfold stridedIdx
  have h1 : (i + 1) * stride ≤ n * stride :=
    Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h1
  omega

/-- Disjoint 1D strided writes: positive stride makes `stridedIdx` injective. -/
theorem stridedIdx_injective {base stride i j : Nat}
    (hs : 0 < stride) (h : stridedIdx base stride i = stridedIdx base stride j) :
    i = j := by
  unfold stridedIdx at h
  have hmul : i * stride = j * stride := by omega
  exact Nat.eq_of_mul_eq_mul_right hs hmul

/-- Bounds elision for 2D strided layouts with leading dimension `rowStride ≥ cols * colStride`. -/
theorem strided2D_lt {rows cols rowStride colStride r c cap : Nat}
    (hr : r < rows) (hc : c < cols) (hcs : 0 < colStride)
    (hrs : cols * colStride ≤ rowStride) (hcap : rows * rowStride ≤ cap) :
    strided2D rowStride colStride r c < cap := by
  unfold strided2D
  have hc1 : (c + 1) * colStride ≤ cols * colStride :=
    Nat.mul_le_mul_right colStride (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at hc1
  have hr1 : (r + 1) * rowStride ≤ rows * rowStride :=
    Nat.mul_le_mul_right rowStride (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at hr1
  omega

/-- Disjoint 2D strided writes: non-overlapping row stride makes `strided2D` injective. -/
theorem strided2D_injective {cols rowStride colStride r₁ c₁ r₂ c₂ : Nat}
    (hcs : 0 < colStride) (hc₁ : c₁ < cols) (hc₂ : c₂ < cols)
    (hrs : cols * colStride ≤ rowStride)
    (h : strided2D rowStride colStride r₁ c₁ = strided2D rowStride colStride r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  unfold strided2D at h
  have hb₁ : c₁ * colStride < rowStride := by
    have h1 : (c₁ + 1) * colStride ≤ cols * colStride :=
      Nat.mul_le_mul_right colStride (Nat.succ_le_of_lt hc₁)
    rw [Nat.succ_mul] at h1
    omega
  have hb₂ : c₂ * colStride < rowStride := by
    have h2 : (c₂ + 1) * colStride ≤ cols * colStride :=
      Nat.mul_le_mul_right colStride (Nat.succ_le_of_lt hc₂)
    rw [Nat.succ_mul] at h2
    omega
  have hrc := flatIdx2D_injective hb₁ hb₂ h
  exact ⟨hrc.1, Nat.eq_of_mul_eq_mul_right hcs hrc.2⟩

/-- Bounds elision for transposed 2D writes into a `cols * rows` buffer. -/
theorem transposeIdx_lt {rows cols r c : Nat} (hr : r < rows) (hc : c < cols) :
    transposeIdx rows r c < cols * rows :=
  flatIdx2D_lt hc hr

/-- Disjoint transposed writes: `transposeIdx` is injective for valid row indices. -/
theorem transposeIdx_injective {rows r₁ c₁ r₂ c₂ : Nat}
    (hr₁ : r₁ < rows) (hr₂ : r₂ < rows)
    (h : transposeIdx rows r₁ c₁ = transposeIdx rows r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  have hcr := flatIdx2D_injective hr₁ hr₂ h
  exact ⟨hcr.2, hcr.1⟩

/-- Bounds elision for packed tile scratch buffers of size `tileRows * tilesPerRow * tileElems`. -/
theorem packedTileIdx_lt {tileRows tilesPerRow tileElems tr tc localIdx : Nat}
    (htr : tr < tileRows) (htc : tc < tilesPerRow) (hl : localIdx < tileElems) :
    packedTileIdx tilesPerRow tileElems tr tc localIdx < tileRows * tilesPerRow * tileElems :=
  flatIdx2D_lt (flatIdx2D_lt htr htc) hl

/-- Disjoint packed tile writes: equal scratch offsets imply identical tile and local coordinates. -/
theorem packedTileIdx_injective {tilesPerRow tileElems tr₁ tc₁ l₁ tr₂ tc₂ l₂ : Nat}
    (htc₁ : tc₁ < tilesPerRow) (htc₂ : tc₂ < tilesPerRow)
    (hl₁ : l₁ < tileElems) (hl₂ : l₂ < tileElems)
    (h : packedTileIdx tilesPerRow tileElems tr₁ tc₁ l₁ =
         packedTileIdx tilesPerRow tileElems tr₂ tc₂ l₂) :
    tr₁ = tr₂ ∧ tc₁ = tc₂ ∧ l₁ = l₂ := by
  have houter := flatIdx2D_injective hl₁ hl₂ h
  have htile := flatIdx2D_injective htc₁ htc₂ houter.1
  exact ⟨htile.1, htile.2, houter.2⟩

end AprenderLean.Core
