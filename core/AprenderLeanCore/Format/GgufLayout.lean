/-!
# AprenderLean.Core.Format.GgufLayout

Zero-Mathlib formalization of GGUF v3 binary tensor layout (`PV-GGUF-001`):
- Alignment padding (`ggufPadOffset`): divisibility, non-contraction,
  bounded overshoot (`< align`), idempotence, and monotonicity.
- Sequential tensor placement (`nextTensorOffset`): strict monotonicity for
  non-empty tensors, disjoint intervals, and alignment preservation.
- Zero-copy `mmap` slice safety (`TensorSlice`): per-byte bounds safety,
  sub-slice bounds preservation, and disjointness of consecutive tensor slices.
-/

namespace AprenderLean.Core.Format

/-- Pad `offset` up to the next multiple of `align` (returns `offset` when `align = 0`). -/
def ggufPadOffset (offset align : Nat) : Nat :=
  if align = 0 then offset else ((offset + align - 1) / align) * align

/-- Next aligned tensor data offset immediately following a tensor of size `tensorBytes`
starting at `curOffset`. -/
def nextTensorOffset (curOffset tensorBytes align : Nat) : Nat :=
  ggufPadOffset (curOffset + tensorBytes) align

/-- Descriptor for a zero-copy `mmap` tensor byte slice inside a GGUF file. -/
structure TensorSlice where
  /-- Byte offset of the GGUF tensor data section within the file. -/
  dataBase : Nat
  /-- Relative byte offset of the tensor within the tensor data section. -/
  relOffset : Nat
  /-- Byte length of the tensor payload. -/
  byteLen : Nat
  /-- Total size of the mapped GGUF file in bytes. -/
  fileBytes : Nat
  deriving DecidableEq, Repr

/-- A `TensorSlice` is in bounds when its entire byte span fits inside `fileBytes`. -/
def TensorSlice.inBounds (s : TensorSlice) : Prop :=
  s.dataBase + s.relOffset + s.byteLen ≤ s.fileBytes

/-- Absolute byte address of element index `i` within a `TensorSlice`. -/
def TensorSlice.byteAddr (s : TensorSlice) (i : Nat) : Nat :=
  s.dataBase + s.relOffset + i

/-- Sub-slice starting at relative byte offset `subOff` with length `subLen`. -/
def TensorSlice.subSlice (s : TensorSlice) (subOff subLen : Nat) : TensorSlice :=
  { dataBase := s.dataBase
    relOffset := s.relOffset + subOff
    byteLen := subLen
    fileBytes := s.fileBytes }

/-- Padded offset never moves backwards (`offset ≤ ggufPadOffset offset align`). -/
theorem ggufPadOffset_ge {offset align : Nat} (ha : 0 < align) :
    offset ≤ ggufPadOffset offset align := by
  unfold ggufPadOffset
  have hne : align ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  have hmod := Nat.div_add_mod (offset + align - 1) align
  have hlt : (offset + align - 1) % align < align := Nat.mod_lt _ ha
  have hcomm : ((offset + align - 1) / align) * align =
      align * ((offset + align - 1) / align) := Nat.mul_comm _ _
  omega

/-- Padded offset is always a multiple of any positive alignment `align`. -/
theorem ggufPadOffset_dvd {offset align : Nat} (ha : 0 < align) :
    align ∣ ggufPadOffset offset align := by
  unfold ggufPadOffset
  have hne : align ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  exact ⟨(offset + align - 1) / align, Nat.mul_comm _ _⟩

/-- Padding overshoot is strictly less than `align`. -/
theorem ggufPadOffset_lt_add {offset align : Nat} (ha : 0 < align) :
    ggufPadOffset offset align < offset + align := by
  unfold ggufPadOffset
  have hne : align ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  have hle : ((offset + align - 1) / align) * align ≤ offset + align - 1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (offset + align - 1) align
  omega

/-- Already-aligned offsets are fixed points of `ggufPadOffset`. -/
theorem ggufPadOffset_eq_self_of_dvd {offset align : Nat} (ha : 0 < align)
    (hdvd : align ∣ offset) :
    ggufPadOffset offset align = offset := by
  rcases hdvd with ⟨k, rfl⟩
  unfold ggufPadOffset
  have hne : align ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  have hrew : align * k + align - 1 = (align - 1) + align * k := by omega
  rw [hrew, Nat.add_mul_div_left (align - 1) k ha]
  have hzero : (align - 1) / align = 0 := Nat.div_eq_of_lt (by omega)
  rw [hzero, Nat.zero_add, Nat.mul_comm]

/-- Padding an already-padded offset is idempotent. -/
theorem ggufPadOffset_idempotent {offset align : Nat} (ha : 0 < align) :
    ggufPadOffset (ggufPadOffset offset align) align = ggufPadOffset offset align :=
  ggufPadOffset_eq_self_of_dvd ha (ggufPadOffset_dvd ha)

/-- Alignment padding preserves offset ordering. -/
theorem ggufPadOffset_mono {o₁ o₂ align : Nat} (ha : 0 < align) (h : o₁ ≤ o₂) :
    ggufPadOffset o₁ align ≤ ggufPadOffset o₂ align := by
  unfold ggufPadOffset
  have hne : align ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  exact Nat.mul_le_mul_right align (Nat.div_le_div_right (by omega))

/-- Sequential tensor placement leaves disjoint, non-overlapping intervals:
the next tensor starts at or after the end of the current tensor. -/
theorem nextTensorOffset_disjoint {curOffset tensorBytes align : Nat} (ha : 0 < align) :
    curOffset + tensorBytes ≤ nextTensorOffset curOffset tensorBytes align := by
  unfold nextTensorOffset
  exact ggufPadOffset_ge ha

/-- Any non-empty tensor strictly advances the sequential placement cursor. -/
theorem nextTensorOffset_strict_mono {curOffset tensorBytes align : Nat}
    (ha : 0 < align) (hb : 0 < tensorBytes) :
    curOffset < nextTensorOffset curOffset tensorBytes align := by
  have hdisj := nextTensorOffset_disjoint ha (curOffset := curOffset) (tensorBytes := tensorBytes)
  omega

/-- The next tensor offset is always aligned to `align`. -/
theorem nextTensorOffset_dvd {curOffset tensorBytes align : Nat} (ha : 0 < align) :
    align ∣ nextTensorOffset curOffset tensorBytes align := by
  unfold nextTensorOffset
  exact ggufPadOffset_dvd ha

/-- Zero-copy `mmap` safety: if a `TensorSlice` is in bounds, every byte index
`i < s.byteLen` resolves to an absolute address strictly within `s.fileBytes`. -/
theorem tensorSlice_byteAddr_lt {s : TensorSlice} {i : Nat}
    (hb : s.inBounds) (hi : i < s.byteLen) :
    s.byteAddr i < s.fileBytes := by
  unfold TensorSlice.inBounds TensorSlice.byteAddr at *
  omega

/-- Sub-slicing preserves `mmap` bounds whenever `subOff + subLen ≤ s.byteLen`. -/
theorem tensorSlice_subSlice_inBounds {s : TensorSlice} {subOff subLen : Nat}
    (hb : s.inBounds) (hsub : subOff + subLen ≤ s.byteLen) :
    (s.subSlice subOff subLen).inBounds := by
  unfold TensorSlice.inBounds TensorSlice.subSlice at *
  dsimp only
  omega

/-- Consecutive tensors placed via `nextTensorOffset` in the same data section
occupy strictly disjoint byte addresses in the mapped file. -/
theorem tensorSlice_consecutive_disjoint {s₁ s₂ : TensorSlice} {align i j : Nat}
    (ha : 0 < align) (hi : i < s₁.byteLen)
    (hbase : s₂.dataBase = s₁.dataBase)
    (hnext : s₂.relOffset = nextTensorOffset s₁.relOffset s₁.byteLen align) :
    s₁.byteAddr i < s₂.byteAddr j := by
  have hdisj := nextTensorOffset_disjoint ha
    (curOffset := s₁.relOffset) (tensorBytes := s₁.byteLen)
  unfold TensorSlice.byteAddr
  omega

end AprenderLean.Core.Format
