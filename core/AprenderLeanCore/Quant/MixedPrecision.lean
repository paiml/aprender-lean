/-!
# AprenderLean.Core.Quant.MixedPrecision

Zero-Mathlib mixed-precision and block-scaled integer quantization invariants:
`Q4K`/`Q6K`/`FP8`/`NF4` super-block alignment, quantization range clipping and
monotonicity, dynamic loss-scale overflow/underflow guards and backoff/growth
monotonicity, integer dequantization roundtrip error bounds, and bit-packing
byte-size conservation (`PV-QUANT-001`).
-/

namespace AprenderLean.Core.Quant

/-- Mixed-precision and block-scaled quantization schemes (`Q4K`, `Q6K`, `FP8`, `NF4`). -/
inductive MixedPrecisionScheme where
  | q4k
  | q6k
  | fp8
  | nf4
  deriving DecidableEq, Repr

/-- Number of scalar elements per quantization super-block for each scheme. -/
def superBlockElems : MixedPrecisionScheme → Nat
  | .q4k => 256
  | .q6k => 256
  | .fp8 => 32
  | .nf4 => 64

/-- Encoded byte size per quantization super-block (payload plus scale metadata). -/
def superBlockBytes : MixedPrecisionScheme → Nat
  | .q4k => 144
  | .q6k => 210
  | .fp8 => 36
  | .nf4 => 34

/-- Round element count `n` up to the nearest multiple of `blockElems`. -/
def alignToSuperBlock (n blockElems : Nat) : Nat :=
  ((n + blockElems - 1) / blockElems) * blockElems

/-- Clip a quantized integer value `x` into the closed interval `[lo, hi]`. -/
def clipQuant (lo hi x : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- Dynamic loss-scaling configuration with positive bounds and step factors. -/
structure LossScaleConfig where
  minScale : Nat
  maxScale : Nat
  growthFactor : Nat
  backoffDivisor : Nat
  hMinPos : 0 < minScale
  hMinLeMax : minScale ≤ maxScale
  hGrowthGe : 1 ≤ growthFactor
  hBackoffPos : 0 < backoffDivisor

/-- Back off the dynamic loss scale on gradient overflow, guarded against underflow below `minScale`. -/
def backoffLossScale (cfg : LossScaleConfig) (scale : Nat) : Nat :=
  max cfg.minScale (scale / cfg.backoffDivisor)

/-- Grow the dynamic loss scale after healthy steps, guarded against overflow above `maxScale`. -/
def growLossScale (cfg : LossScaleConfig) (scale : Nat) : Nat :=
  min cfg.maxScale (scale * cfg.growthFactor)

/-- Single dynamic loss-scale update step selecting backoff on overflow or growth otherwise. -/
def stepLossScale (cfg : LossScaleConfig) (scale : Nat) (hasOverflow : Bool) : Nat :=
  if hasOverflow then backoffLossScale cfg scale else growLossScale cfg scale

/-- Integer quantization by positive step `scale` via Euclidean division. -/
def quantizeInt (x : Int) (scale : Nat) : Int :=
  x / (scale : Int)

/-- Integer dequantization reconstructing `q * scale`. -/
def dequantizeInt (q : Int) (scale : Nat) : Int :=
  q * (scale : Int)

/-- Byte count required to pack `numElems` elements of `bitsPerElem` bits each. -/
def packedPayloadBytes (numElems bitsPerElem : Nat) : Nat :=
  (numElems * bitsPerElem + 7) / 8

/-- Total encoded bytes for a bit-packed block with `scaleHeaderBytes` of scale metadata. -/
def packedBlockBytes (numElems bitsPerElem scaleHeaderBytes : Nat) : Nat :=
  scaleHeaderBytes + packedPayloadBytes numElems bitsPerElem

/-- Every supported mixed-precision scheme has strictly positive super-block elements and byte size. -/
theorem superBlock_geometry_pos : ∀ (s : MixedPrecisionScheme),
    0 < superBlockElems s ∧ 0 < superBlockBytes s
  | .q4k => by decide
  | .q6k => by decide
  | .fp8 => by decide
  | .nf4 => by decide

/-- Super-block alignment always covers at least the requested `n` elements when `0 < blockElems`. -/
theorem alignToSuperBlock_ge {n blockElems : Nat} (hb : 0 < blockElems) :
    n ≤ alignToSuperBlock n blockElems := by
  unfold alignToSuperBlock
  have hmod : (n + blockElems - 1) % blockElems < blockElems := Nat.mod_lt _ hb
  have hdiv :
      blockElems * ((n + blockElems - 1) / blockElems) + (n + blockElems - 1) % blockElems =
        n + blockElems - 1 :=
    Nat.div_add_mod (n + blockElems - 1) blockElems
  rw [Nat.mul_comm] at hdiv
  omega

/-- Super-block alignment always yields an exact multiple of `blockElems`. -/
theorem alignToSuperBlock_dvd (n blockElems : Nat) :
    blockElems ∣ alignToSuperBlock n blockElems := by
  unfold alignToSuperBlock
  exact Nat.dvd_mul_left blockElems ((n + blockElems - 1) / blockElems)

/-- Quantization range clipping stays within `[lo, hi]` whenever `lo ≤ hi`. -/
theorem clipQuant_in_range {lo hi x : Int} (h : lo ≤ hi) :
    lo ≤ clipQuant lo hi x ∧ clipQuant lo hi x ≤ hi := by
  unfold clipQuant
  split
  · exact ⟨Int.le_refl lo, h⟩
  · split
    · exact ⟨h, Int.le_refl hi⟩
    · omega

/-- Quantization range clipping is monotonically non-decreasing in its input `x`. -/
theorem clipQuant_mono {lo hi x y : Int} (h : lo ≤ hi) (hxy : x ≤ y) :
    clipQuant lo hi x ≤ clipQuant lo hi y := by
  unfold clipQuant
  split
  · split
    · omega
    · split <;> omega
  · split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

/-- Dynamic loss-scale backoff never underflows below `cfg.minScale`. -/
theorem backoffLossScale_ge_min (cfg : LossScaleConfig) (scale : Nat) :
    cfg.minScale ≤ backoffLossScale cfg scale :=
  Nat.le_max_left cfg.minScale (scale / cfg.backoffDivisor)

/-- Dynamic loss-scale backoff never increases `scale` when `cfg.minScale ≤ scale`. -/
theorem backoffLossScale_le_self (cfg : LossScaleConfig) {scale : Nat}
    (hGe : cfg.minScale ≤ scale) :
    backoffLossScale cfg scale ≤ scale := by
  unfold backoffLossScale
  have hdiv : scale / cfg.backoffDivisor ≤ scale := Nat.div_le_self scale cfg.backoffDivisor
  omega

/-- Dynamic loss-scale growth never overflows above `cfg.maxScale`. -/
theorem growLossScale_le_max (cfg : LossScaleConfig) (scale : Nat) :
    growLossScale cfg scale ≤ cfg.maxScale :=
  Nat.min_le_left cfg.maxScale (scale * cfg.growthFactor)

/-- Dynamic loss-scale growth never decreases `scale` when `scale ≤ cfg.maxScale`. -/
theorem growLossScale_ge_self (cfg : LossScaleConfig) {scale : Nat}
    (hLe : scale ≤ cfg.maxScale) :
    scale ≤ growLossScale cfg scale := by
  unfold growLossScale
  have hmul : scale ≤ scale * cfg.growthFactor := by
    calc
      scale = scale * 1 := (Nat.mul_one scale).symm
      _ ≤ scale * cfg.growthFactor := Nat.mul_le_mul_left scale cfg.hGrowthGe
  omega

/-- Every dynamic loss-scale step preserves the `[cfg.minScale, cfg.maxScale]` invariant. -/
theorem stepLossScale_in_bounds (cfg : LossScaleConfig) {scale : Nat}
    (hMin : cfg.minScale ≤ scale) (hMax : scale ≤ cfg.maxScale) (hasOverflow : Bool) :
    cfg.minScale ≤ stepLossScale cfg scale hasOverflow ∧
      stepLossScale cfg scale hasOverflow ≤ cfg.maxScale := by
  unfold stepLossScale
  cases hasOverflow with
  | true =>
    simp only [ite_true]
    exact ⟨backoffLossScale_ge_min cfg scale,
      Nat.le_trans (backoffLossScale_le_self cfg hMin) hMax⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨Nat.le_trans hMin (growLossScale_ge_self cfg hMax),
      growLossScale_le_max cfg scale⟩

/-- Integer quantization-dequantization roundtrip error lies in `[0, scale)` for any `0 < scale`. -/
theorem dequantize_quantize_error_bound (x : Int) {scale : Nat} (hs : 0 < scale) :
    0 ≤ x - dequantizeInt (quantizeInt x scale) scale ∧
      x - dequantizeInt (quantizeInt x scale) scale < (scale : Int) := by
  unfold dequantizeInt quantizeInt
  have hsPos : (0 : Int) < (scale : Int) := by omega
  have hsNe : (scale : Int) ≠ 0 := by omega
  have hEq : (scale : Int) * (x / (scale : Int)) + x % (scale : Int) = x :=
    Int.mul_ediv_add_emod x (scale : Int)
  have hRemNonneg : 0 ≤ x % (scale : Int) := Int.emod_nonneg x hsNe
  have hRemLt : x % (scale : Int) < (scale : Int) := Int.emod_lt_of_pos x hsPos
  have hComm : (x / (scale : Int)) * (scale : Int) = (scale : Int) * (x / (scale : Int)) :=
    Int.mul_comm _ _
  omega

/-- Exact bit-packing byte-size conservation when total payload bits are byte-aligned (`8 ∣ numElems * bitsPerElem`). -/
theorem packedBlockBytes_conservation {numElems bitsPerElem scaleHeaderBytes : Nat}
    (hAligned : 8 ∣ numElems * bitsPerElem) :
    packedPayloadBytes numElems bitsPerElem * 8 = numElems * bitsPerElem ∧
      packedBlockBytes numElems bitsPerElem scaleHeaderBytes * 8 =
        scaleHeaderBytes * 8 + numElems * bitsPerElem := by
  rcases hAligned with ⟨k, hk⟩
  unfold packedBlockBytes packedPayloadBytes
  rw [hk]
  have hdiv : (8 * k + 7) / 8 = k := by omega
  rw [hdiv]
  constructor
  · omega
  · rw [Nat.add_mul]
    omega

end AprenderLean.Core.Quant
