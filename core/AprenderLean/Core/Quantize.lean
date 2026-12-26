import AprenderLean.Core.Shape

/-!
# AprenderLean.Core.Quantize

Zero-dependency Lean 4 definitions and kernel-checked theorems for block and
super-block quantization layouts (`Q4_0`, `Q4_K`, `Q6_K`, `FP8`), padded row
counts, byte sizes, and integer clamping bounds.
-/

namespace AprenderLean.Core

/-- Canonical sovereign quantization formats. -/
inductive QuantFormat where
  | q4_0
  | q4_k
  | q6_k
  | fp8
  deriving DecidableEq, Repr

/-- Number of scalar elements per quantization block / super-block. -/
def QuantFormat.blockSize : QuantFormat → Nat
  | .q4_0 => 32
  | .q4_k => 256
  | .q6_k => 256
  | .fp8 => 1

/-- Encoded byte size per quantization block / super-block (GGUF / APR layout). -/
def QuantFormat.blockBytes : QuantFormat → Nat
  | .q4_0 => 18
  | .q4_k => 144
  | .q6_k => 210
  | .fp8 => 1

theorem QuantFormat.blockSize_pos : ∀ (f : QuantFormat), 0 < f.blockSize
  | .q4_0 => by decide
  | .q4_k => by decide
  | .q6_k => by decide
  | .fp8 => by decide

theorem QuantFormat.blockBytes_pos : ∀ (f : QuantFormat), 0 < f.blockBytes
  | .q4_0 => by decide
  | .q4_k => by decide
  | .q6_k => by decide
  | .fp8 => by decide

/-- Number of blocks required to store `n` elements in format `f`. -/
def numBlocks (f : QuantFormat) (n : Nat) : Nat :=
  ceilDiv n f.blockSize

/-- Total padded element capacity of `numBlocks f n` blocks. -/
def paddedElems (f : QuantFormat) (n : Nat) : Nat :=
  numBlocks f n * f.blockSize

/-- Total encoded byte size for `n` elements in format `f`. -/
def encodedBytes (f : QuantFormat) (n : Nat) : Nat :=
  numBlocks f n * f.blockBytes

/-- Padded element capacity always covers all `n` input elements. -/
theorem paddedElems_ge (f : QuantFormat) (n : Nat) : n ≤ paddedElems f n :=
  ceilDiv_mul_ge (QuantFormat.blockSize_pos f)

/-- Encoded byte count is monotone in element count. -/
theorem encodedBytes_mono (f : QuantFormat) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    encodedBytes f n₁ ≤ encodedBytes f n₂ :=
  Nat.mul_le_mul_right f.blockBytes (ceilDiv_mono h)

/-- A non-empty tensor requires strictly positive encoded bytes. -/
theorem encodedBytes_pos (f : QuantFormat) {n : Nat} (hn : 0 < n) :
    0 < encodedBytes f n := by
  have hcov : 0 < numBlocks f n * f.blockSize := Nat.lt_of_lt_of_le hn (paddedElems_ge f n)
  have hnb : 0 < numBlocks f n := by
    cases h : numBlocks f n with
    | zero => rw [h] at hcov; simp at hcov
    | succ _ => exact Nat.succ_pos _
  exact Nat.mul_pos hnb (QuantFormat.blockBytes_pos f)

/-- Integer clamping into `[lo, hi]`. -/
def clampInt (lo hi x : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- `clampInt lo hi x` stays within `[lo, hi]` whenever `lo ≤ hi`. -/
theorem clampInt_bounds {lo hi x : Int} (h : lo ≤ hi) :
    lo ≤ clampInt lo hi x ∧ clampInt lo hi x ≤ hi := by
  unfold clampInt
  split
  · exact ⟨Int.le_refl lo, h⟩
  · split
    · exact ⟨h, Int.le_refl hi⟩
    · omega

/-- `clampInt` is idempotent whenever `lo ≤ hi`. -/
theorem clampInt_idempotent {lo hi x : Int} (h : lo ≤ hi) :
    clampInt lo hi (clampInt lo hi x) = clampInt lo hi x := by
  have ⟨hlo, hhi⟩ := clampInt_bounds (x := x) h
  unfold clampInt
  split <;> try omega
  split <;> omega

end AprenderLean.Core
