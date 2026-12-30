import AprenderLeanCore.Quantize

set_option autoImplicit false

/-!
# Transducer LoRA Identity, Speaker Isolation & Quantized Byte Budgets (`WAPR-TDT-002`, whisper.apr#249)

Formalizes the integer/scaled rank-`r` LoRA linear forward pass and quantized
byte-budget bounds composing with `AprenderLean.Core.QuantFormat` and `numBlocks`:
- `lora_zero_up_eq_base`, `lora_zero_down_eq_base`, `lora_zero_scale_eq_base`:
  zero-initialized adapter weights or zero scale preserve the frozen base output.
- `lora_speaker_isolation`: distinct speaker adapters produce independent deltas.
- `loraRankForward_zero_up_eq_base`, `loraRankForward_zero_scale_eq_base`, and
  `loraRankForward_speaker_isolation`: rank-`r` generalizations over `List Int`.
- `loraQuantBytes_q4k_pos`, `loraQuantBytes_q40_pos`: non-empty `Q4_K`/`Q4_0`
  LoRA adapters occupy strictly positive encoded bytes.
- `loraQuantBytes_mono_rank`, `loraQuantBytes_mono_dims`,
  `totalModelBytes_mono_rank`: quantized byte budgets are monotone in rank and
  layer dimensions.
-/

namespace AprenderLean.Core.Speech

/-- Scalar integer-scaled LoRA linear forward pass: `base + scale * (down * up)`. -/
def loraForward (base down up scale : Int) : Int :=
  base + scale * (down * up)

/-- Zero-init identity at step 0: when `up = 0`, LoRA output equals the frozen `base`. -/
theorem lora_zero_up_eq_base (base down up scale : Int) (hup : up = 0) :
    loraForward base down up scale = base := by
  subst hup
  unfold loraForward
  rw [Int.mul_zero down, Int.mul_zero scale, Int.add_zero base]

/-- Zero `down` projection preserves the frozen `base` output. -/
theorem lora_zero_down_eq_base (base down up scale : Int) (hdown : down = 0) :
    loraForward base down up scale = base := by
  subst hdown
  unfold loraForward
  rw [Int.zero_mul up, Int.mul_zero scale, Int.add_zero base]

/-- Zero scaling factor preserves the frozen `base` output. -/
theorem lora_zero_scale_eq_base (base down up scale : Int) (hscale : scale = 0) :
    loraForward base down up scale = base := by
  subst hscale
  unfold loraForward
  rw [Int.zero_mul (down * up), Int.add_zero base]

/-- Speaker isolation: distinct speaker adapters `(down1, up1)` and `(down2, up2)`
sharing frozen `base` produce independent deltas `s * (down_i * up_i)`. -/
theorem lora_speaker_isolation (base down1 up1 down2 up2 s : Int) :
    loraForward base down1 up1 s - base = s * (down1 * up1) ∧
    loraForward base down2 up2 s - base = s * (down2 * up2) := by
  unfold loraForward
  constructor <;> omega

/-- Sum of rank-`r` LoRA outer-product contributions `∑_i down_i * up_i`. -/
def loraRankDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | d :: ds, u :: us => d * u + loraRankDot ds us

/-- Rank-`r` integer-scaled LoRA linear forward pass `base + scale * ∑_i down_i * up_i`. -/
def loraRankForward (base : Int) (down up : List Int) (scale : Int) : Int :=
  base + scale * loraRankDot down up

theorem loraRankDot_all_zero_up :
    ∀ (down up : List Int), (∀ u ∈ up, u = 0) → loraRankDot down up = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, u :: us, hzero => by
    simp only [loraRankDot]
    have hu : u = 0 := hzero u (List.Mem.head us)
    have hus : ∀ x ∈ us, x = 0 := fun x hx => hzero x (List.Mem.tail u hx)
    rw [hu, Int.mul_zero d, loraRankDot_all_zero_up ds us hus, Int.add_zero 0]

/-- Rank-`r` zero-init identity at step 0: all-zero `up` preserves `base`. -/
theorem loraRankForward_zero_up_eq_base (base : Int) (down up : List Int) (scale : Int)
    (hzero : ∀ u ∈ up, u = 0) :
    loraRankForward base down up scale = base := by
  unfold loraRankForward
  rw [loraRankDot_all_zero_up down up hzero, Int.mul_zero scale, Int.add_zero base]

/-- Rank-`r` zero scaling preserves `base`. -/
theorem loraRankForward_zero_scale_eq_base (base : Int) (down up : List Int) (scale : Int)
    (hscale : scale = 0) :
    loraRankForward base down up scale = base := by
  subst hscale
  unfold loraRankForward
  rw [Int.zero_mul (loraRankDot down up), Int.add_zero base]

/-- Rank-`r` speaker isolation: distinct speaker adapters produce independent deltas. -/
theorem loraRankForward_speaker_isolation (base : Int)
    (down1 up1 down2 up2 : List Int) (scale : Int) :
    loraRankForward base down1 up1 scale - base = scale * loraRankDot down1 up1 ∧
    loraRankForward base down2 up2 scale - base = scale * loraRankDot down2 up2 := by
  unfold loraRankForward
  constructor <;> omega

/-- Total scalar parameter count for a rank-`r` LoRA pair `(inDim × r)` + `(r × outDim)`. -/
def loraAdapterElems (inDim outDim rank : Nat) : Nat :=
  rank * (inDim + outDim)

/-- Quantized byte size for a rank-`r` LoRA adapter under `AprenderLean.Core.QuantFormat`. -/
def loraQuantBytes (f : QuantFormat) (inDim outDim rank : Nat) : Nat :=
  encodedBytes f (loraAdapterElems inDim outDim rank)

/-- Unfolding identity relating `loraQuantBytes` directly to `numBlocks`. -/
theorem loraQuantBytes_eq_numBlocks (f : QuantFormat) (inDim outDim rank : Nat) :
    loraQuantBytes f inDim outDim rank =
      numBlocks f (loraAdapterElems inDim outDim rank) * f.blockBytes :=
  rfl

/-- Any non-empty `Q4_K` LoRA adapter occupies strictly positive encoded bytes. -/
theorem loraQuantBytes_q4k_pos (inDim outDim rank : Nat)
    (hrank : 0 < rank) (hdim : 0 < inDim + outDim) :
    0 < loraQuantBytes QuantFormat.q4_k inDim outDim rank :=
  encodedBytes_pos QuantFormat.q4_k (Nat.mul_pos hrank hdim)

/-- Any non-empty `Q4_0` LoRA adapter occupies strictly positive encoded bytes. -/
theorem loraQuantBytes_q40_pos (inDim outDim rank : Nat)
    (hrank : 0 < rank) (hdim : 0 < inDim + outDim) :
    0 < loraQuantBytes QuantFormat.q4_0 inDim outDim rank :=
  encodedBytes_pos QuantFormat.q4_0 (Nat.mul_pos hrank hdim)

/-- Quantized LoRA byte budget is monotone in adapter rank. -/
theorem loraQuantBytes_mono_rank (f : QuantFormat) (inDim outDim : Nat) {r₁ r₂ : Nat}
    (hr : r₁ ≤ r₂) :
    loraQuantBytes f inDim outDim r₁ ≤ loraQuantBytes f inDim outDim r₂ :=
  encodedBytes_mono f (Nat.mul_le_mul_right (inDim + outDim) hr)

/-- Quantized LoRA byte budget is monotone in projection dimensions. -/
theorem loraQuantBytes_mono_dims (f : QuantFormat) (rank : Nat)
    {in₁ in₂ out₁ out₂ : Nat} (hin : in₁ ≤ in₂) (hout : out₁ ≤ out₂) :
    loraQuantBytes f in₁ out₁ rank ≤ loraQuantBytes f in₂ out₂ rank :=
  encodedBytes_mono f (Nat.mul_le_mul_left rank (Nat.add_le_add hin hout))

/-- Combined quantized byte footprint of a frozen base model plus one LoRA adapter. -/
def totalModelBytes (f : QuantFormat) (baseElems inDim outDim rank : Nat) : Nat :=
  encodedBytes f baseElems + loraQuantBytes f inDim outDim rank

/-- Combined quantized byte footprint is monotone in adapter rank. -/
theorem totalModelBytes_mono_rank (f : QuantFormat) (baseElems inDim outDim : Nat)
    {r₁ r₂ : Nat} (hr : r₁ ≤ r₂) :
    totalModelBytes f baseElems inDim outDim r₁ ≤ totalModelBytes f baseElems inDim outDim r₂ :=
  Nat.add_le_add_left (loraQuantBytes_mono_rank f inDim outDim hr) (encodedBytes f baseElems)

end AprenderLean.Core.Speech
