set_option autoImplicit false

/-!
# TDT Greedy Decoding Termination & Progress (`WAPR-TDT-001`, whisper.apr#248)

Formalizes the greedy decoding state transition used by `whisper.apr`
Token-and-Duration Transducer (`TdtDecoder::decode_greedy`):
- `tdt_step_frame_le_total`: frame index never exceeds `totalFrames`.
- `tdt_step_frame_mono`: frame index is monotonically non-decreasing.
- `tdt_blank_strict_progress`: blank predictions strictly advance the frame index.
- `tdt_step_sym_lt_maxSym`: per-frame symbol counter stays strictly below `maxSym`.
- `tdt_measure_decreases`: scalar termination measure strictly decreases on every
  valid step, guaranteeing finite termination in at most
  `totalFrames * maxSym + maxSym` steps.
-/

namespace AprenderLean.Core.Speech

/-- Single greedy decoding step for a Token-and-Duration Transducer (TDT).
Matches `TdtDecoder::decode_greedy`:
- Blank prediction advances by `max 1 dur` frames (clamped to `totalFrames`)
  and resets `symCount` to `0`.
- Non-blank with `dur > 0` advances by `dur` frames (clamped to `totalFrames`)
  and resets `symCount` to `0`.
- Non-blank with `dur = 0` and `symCount + 1 < maxSym` stays on `frame`
  and increments `symCount`.
- Non-blank with `dur = 0` and `symCount + 1 ≥ maxSym` forces a 1-frame advance
  (clamped to `totalFrames`) and resets `symCount` to `0`. -/
def tdtStepState (totalFrames maxSym frame symCount : Nat) (isBlank : Bool) (dur : Nat) :
    Nat × Nat :=
  if isBlank then
    (min totalFrames (frame + max 1 dur), 0)
  else if 0 < dur then
    (min totalFrames (frame + dur), 0)
  else if symCount + 1 < maxSym then
    (frame, symCount + 1)
  else
    (min totalFrames (frame + 1), 0)

/-- Frame index never exceeds `totalFrames`. -/
theorem tdt_step_frame_le_total (totalFrames maxSym frame symCount : Nat)
    (isBlank : Bool) (dur : Nat) (hframe : frame ≤ totalFrames) :
    (tdtStepState totalFrames maxSym frame symCount isBlank dur).1 ≤ totalFrames := by
  unfold tdtStepState
  split
  · dsimp only; omega
  · split
    · dsimp only; omega
    · split
      · dsimp only; omega
      · dsimp only; omega

/-- Frame index is monotonically non-decreasing while `frame ≤ totalFrames`. -/
theorem tdt_step_frame_mono (totalFrames maxSym frame symCount : Nat)
    (isBlank : Bool) (dur : Nat) (hframe : frame ≤ totalFrames) :
    frame ≤ (tdtStepState totalFrames maxSym frame symCount isBlank dur).1 := by
  unfold tdtStepState
  split
  · dsimp only; omega
  · split
    · dsimp only; omega
    · split
      · dsimp only; omega
      · dsimp only; omega

/-- Blank predictions strictly advance the frame index while `frame < totalFrames`. -/
theorem tdt_blank_strict_progress (totalFrames maxSym frame symCount dur : Nat)
    (hframe : frame < totalFrames) :
    frame < (tdtStepState totalFrames maxSym frame symCount true dur).1 := by
  unfold tdtStepState
  simp only [ite_true]
  omega

/-- Per-frame symbol counter remains strictly below `maxSym` whenever `0 < maxSym`. -/
theorem tdt_step_sym_lt_maxSym (totalFrames maxSym frame symCount : Nat)
    (isBlank : Bool) (dur : Nat) (hmax : 0 < maxSym) :
    (tdtStepState totalFrames maxSym frame symCount isBlank dur).2 < maxSym := by
  unfold tdtStepState
  split
  · dsimp only; omega
  · split
    · dsimp only; omega
    · split
      · dsimp only; omega
      · dsimp only; omega

/-- Scalar termination measure for TDT greedy decoding. -/
def tdtMeasure (totalFrames maxSym frame symCount : Nat) : Nat :=
  (totalFrames - frame) * maxSym + (maxSym - symCount)

private theorem tdt_measure_lt_of_frame_advance (totalFrames maxSym frame symCount nextFrame : Nat)
    (hadv : frame + 1 ≤ nextFrame) (hle : nextFrame ≤ totalFrames) (hsym : symCount < maxSym) :
    tdtMeasure totalFrames maxSym nextFrame 0 < tdtMeasure totalFrames maxSym frame symCount := by
  unfold tdtMeasure
  have hsub : totalFrames - nextFrame + 1 ≤ totalFrames - frame := by omega
  have hmul : (totalFrames - nextFrame + 1) * maxSym ≤ (totalFrames - frame) * maxSym :=
    Nat.mul_le_mul_right maxSym hsub
  have hmul_eq : (totalFrames - nextFrame + 1) * maxSym =
      (totalFrames - nextFrame) * maxSym + maxSym :=
    Nat.succ_mul (totalFrames - nextFrame) maxSym
  omega

/-- Guaranteed finite termination: `tdtMeasure` strictly decreases on every valid greedy step. -/
theorem tdt_measure_decreases (totalFrames maxSym frame symCount : Nat)
    (isBlank : Bool) (dur : Nat)
    (hframe : frame < totalFrames) (hsym : symCount < maxSym) :
    let next := tdtStepState totalFrames maxSym frame symCount isBlank dur
    tdtMeasure totalFrames maxSym next.1 next.2 < tdtMeasure totalFrames maxSym frame symCount := by
  dsimp only
  unfold tdtStepState
  split
  · dsimp only
    exact tdt_measure_lt_of_frame_advance totalFrames maxSym frame symCount
      (min totalFrames (frame + max 1 dur)) (by omega) (by omega) hsym
  · split
    · dsimp only
      exact tdt_measure_lt_of_frame_advance totalFrames maxSym frame symCount
        (min totalFrames (frame + dur)) (by omega) (by omega) hsym
    · split
      · unfold tdtMeasure; dsimp only; omega
      · dsimp only
        exact tdt_measure_lt_of_frame_advance totalFrames maxSym frame symCount
          (min totalFrames (frame + 1)) (by omega) (by omega) hsym

end AprenderLean.Core.Speech
