import AprenderLeanCore.Shape
import AprenderLeanCore.Quantize
import AprenderLeanCore.Indexing

/-!
# AprenderLean.Core.Tactics

Zero-Mathlib reusable Lean 4 tactic macros for natural-number bounds,
ceiling-division tiling, and flat-index arithmetic. Every macro is
exercised by kernel-checked `example` smoke tests below.
-/

namespace AprenderLeanCore.Tactics

/-- Close ceiling-division tiling and monotonicity goals, including raw
`((a + b - 1) / b) * b ≥ a` for symbolic `b : Nat` (`b > 0`). -/
macro "apl_ceil_div" : tactic =>
  `(tactic| first
    | exact AprenderLean.Core.ceilDiv_mul_ge (by omega)
    | exact AprenderLean.Core.ceilDiv_mono (by omega)
    | exact AprenderLean.Core.ceilDiv_mul_cancel (by omega)
    | (change AprenderLean.Core.ceilDiv _ _ * _ ≥ _; exact AprenderLean.Core.ceilDiv_mul_ge (by omega))
    | omega)

/-- Close 2D/3D flat-index and slice-bound goals. -/
macro "apl_index_omega" : tactic =>
  `(tactic| first
    | exact AprenderLean.Core.flatIdx2D_lt (by omega) (by omega)
    | exact AprenderLean.Core.flatIdx3D_lt (by omega) (by omega) (by omega)
    | exact AprenderLean.Core.slice_elem_lt (by omega) (by omega)
    | omega)

/-- Close integer clamp-bound and padded-capacity goals. -/
macro "apl_bounds" : tactic =>
  `(tactic| first
    | exact AprenderLean.Core.clampInt_bounds (by omega)
    | exact AprenderLean.Core.paddedElems_ge _ _
    | omega)

-- Kernel-checked smoke tests exercising every macro above.

example (a b : Nat) (hb : 0 < b) : AprenderLean.Core.ceilDiv a b * b ≥ a := by
  apl_ceil_div

example (a b : Nat) (hb : 0 < b) : ((a + b - 1) / b) * b ≥ a := by
  apl_ceil_div

example (r c rows cols : Nat) (hr : r < rows) (hc : c < cols) :
    AprenderLean.Core.flatIdx2D cols r c < rows * cols := by
  apl_index_omega

example (lo hi x : Int) (h : lo ≤ hi) :
    lo ≤ AprenderLean.Core.clampInt lo hi x ∧ AprenderLean.Core.clampInt lo hi x ≤ hi := by
  apl_bounds

example (f : AprenderLean.Core.QuantFormat) (n : Nat) :
    n ≤ AprenderLean.Core.paddedElems f n := by
  apl_bounds

end AprenderLeanCore.Tactics
