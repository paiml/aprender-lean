import AprenderLean.Core.Shape
import AprenderLean.Core.Indexing

/-!
# AprenderLean.Core.Tactics

Zero-Mathlib reusable Lean 4 tactic macros for natural-number bounds,
ceiling-division tiling, and flat-index arithmetic.
-/

namespace AprenderLean.Core.Tactics

/-- Close ceiling-division tiling and monotonicity goals. -/
macro "apl_ceil_div" : tactic =>
  `(tactic| first
    | exact AprenderLean.Core.ceilDiv_mul_ge (by omega)
    | exact AprenderLean.Core.ceilDiv_mono (by omega)
    | exact AprenderLean.Core.ceilDiv_mul_cancel (by omega)
    | omega)

/-- Close 2D/3D flat-index and slice-bound goals. -/
macro "apl_index_omega" : tactic =>
  `(tactic| first
    | exact AprenderLean.Core.flatIdx2D_lt (by omega) (by omega)
    | exact AprenderLean.Core.flatIdx3D_lt (by omega) (by omega) (by omega)
    | exact AprenderLean.Core.slice_elem_lt (by omega) (by omega)
    | omega)

/-- Close integer clamp-bound goals. -/
macro "apl_bounds" : tactic =>
  `(tactic| first
    | exact AprenderLean.Core.clampInt_bounds (by omega)
    | exact AprenderLean.Core.paddedElems_ge _ _
    | omega)

end AprenderLean.Core.Tactics
