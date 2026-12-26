import AprenderLeanCore.Shape
import AprenderLeanCore.Indexing

/-!
# AprenderLeanCore.Tactics

Zero-Mathlib reusable Lean 4 tactic macros for natural-number bounds,
ceiling-division tiling, and flat-index arithmetic.
-/

namespace AprenderLeanCore.Tactics

/-- Close ceiling-division tiling and monotonicity goals. -/
macro "apl_ceil_div" : tactic =>
  `(tactic| first
    | exact AprenderLeanCore.ceilDiv_mul_ge (by omega)
    | exact AprenderLeanCore.ceilDiv_mono (by omega)
    | exact AprenderLeanCore.ceilDiv_mul_cancel (by omega)
    | omega)

/-- Close 2D/3D flat-index and slice-bound goals. -/
macro "apl_index_omega" : tactic =>
  `(tactic| first
    | exact AprenderLeanCore.flatIdx2D_lt (by omega) (by omega)
    | exact AprenderLeanCore.flatIdx3D_lt (by omega) (by omega) (by omega)
    | exact AprenderLeanCore.slice_elem_lt (by omega) (by omega)
    | omega)

/-- Close integer clamp-bound goals. -/
macro "apl_bounds" : tactic =>
  `(tactic| first
    | exact AprenderLeanCore.clampInt_bounds (by omega)
    | exact AprenderLeanCore.paddedElems_ge _ _
    | omega)

end AprenderLeanCore.Tactics
