import AprenderLeanCore

open AprenderLean.Core

/-- Downstream example: tiled capacity covers every element. -/
example (n tile : Nat) (h : 0 < tile) : n ≤ ceilDiv n tile * tile :=
  ceilDiv_mul_ge h

/-- Downstream example: 2D row-major flat index stays in bounds. -/
example (r c rows cols : Nat) (hr : r < rows) (hc : c < cols) :
    flatIdx2D cols r c < rows * cols :=
  flatIdx2D_lt hr hc

/-- Downstream example: zero-Mathlib `apl_bounds` tactic macro. -/
example (i n : Nat) (h : i < n) : i < n := by
  apl_bounds
