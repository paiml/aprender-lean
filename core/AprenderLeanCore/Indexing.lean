/-!
# AprenderLean.Core.Indexing

Zero-dependency Lean 4 definitions and kernel-checked theorems for 2D/3D
row-major flat-index bounds, 2D div/mod recovery and injectivity, and slice bounds.
-/

namespace AprenderLean.Core

/-- Row-major 2D flat index `r * cols + c`. -/
def flatIdx2D (cols r c : Nat) : Nat :=
  r * cols + c

/-- Row-major 3D flat index `(b * rows + r) * cols + c`. -/
def flatIdx3D (rows cols b r c : Nat) : Nat :=
  (b * rows + r) * cols + c

/-- Every in-bounds `(r, c)` maps to a flat index strictly less than `rows * cols`. -/
theorem flatIdx2D_lt {rows cols r c : Nat} (hr : r < rows) (hc : c < cols) :
    flatIdx2D cols r c < rows * cols := by
  unfold flatIdx2D
  have h1 : (r + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hr
  have h2 : (r + 1) * cols = r * cols + cols := Nat.succ_mul r cols
  omega

/-- Row recovery: `flatIdx2D cols r c / cols = r` when `c < cols`. -/
theorem flatIdx2D_div {cols r c : Nat} (hc : c < cols) :
    flatIdx2D cols r c / cols = r := by
  unfold flatIdx2D
  have hpos : 0 < cols := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hc, Nat.zero_add]

/-- Column recovery: `flatIdx2D cols r c % cols = c` when `c < cols`. -/
theorem flatIdx2D_mod {cols r c : Nat} (hc : c < cols) :
    flatIdx2D cols r c % cols = c := by
  unfold flatIdx2D
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- 2D flat indexing is injective on in-bounds coordinates. -/
theorem flatIdx2D_injective {cols r₁ c₁ r₂ c₂ : Nat}
    (hc₁ : c₁ < cols) (hc₂ : c₂ < cols)
    (heq : flatIdx2D cols r₁ c₁ = flatIdx2D cols r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  constructor
  · have h1 := flatIdx2D_div (r := r₁) hc₁
    have h2 := flatIdx2D_div (r := r₂) hc₂
    rw [heq] at h1
    exact h1.symm.trans h2
  · have h1 := flatIdx2D_mod (r := r₁) hc₁
    have h2 := flatIdx2D_mod (r := r₂) hc₂
    rw [heq] at h1
    exact h1.symm.trans h2

/-- Every in-bounds 3D coordinate `(b, r, c)` maps to a flat index strictly less than `batch * rows * cols`. -/
theorem flatIdx3D_lt {batch rows cols b r c : Nat}
    (hb : b < batch) (hr : r < rows) (hc : c < cols) :
    flatIdx3D rows cols b r c < batch * rows * cols := by
  unfold flatIdx3D
  have hbr : b * rows + r < batch * rows := flatIdx2D_lt hb hr
  exact flatIdx2D_lt hbr hc

/-- Every index `i < len` in a contiguous slice `[offset, offset + len)` with `offset + len ≤ total` satisfies `offset + i < total`. -/
theorem slice_elem_lt {offset len total i : Nat}
    (hfit : offset + len ≤ total) (hi : i < len) :
    offset + i < total := by
  omega

end AprenderLean.Core
