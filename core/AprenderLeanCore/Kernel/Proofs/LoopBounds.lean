import AprenderLeanCore.Kernel.Contracts

/-!
# AprenderLean.Core.Kernel.Proofs.LoopBounds

Zero-Mathlib inductive loop-bound and affine induction-variable proofs
connecting strided/tiled kernel loops directly to `AccessSpan`,
`KernelDisjointWrites`, `KernelWritesAllElems`, and `SimdAligned`.
-/

namespace AprenderLean.Core.Kernel

/-- Affine counted loop `init + k * stride` for `k = 0, 1, ..., steps - 1`. -/
structure AffineLoop where
  init : Nat
  stride : Nat
  steps : Nat
  deriving DecidableEq, Repr

/-- Value of the affine induction variable at iteration `k`. -/
def AffineLoop.iterVal (L : AffineLoop) (k : Nat) : Nat :=
  L.init + k * L.stride

/-- Access span of width `width` touched by iteration `k`. -/
def AffineLoop.spanAt (L : AffineLoop) (width k : Nat) : AccessSpan :=
  ⟨L.iterVal k, width⟩

/-- Exclusive upper bound reached after `L.steps` iterations. -/
def AffineLoop.endBound (L : AffineLoop) : Nat :=
  L.init + L.steps * L.stride

/-- Inductive step invariant predicate for `L`. -/
def AffineLoop.stepInvariant (L : AffineLoop) (P : Nat → Prop) : Prop :=
  P L.init ∧ ∀ k < L.steps, P (L.iterVal k) → P (L.iterVal (k + 1))

theorem AffineLoop.iterVal_zero (L : AffineLoop) :
    L.iterVal 0 = L.init := by
  simp [AffineLoop.iterVal]

theorem AffineLoop.iterVal_succ (L : AffineLoop) (k : Nat) :
    L.iterVal (k + 1) = L.iterVal k + L.stride := by
  unfold AffineLoop.iterVal
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem AffineLoop.inductive_invariant {L : AffineLoop} {P : Nat → Prop}
    (hInv : L.stepInvariant P) :
    ∀ k ≤ L.steps, P (L.iterVal k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [AffineLoop.iterVal_zero]
    exact hInv.1
  | succ k ih =>
    intro hle
    have hlt : k < L.steps := Nat.lt_of_succ_le hle
    exact hInv.2 k hlt (ih (Nat.le_of_lt hlt))

theorem AffineLoop.iterVal_lt_endBound {L : AffineLoop} {k : Nat}
    (hStride : 0 < L.stride) (hk : k < L.steps) :
    L.iterVal k < L.endBound := by
  unfold AffineLoop.iterVal AffineLoop.endBound
  have hMul : k * L.stride < L.steps * L.stride := Nat.mul_lt_mul_of_pos_right hk hStride
  omega

theorem AffineLoop.iterVal_le_endBound {L : AffineLoop} {k : Nat}
    (hk : k ≤ L.steps) :
    L.iterVal k ≤ L.endBound := by
  unfold AffineLoop.iterVal AffineLoop.endBound
  have hMul : k * L.stride ≤ L.steps * L.stride := Nat.mul_le_mul_right L.stride hk
  omega

theorem AffineLoop.spanAt_within {L : AffineLoop} {width k cap : Nat}
    (hk : k < L.steps) (hw : width ≤ L.stride) (hCap : L.endBound ≤ cap) :
    (L.spanAt width k).within cap := by
  dsimp only [AccessSpan.within, AccessSpan.endAddr, AffineLoop.spanAt, AffineLoop.iterVal]
  have hSucc : (k + 1) * L.stride ≤ L.steps * L.stride :=
    Nat.mul_le_mul_right L.stride hk
  rw [Nat.add_mul, Nat.one_mul] at hSucc
  dsimp only [AffineLoop.endBound] at hCap
  omega

theorem AffineLoop.spanAt_disjoint {L : AffineLoop} {width k₁ k₂ : Nat}
    (hw : width ≤ L.stride) (hne : k₁ ≠ k₂) :
    (L.spanAt width k₁).disjoint (L.spanAt width k₂) := by
  dsimp only [AccessSpan.disjoint, AccessSpan.endAddr, AffineLoop.spanAt, AffineLoop.iterVal]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hSucc : (k₁ + 1) * L.stride ≤ k₂ * L.stride := Nat.mul_le_mul_right L.stride hlt
    rw [Nat.add_mul, Nat.one_mul] at hSucc
    omega
  · right
    have hSucc : (k₂ + 1) * L.stride ≤ k₁ * L.stride := Nat.mul_le_mul_right L.stride hgt
    rw [Nat.add_mul, Nat.one_mul] at hSucc
    omega

theorem AffineLoop.disjointWrites {L : AffineLoop} {width : Nat}
    (hw : width ≤ L.stride) :
    KernelDisjointWrites (L.spanAt width) L.steps :=
  fun _ _ _ _ hne => AffineLoop.spanAt_disjoint hw hne

theorem AffineLoop.writesAllElems_of_zero_init {L : AffineLoop} {totalElems : Nat}
    (hInit : L.init = 0) (hStride : 0 < L.stride) (hCov : totalElems ≤ L.steps * L.stride) :
    KernelWritesAllElems (L.spanAt L.stride) L.steps totalElems := by
  have hBase := KernelWritesAllElems_of_tiled hStride hCov
  intro i hi
  rcases hBase i hi with ⟨t, ht, hlo, hhi⟩
  refine ⟨t, ht, ?_, ?_⟩
  · simpa [AffineLoop.spanAt, AffineLoop.iterVal, hInit] using hlo
  · simpa [AffineLoop.spanAt, AffineLoop.iterVal, AccessSpan.endAddr, hInit] using hhi

theorem AffineLoop.simdAligned_all {L : AffineLoop} {align : Nat}
    (hPos : 0 < align) (hInit : align ∣ L.init) (hStride : align ∣ L.stride) :
    ∀ k : Nat, SimdAligned (L.iterVal k) align := by
  intro k
  rcases hInit with ⟨q₁, hq₁⟩
  rcases hStride with ⟨q₂, hq₂⟩
  refine ⟨hPos, ⟨q₁ + k * q₂, ?_⟩⟩
  unfold AffineLoop.iterVal
  rw [hq₁, hq₂, Nat.mul_add]
  have hAssoc : k * (align * q₂) = align * (k * q₂) := by
    rw [← Nat.mul_assoc, Nat.mul_comm k align, Nat.mul_assoc]
  rw [hAssoc]

end AprenderLean.Core.Kernel
