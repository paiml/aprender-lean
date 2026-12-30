set_option autoImplicit false

/-!
# Zero-Allocation Steady-State Edge Budget (`PV-WAPR-006`, `WAPR-SOVEREIGN-001`)

Pure core Lean 4 proof (zero Mathlib, complete proofs) formalizing the WASM edge
steady-state budget gate:
1. `checkEdgeBudget_iff`: boolean gate agrees iff 0 post-warmup allocs, memory in budget, and TTFT ≤ 250 ms.
2. `any_alloc_rejected`: any post-warmup allocation strictly fails the gate.
-/

namespace AprenderLean.Core.Speech

/-- Observed steady-state metrics for a single WASM decode step. -/
structure WasmDecodeStep where
  postWarmupAllocs : Nat
  linearMemKiB : Nat
  maxMemKiB : Nat
  ttftMs : Nat
  deriving DecidableEq, Repr

/-- Specification predicate for a compliant steady-state WASM edge decode step. -/
def EdgeBudgetOk (s : WasmDecodeStep) : Prop :=
  s.postWarmupAllocs = 0 ∧ s.linearMemKiB ≤ s.maxMemKiB ∧ s.ttftMs ≤ 250

/-- Executable boolean gate enforcing the steady-state WASM edge budget. -/
def checkEdgeBudget (s : WasmDecodeStep) : Bool :=
  decide (s.postWarmupAllocs = 0) &&
  decide (s.linearMemKiB ≤ s.maxMemKiB) &&
  decide (s.ttftMs ≤ 250)

/-- The executable boolean gate agrees with `EdgeBudgetOk`. -/
theorem checkEdgeBudget_iff (s : WasmDecodeStep) :
    checkEdgeBudget s = true ↔ EdgeBudgetOk s := by
  unfold checkEdgeBudget EdgeBudgetOk
  simp [Bool.and_eq_true, and_assoc]

/-- Any post-warmup allocation strictly fails the steady-state edge budget gate. -/
theorem any_alloc_rejected (s : WasmDecodeStep) (h : 0 < s.postWarmupAllocs) :
    checkEdgeBudget s = false := by
  unfold checkEdgeBudget
  have hne : s.postWarmupAllocs ≠ 0 := Nat.ne_of_gt h
  simp [hne]

end AprenderLean.Core.Speech
