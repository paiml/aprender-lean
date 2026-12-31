import AprenderLeanCore.Kernel.Program

/-!
# AprenderLean.Core.Kernel.ControlFlow

Zero-Mathlib control-flow operations covering GPU/CPU synchronization barriers
(`bar.sync`, `workgroupBarrier`, `threadgroup_barrier`, `mbarrier`, `cp.async`,
TMA, proxy fences, DSMEM, cluster rendezvous) and Blackwell `tcgen05` TMEM
lifecycle transitions.
-/

namespace AprenderLean.Core.Kernel

/-- Synchronization and memory-ordering operations across GPU/CPU backends. -/
inductive BarrierKind where
  | barSync
  | workgroupBarrier
  | threadgroupBarrier
  | mbarrierArrive
  | mbarrierWait
  | cpAsyncCommit
  | cpAsyncWait
  | tmaWait
  | proxyFence
  | dsmemFence
  | clusterRendezvous
  deriving DecidableEq, Repr

/-- Tensor Memory (`tcgen05` TMEM) lifecycle operations. -/
inductive TmemOp where
  | alloc
  | load
  | store
  | dealloc
  deriving DecidableEq, Repr

/-- Structured control-flow operations for kernel verification. -/
inductive CfgOp where
  | stmt (s : KernelStmt)
  | barrier (b : BarrierKind)
  | tmem (op : TmemOp)
  | branch (uniform : Bool) (thenOps elseOps : List CfgOp)
  deriving Repr

/-- Finite-state lifecycle of a TMEM allocation. -/
inductive TmemState where
  | unallocated
  | live
  | deallocated
  deriving DecidableEq, Repr

/-- Single-step TMEM lifecycle transition; returns `none` on lifecycle violation. -/
def tmemStep : TmemState → TmemOp → Option TmemState
  | .unallocated, .alloc => some .live
  | .live, .load => some .live
  | .live, .store => some .live
  | .live, .dealloc => some .deallocated
  | _, _ => none

/-- Fold a sequence of TMEM operations from an initial state. -/
def tmemTrace : TmemState → List TmemOp → Option TmemState
  | st, [] => some st
  | st, op :: rest =>
    match tmemStep st op with
    | some st' => tmemTrace st' rest
    | none => none

/-- A valid complete TMEM trace starts unallocated and terminates cleanly deallocated. -/
def tmemValidTrace (ops : List TmemOp) : Prop :=
  tmemTrace .unallocated ops = some .deallocated

/-- `op` contains no synchronization barrier at any nesting depth. -/
def noBarriers : CfgOp → Prop
  | .stmt _ => True
  | .barrier _ => False
  | .tmem _ => True
  | .branch _ tOps eOps =>
      (∀ o ∈ tOps, noBarriers o) ∧ (∀ o ∈ eOps, noBarriers o)

/-- Every barrier inside `op` executes only under uniform control flow
(no barrier may appear at any nesting depth inside a `.branch false`). -/
def uniformBarrier : CfgOp → Prop
  | .stmt _ => True
  | .barrier _ => True
  | .tmem _ => True
  | .branch true tOps eOps =>
      (∀ o ∈ tOps, uniformBarrier o) ∧ (∀ o ∈ eOps, uniformBarrier o)
  | .branch false tOps eOps =>
      (∀ o ∈ tOps, noBarriers o) ∧ (∀ o ∈ eOps, noBarriers o)

theorem tmemStep_alloc_live :
    tmemStep .unallocated .alloc = some .live := rfl

theorem tmemStep_dealloc_done :
    tmemStep .live .dealloc = some .deallocated := rfl

theorem tmemStep_use_live :
    tmemStep .live .load = some .live ∧ tmemStep .live .store = some .live :=
  ⟨rfl, rfl⟩

theorem tmemTrace_append (st st' : TmemState) (xs ys : List TmemOp)
    (h : tmemTrace st xs = some st') :
    tmemTrace st (xs ++ ys) = tmemTrace st' ys := by
  induction xs generalizing st with
  | nil =>
    simp [tmemTrace] at h
    subst h
    rfl
  | cons op rest ih =>
    simp only [List.cons_append, tmemTrace] at h ⊢
    cases hStep : tmemStep st op with
    | none => rw [hStep] at h; cases h
    | some next =>
      rw [hStep] at h
      exact ih next h

theorem tmemValidTrace_alloc_use_dealloc :
    tmemValidTrace [.alloc, .store, .load, .dealloc] := rfl

theorem tmem_no_use_after_free (op : TmemOp) :
    tmemStep .deallocated op = none := by
  cases op <;> rfl

theorem uniformBarrier_stmt (s : KernelStmt) :
    uniformBarrier (.stmt s) := by
  simp [uniformBarrier]

theorem uniformBarrier_barrier (b : BarrierKind) :
    uniformBarrier (.barrier b) := by
  simp [uniformBarrier]

theorem noBarriers_imp_uniformBarrier (op : CfgOp) (h : noBarriers op) :
    uniformBarrier op := by
  match op with
  | .stmt _ => simp [uniformBarrier]
  | .barrier _ => simp [noBarriers] at h
  | .tmem _ => simp [uniformBarrier]
  | .branch true tOps eOps =>
    simp only [noBarriers] at h
    simp only [uniformBarrier]
    exact ⟨fun o ho => noBarriers_imp_uniformBarrier o (h.1 o ho),
           fun o ho => noBarriers_imp_uniformBarrier o (h.2 o ho)⟩
  | .branch false _ _ =>
    simp only [noBarriers] at h
    simp only [uniformBarrier]
    exact h

theorem uniformBarrier_nonuniform_rejects_barrier (b : BarrierKind) :
    ¬ uniformBarrier (.branch false [.barrier b] []) := by
  simp [uniformBarrier, noBarriers]

theorem uniformBarrier_nonuniform_rejects_nested_barrier (b : BarrierKind) :
    ¬ uniformBarrier (.branch false [.branch true [.barrier b] []] []) := by
  simp [uniformBarrier, noBarriers]

theorem uniformBarrier_nonuniform_rejects_else_nested_barrier (b : BarrierKind) :
    ¬ uniformBarrier (.branch false [] [.branch true [] [.barrier b]]) := by
  simp [uniformBarrier, noBarriers]

theorem tmem_validTrace_rejects_trailing_op (ops : List TmemOp) (op : TmemOp)
    (h : tmemValidTrace ops) :
    tmemTrace .unallocated (ops ++ [op]) = none := by
  rw [tmemTrace_append .unallocated .deallocated ops [op] h]
  simp [tmemTrace, tmem_no_use_after_free]

theorem tmemValidTrace_nonempty (ops : List TmemOp) (h : tmemValidTrace ops) :
    ops ≠ [] := by
  intro hEmpty
  subst hEmpty
  simp [tmemValidTrace, tmemTrace] at h

end AprenderLean.Core.Kernel
