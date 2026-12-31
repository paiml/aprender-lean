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

/-- Every barrier inside `op` executes only under uniform control flow. -/
def uniformBarrier : CfgOp → Prop
  | .stmt _ => True
  | .barrier _ => True
  | .tmem _ => True
  | .branch true tOps eOps =>
      (∀ o ∈ tOps, uniformBarrier o) ∧ (∀ o ∈ eOps, uniformBarrier o)
  | .branch false tOps eOps =>
      (∀ o ∈ tOps, match o with | .barrier _ => False | _ => uniformBarrier o) ∧
      (∀ o ∈ eOps, match o with | .barrier _ => False | _ => uniformBarrier o)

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

end AprenderLean.Core.Kernel
