/-!
# AprenderLean.Core.Kernel.Program

Zero-Mathlib backend-agnostic SSA IR for kernel safety verification:
execution domains (`scalar`, `simdLanes`, `rayonChunk`, `workgroup`, `cta`,
`cluster`), memory spaces (`global`, `shared`, `tmem`, `reg`), access spans,
symbolic requirement expressions, and small-step reachability.
-/

namespace AprenderLean.Core.Kernel

/-- Backend-agnostic parallel execution domain. -/
inductive Domain where
  | scalar
  | simdLanes
  | rayonChunk
  | workgroup
  | cta
  | cluster
  deriving DecidableEq, Repr

/-- Target address space for memory accesses. -/
inductive MemSpace where
  | global
  | shared
  | tmem
  | reg
  deriving DecidableEq, Repr

/-- Contiguous half-open memory access span `[base, base + width)`. -/
structure AccessSpan where
  base : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- Exclusive end address of a span. -/
def AccessSpan.endAddr (s : AccessSpan) : Nat :=
  s.base + s.width

/-- `s` fits entirely inside `[0, cap)`. -/
def AccessSpan.within (s : AccessSpan) (cap : Nat) : Prop :=
  s.endAddr ≤ cap

/-- Two spans are disjoint if one ends at or before the other begins. -/
def AccessSpan.disjoint (a b : AccessSpan) : Prop :=
  a.endAddr ≤ b.base ∨ b.endAddr ≤ a.base

theorem AccessSpan.endAddr_ge_base (s : AccessSpan) :
    s.base ≤ s.endAddr := by
  unfold AccessSpan.endAddr
  omega

theorem AccessSpan.within_mono {s : AccessSpan} {c₁ c₂ : Nat}
    (h : s.within c₁) (hle : c₁ ≤ c₂) : s.within c₂ :=
  Nat.le_trans h hle

theorem AccessSpan.within_of_subspan {a b : AccessSpan} {cap : Nat}
    (hEnd : a.endAddr ≤ b.endAddr) (hb : b.within cap) : a.within cap :=
  Nat.le_trans hEnd hb

theorem AccessSpan.disjoint_symm {a b : AccessSpan} (h : a.disjoint b) :
    b.disjoint a := by
  unfold AccessSpan.disjoint at *
  exact h.symm

/-- Comparison operators for kernel requirement predicates. -/
inductive ReqCmp where
  | lt
  | le
  | eq
  | ne
  | dvd
  deriving DecidableEq, Repr

/-- Pure integer requirement expressions over named kernel parameters. -/
inductive ReqExpr where
  | const (n : Nat)
  | var (id : Nat)
  | add (a b : ReqExpr)
  | sub (a b : ReqExpr)
  | mul (a b : ReqExpr)
  | div (a b : ReqExpr)
  | mod (a b : ReqExpr)
  deriving DecidableEq, Repr

/-- Evaluate a `ReqExpr` under parameter environment `env`. -/
def evalReqExpr (env : Nat → Nat) : ReqExpr → Nat
  | .const n => n
  | .var id => env id
  | .add a b => evalReqExpr env a + evalReqExpr env b
  | .sub a b => evalReqExpr env a - evalReqExpr env b
  | .mul a b => evalReqExpr env a * evalReqExpr env b
  | .div a b => evalReqExpr env a / evalReqExpr env b
  | .mod a b => evalReqExpr env a % evalReqExpr env b

/-- Evaluate a `ReqCmp` relation on two natural numbers. -/
def evalReqCmp : ReqCmp → Nat → Nat → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .dvd, a, b => a ∣ b

/-- Atomic requirement predicate `lhs op rhs`. -/
structure ReqPred where
  cmp : ReqCmp
  lhs : ReqExpr
  rhs : ReqExpr
  deriving DecidableEq, Repr

/-- Evaluate a `ReqPred` under parameter environment `env`. -/
def evalReqPred (env : Nat → Nat) (p : ReqPred) : Prop :=
  evalReqCmp p.cmp (evalReqExpr env p.lhs) (evalReqExpr env p.rhs)

theorem evalReqExpr_const (env : Nat → Nat) (n : Nat) :
    evalReqExpr env (.const n) = n := rfl

theorem evalReqCmp_le_refl (a : Nat) : evalReqCmp .le a a :=
  Nat.le_refl a

theorem evalReqCmp_eq_refl (a : Nat) : evalReqCmp .eq a a := rfl

theorem evalReqCmp_lt_implies_le {a b : Nat} (h : evalReqCmp .lt a b) :
    evalReqCmp .le a b :=
  Nat.le_of_lt h

theorem evalReqPred_const_le (env : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    evalReqPred env ⟨.le, .const a, .const b⟩ := h

/-- Basic SSA kernel statement. -/
inductive KernelStmt where
  | load (space : MemSpace) (span : AccessSpan)
  | store (space : MemSpace) (span : AccessSpan)
  | assertPred (pred : ReqPred)
  | nop
  deriving DecidableEq, Repr

/-- Backend-agnostic kernel function IR. -/
structure KernelFunc where
  name : String
  domain : Domain
  globalCap : Nat
  sharedCap : Nat
  tmemCap : Nat
  clusterSize : Nat
  stmts : List KernelStmt
  deriving DecidableEq, Repr

/-- Small-step kernel execution state. -/
structure ExecState where
  pc : Nat
  lane : Nat
  rank : Nat
  tmemAllocated : Bool
  tmemReleased : Bool
  deriving DecidableEq, Repr

/-- Single forward execution step advancing `pc` by 1 within `k.stmts.length`. -/
inductive KernelStep (k : KernelFunc) : ExecState → ExecState → Prop where
  | advance (s : ExecState) (hPc : s.pc < k.stmts.length) :
      KernelStep k s { s with pc := s.pc + 1 }

/-- Reflexive-transitive closure of `KernelStep`. -/
inductive Reachable (k : KernelFunc) : ExecState → ExecState → Prop where
  | refl (s : ExecState) : Reachable k s s
  | step {s₁ s₂ s₃ : ExecState}
      (h₁ : KernelStep k s₁ s₂) (h₂ : Reachable k s₂ s₃) :
      Reachable k s₁ s₃

theorem Reachable.trans {k : KernelFunc} {s₁ s₂ s₃ : ExecState}
    (h₁₂ : Reachable k s₁ s₂) (h₂₃ : Reachable k s₂ s₃) :
    Reachable k s₁ s₃ := by
  induction h₁₂ with
  | refl _ => exact h₂₃
  | step hStep _ ih => exact Reachable.step hStep (ih h₂₃)

theorem Reachable.pc_mono {k : KernelFunc} {s₁ s₂ : ExecState}
    (h : Reachable k s₁ s₂) : s₁.pc ≤ s₂.pc := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hStep _ ih =>
    cases hStep with
    | advance _ => exact Nat.le_trans (Nat.le_succ _) ih

/-- Extract the access span of a statement if it targets `space`. -/
def KernelStmt.spanIn (space : MemSpace) : KernelStmt → Option AccessSpan
  | .load sp span => if sp = space then some span else none
  | .store sp span => if sp = space then some span else none
  | _ => none

/-- All access spans in `k.stmts` targeting memory space `space`. -/
def KernelFunc.spansIn (k : KernelFunc) (space : MemSpace) : List AccessSpan :=
  k.stmts.filterMap (KernelStmt.spanIn space)

theorem KernelFunc.mem_spansIn_of_load {k : KernelFunc} {space : MemSpace} {span : AccessSpan}
    (h : KernelStmt.load space span ∈ k.stmts) :
    span ∈ k.spansIn space := by
  unfold KernelFunc.spansIn
  exact List.mem_filterMap.mpr ⟨.load space span, h, by simp [KernelStmt.spanIn]⟩

theorem KernelFunc.mem_spansIn_of_store {k : KernelFunc} {space : MemSpace} {span : AccessSpan}
    (h : KernelStmt.store space span ∈ k.stmts) :
    span ∈ k.spansIn space := by
  unfold KernelFunc.spansIn
  exact List.mem_filterMap.mpr ⟨.store space span, h, by simp [KernelStmt.spanIn]⟩

end AprenderLean.Core.Kernel
