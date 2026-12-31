import AprenderLeanCore.Kernel.Program

/-!
# AprenderLean.Core.Kernel.Proofs.SymExec

Zero-Mathlib symbolic execution engine (`SymInt`, `SymBool`, `SymRange`,
`SymTable`, `inferSymExpr`, `inferSymTable`) with sound interval arithmetic
and direct bridges to `ReqExpr` / `ReqPred` / `KernelStmt`.
-/

namespace AprenderLean.Core.Kernel

/-- Symbolic integer expression over kernel parameters. -/
inductive SymInt where
  | const (n : Nat)
  | param (id : Nat)
  | add (a b : SymInt)
  | sub (a b : SymInt)
  | mul (a b : SymInt)
  | div (a b : SymInt)
  | mod (a b : SymInt)
  deriving DecidableEq, Repr

/-- Evaluate a `SymInt` under concrete parameter environment `env`. -/
def evalSymInt (env : Nat → Nat) : SymInt → Nat
  | .const n => n
  | .param id => env id
  | .add a b => evalSymInt env a + evalSymInt env b
  | .sub a b => evalSymInt env a - evalSymInt env b
  | .mul a b => evalSymInt env a * evalSymInt env b
  | .div a b => evalSymInt env a / evalSymInt env b
  | .mod a b => evalSymInt env a % evalSymInt env b

/-- Lift a `ReqExpr` from the kernel IR into `SymInt`. -/
def SymInt.ofReqExpr : ReqExpr → SymInt
  | .const n => .const n
  | .var id => .param id
  | .add a b => .add (ofReqExpr a) (ofReqExpr b)
  | .sub a b => .sub (ofReqExpr a) (ofReqExpr b)
  | .mul a b => .mul (ofReqExpr a) (ofReqExpr b)
  | .div a b => .div (ofReqExpr a) (ofReqExpr b)
  | .mod a b => .mod (ofReqExpr a) (ofReqExpr b)

/-- Symbolic Boolean formula over kernel parameter comparisons. -/
inductive SymBool where
  | tt
  | ff
  | cmp (op : ReqCmp) (lhs rhs : SymInt)
  | and (a b : SymBool)
  | or (a b : SymBool)
  | not (a : SymBool)
  deriving DecidableEq, Repr

/-- Evaluate a `SymBool` under concrete parameter environment `env`. -/
def evalSymBool (env : Nat → Nat) : SymBool → Prop
  | .tt => True
  | .ff => False
  | .cmp op lhs rhs => evalReqCmp op (evalSymInt env lhs) (evalSymInt env rhs)
  | .and a b => evalSymBool env a ∧ evalSymBool env b
  | .or a b => evalSymBool env a ∨ evalSymBool env b
  | .not a => ¬ evalSymBool env a

/-- Lift a `ReqPred` from the kernel IR into `SymBool`. -/
def SymBool.ofReqPred (p : ReqPred) : SymBool :=
  .cmp p.cmp (SymInt.ofReqExpr p.lhs) (SymInt.ofReqExpr p.rhs)

/-- Closed natural-number interval `[lo, hi]`. -/
structure SymRange where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Membership of concrete value `v` in `[r.lo, r.hi]`. -/
def SymRange.contains (r : SymRange) (v : Nat) : Prop :=
  r.lo ≤ v ∧ v ≤ r.hi

/-- Exact singleton interval `[n, n]`. -/
def SymRange.const (n : Nat) : SymRange :=
  ⟨n, n⟩

/-- Sound interval addition. -/
def SymRange.add (a b : SymRange) : SymRange :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Sound truncated natural-number interval subtraction. -/
def SymRange.sub (a b : SymRange) : SymRange :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Sound natural-number interval multiplication. -/
def SymRange.mul (a b : SymRange) : SymRange :=
  ⟨a.lo * b.lo, a.hi * b.hi⟩

/-- Symbolic environment mapping parameter IDs to ranges plus accumulated facts. -/
structure SymTable where
  entries : List (Nat × SymRange)
  facts : List SymBool
  deriving DecidableEq, Repr

/-- Look up the first recorded range for parameter `id`. -/
def SymTable.lookup (t : SymTable) (id : Nat) : Option SymRange :=
  match t.entries.find? (fun kv => kv.1 == id) with
  | some kv => some kv.2
  | none => none

/-- Concrete environment `env` satisfies every entry range and every fact in `t`. -/
def SymTable.holds (t : SymTable) (env : Nat → Nat) : Prop :=
  (∀ kv ∈ t.entries, kv.2.contains (env kv.1)) ∧
  (∀ f ∈ t.facts, evalSymBool env f)

/-- Abstract interval evaluator for `SymInt` under `t`. -/
def inferSymExpr (t : SymTable) : SymInt → Option SymRange
  | .const n => some (SymRange.const n)
  | .param id => t.lookup id
  | .add a b =>
    match inferSymExpr t a, inferSymExpr t b with
    | some ra, some rb => some (ra.add rb)
    | _, _ => none
  | .sub a b =>
    match inferSymExpr t a, inferSymExpr t b with
    | some ra, some rb => some (ra.sub rb)
    | _, _ => none
  | .mul a b =>
    match inferSymExpr t a, inferSymExpr t b with
    | some ra, some rb => some (ra.mul rb)
    | _, _ => none
  | .div a b =>
    match inferSymExpr t a, inferSymExpr t b with
    | some ra, some rb =>
      if 0 < rb.lo then some ⟨ra.lo / rb.hi, ra.hi / rb.lo⟩ else none
    | _, _ => none
  | .mod a b =>
    match inferSymExpr t a, inferSymExpr t b with
    | some _, some rb =>
      if 0 < rb.lo then some ⟨0, rb.hi - 1⟩ else none
    | _, _ => none

/-- Collect parameter preconditions and `assertPred` statements into a `SymTable`. -/
def inferSymTable (pre : List (Nat × SymRange)) (stmts : List KernelStmt) : SymTable :=
  { entries := pre
    facts := stmts.filterMap (fun s =>
      match s with
      | .assertPred p => some (SymBool.ofReqPred p)
      | _ => none) }

theorem evalSymInt_ofReqExpr (env : Nat → Nat) (e : ReqExpr) :
    evalSymInt env (SymInt.ofReqExpr e) = evalReqExpr env e := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | add a b iha ihb => simp [SymInt.ofReqExpr, evalSymInt, evalReqExpr, iha, ihb]
  | sub a b iha ihb => simp [SymInt.ofReqExpr, evalSymInt, evalReqExpr, iha, ihb]
  | mul a b iha ihb => simp [SymInt.ofReqExpr, evalSymInt, evalReqExpr, iha, ihb]
  | div a b iha ihb => simp [SymInt.ofReqExpr, evalSymInt, evalReqExpr, iha, ihb]
  | mod a b iha ihb => simp [SymInt.ofReqExpr, evalSymInt, evalReqExpr, iha, ihb]

theorem evalSymBool_ofReqPred (env : Nat → Nat) (p : ReqPred) :
    evalSymBool env (SymBool.ofReqPred p) ↔ evalReqPred env p := by
  simp [SymBool.ofReqPred, evalSymBool, evalReqPred, evalSymInt_ofReqExpr]

theorem SymRange.contains_const (n : Nat) :
    (SymRange.const n).contains n :=
  ⟨Nat.le_refl n, Nat.le_refl n⟩

theorem SymRange.contains_add {a b : SymRange} {x y : Nat}
    (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x + y) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  exact ⟨Nat.add_le_add hx1 hy1, Nat.add_le_add hx2 hy2⟩

theorem SymRange.contains_sub {a b : SymRange} {x y : Nat}
    (hx : a.contains x) (hy : b.contains y) :
    (a.sub b).contains (x - y) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  dsimp only [SymRange.contains, SymRange.sub]
  omega

theorem SymRange.contains_mul {a b : SymRange} {x y : Nat}
    (hx : a.contains x) (hy : b.contains y) :
    (a.mul b).contains (x * y) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  exact ⟨Nat.mul_le_mul hx1 hy1, Nat.mul_le_mul hx2 hy2⟩

theorem SymRange.contains_mono {r : SymRange} {lo' hi' v : Nat}
    (hv : r.contains v) (hlo : lo' ≤ r.lo) (hhi : r.hi ≤ hi') :
    (⟨lo', hi'⟩ : SymRange).contains v :=
  ⟨Nat.le_trans hlo hv.1, Nat.le_trans hv.2 hhi⟩

theorem SymTable.holds_empty (env : Nat → Nat) :
    SymTable.holds ⟨[], []⟩ env := by
  constructor
  · intro _ h; cases h
  · intro _ h; cases h

theorem SymTable.lookup_holds {t : SymTable} {env : Nat → Nat} {id : Nat} {r : SymRange}
    (ht : t.holds env) (hl : t.lookup id = some r) :
    r.contains (env id) := by
  unfold SymTable.lookup at hl
  cases hFind : t.entries.find? (fun kv => kv.1 == id) with
  | none => rw [hFind] at hl; cases hl
  | some kv =>
    rw [hFind] at hl
    cases hl
    have hMem : kv ∈ t.entries := List.mem_of_find?_eq_some hFind
    have hPred := List.find?_some hFind
    have hEq : kv.1 = id := eq_of_beq hPred
    rw [← hEq]
    exact ht.1 kv hMem

theorem inferSymExpr_sound {t : SymTable} {env : Nat → Nat} {e : SymInt} {r : SymRange}
    (ht : t.holds env) (hInf : inferSymExpr t e = some r) :
    r.contains (evalSymInt env e) := by
  induction e generalizing r with
  | const n =>
    simp only [inferSymExpr, Option.some.injEq] at hInf
    subst hInf
    exact SymRange.contains_const n
  | param id =>
    exact SymTable.lookup_holds ht hInf
  | add a b iha ihb =>
    simp only [inferSymExpr] at hInf
    cases ha : inferSymExpr t a with
    | none => rw [ha] at hInf; cases hInf
    | some ra =>
      cases hb : inferSymExpr t b with
      | none => rw [ha, hb] at hInf; cases hInf
      | some rb =>
        rw [ha, hb] at hInf
        cases hInf
        exact SymRange.contains_add (iha ha) (ihb hb)
  | sub a b iha ihb =>
    simp only [inferSymExpr] at hInf
    cases ha : inferSymExpr t a with
    | none => rw [ha] at hInf; cases hInf
    | some ra =>
      cases hb : inferSymExpr t b with
      | none => rw [ha, hb] at hInf; cases hInf
      | some rb =>
        rw [ha, hb] at hInf
        cases hInf
        exact SymRange.contains_sub (iha ha) (ihb hb)
  | mul a b iha ihb =>
    simp only [inferSymExpr] at hInf
    cases ha : inferSymExpr t a with
    | none => rw [ha] at hInf; cases hInf
    | some ra =>
      cases hb : inferSymExpr t b with
      | none => rw [ha, hb] at hInf; cases hInf
      | some rb =>
        rw [ha, hb] at hInf
        cases hInf
        exact SymRange.contains_mul (iha ha) (ihb hb)
  | div a b iha ihb =>
    simp only [inferSymExpr] at hInf
    cases ha : inferSymExpr t a with
    | none => rw [ha] at hInf; cases hInf
    | some ra =>
      cases hb : inferSymExpr t b with
      | none => rw [ha, hb] at hInf; cases hInf
      | some rb =>
        rw [ha, hb] at hInf
        dsimp only at hInf
        by_cases hPos : 0 < rb.lo
        · simp only [hPos, ↓reduceIte, Option.some.injEq] at hInf
          subst hInf
          have hxa := iha ha
          have hyb := ihb hb
          have hyPos : 0 < evalSymInt env b := Nat.lt_of_lt_of_le hPos hyb.1
          constructor
          · exact Nat.le_trans (Nat.div_le_div_left hyb.2 hyPos) (Nat.div_le_div_right hxa.1)
          · exact Nat.le_trans (Nat.div_le_div_right hxa.2) (Nat.div_le_div_left hyb.1 hPos)
        · simp only [hPos, ↓reduceIte] at hInf
          cases hInf
  | mod a b _ ihb =>
    simp only [inferSymExpr] at hInf
    cases ha : inferSymExpr t a with
    | none => rw [ha] at hInf; cases hInf
    | some ra =>
      cases hb : inferSymExpr t b with
      | none => rw [ha, hb] at hInf; cases hInf
      | some rb =>
        rw [ha, hb] at hInf
        dsimp only at hInf
        by_cases hPos : 0 < rb.lo
        · simp only [hPos, ↓reduceIte, Option.some.injEq] at hInf
          subst hInf
          have hyb := ihb hb
          have hyPos : 0 < evalSymInt env b := Nat.lt_of_lt_of_le hPos hyb.1
          have hModLt : evalSymInt env a % evalSymInt env b < evalSymInt env b :=
            Nat.mod_lt _ hyPos
          have hyLe : evalSymInt env b ≤ rb.hi := hyb.2
          dsimp only [SymRange.contains, evalSymInt]
          omega
        · simp only [hPos, ↓reduceIte] at hInf
          cases hInf

theorem inferSymTable_preserves_entries (pre : List (Nat × SymRange)) (stmts : List KernelStmt) :
    (inferSymTable pre stmts).entries = pre := rfl

theorem inferSymTable_assert_mem {pre : List (Nat × SymRange)} {stmts : List KernelStmt}
    {p : ReqPred} (h : KernelStmt.assertPred p ∈ stmts) :
    SymBool.ofReqPred p ∈ (inferSymTable pre stmts).facts := by
  unfold inferSymTable
  exact List.mem_filterMap.mpr ⟨.assertPred p, h, rfl⟩

theorem inferSymTable_sound {pre : List (Nat × SymRange)} {stmts : List KernelStmt}
    {env : Nat → Nat}
    (hPre : ∀ kv ∈ pre, kv.2.contains (env kv.1))
    (hAsserts : ∀ p, KernelStmt.assertPred p ∈ stmts → evalReqPred env p) :
    (inferSymTable pre stmts).holds env := by
  constructor
  · exact hPre
  · intro f hf
    unfold inferSymTable at hf
    rcases List.mem_filterMap.mp hf with ⟨s, hs, hEq⟩
    cases s with
    | assertPred p =>
      simp only [Option.some.injEq] at hEq
      subst hEq
      exact (evalSymBool_ofReqPred env p).mpr (hAsserts p hs)
    | load _ _ => simp at hEq
    | store _ _ => simp at hEq
    | nop => simp at hEq

theorem SymTable.fact_holds {t : SymTable} {env : Nat → Nat} {f : SymBool}
    (ht : t.holds env) (hf : f ∈ t.facts) :
    evalSymBool env f :=
  ht.2 f hf

end AprenderLean.Core.Kernel
