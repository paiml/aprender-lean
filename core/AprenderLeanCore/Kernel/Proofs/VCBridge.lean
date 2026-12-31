import AprenderLeanCore.Kernel.Proofs.SymExec
import AprenderLeanCore.Kernel.Proofs.LoopBounds
import AprenderLeanCore.Kernel.Proofs.SyncLattice

/-!
# AprenderLean.Core.Kernel.Proofs.VCBridge

Zero-Mathlib verification-condition (VC) bridge theorems connecting
executable kernel checkers, symbolic interval tables, affine loops, and
`SyncState` abstract interpretation to declarative `Contracts.lean`
specifications, plus `omega`-backed tactic macros `apl_kernel_sym_table`
and `apl_kernel_vc`.
-/

namespace AprenderLean.Core.Kernel

/-- Decidable bounds check for a single `AccessSpan` against capacity `cap`. -/
def spanWithinCheck (s : AccessSpan) (cap : Nat) : Bool :=
  decide (s.base + s.width ≤ cap)

/-- Decidable bounds check across all spans in `spans`. -/
def spansWithinCheck (spans : List AccessSpan) (cap : Nat) : Bool :=
  spans.all (fun s => spanWithinCheck s cap)

/-- Decidable cluster rank check across all DSMEM ranks. -/
def ranksWithinCheck (ranks : List Nat) (clusterSize : Nat) : Bool :=
  ranks.all (fun r => decide (r < clusterSize))

/-- Unified executable VC checker covering global/shared/TMEM bounds, cluster ranks,
and uniform barrier convergence via `SyncState` abstract interpretation. -/
def verifyKernelVC (k : KernelFunc) (cfg : List CfgOp) (ranks : List Nat) : Bool :=
  spansWithinCheck (k.spansIn .global) k.globalCap &&
  spansWithinCheck (k.spansIn .shared) k.sharedCap &&
  spansWithinCheck (k.spansIn .tmem) k.tmemCap &&
  ranksWithinCheck ranks k.clusterSize &&
  (stepCfgOps SyncState.init cfg).isSome

theorem spanWithinCheck_sound {s : AccessSpan} {cap : Nat}
    (h : spanWithinCheck s cap = true) :
    s.within cap := by
  unfold spanWithinCheck at h
  unfold AccessSpan.within AccessSpan.endAddr
  exact of_decide_eq_true h

theorem spansWithinCheck_sound {spans : List AccessSpan} {cap : Nat}
    (h : spansWithinCheck spans cap = true) :
    ∀ s ∈ spans, s.within cap := by
  intro s hs
  unfold spansWithinCheck at h
  exact spanWithinCheck_sound (List.all_eq_true.mp h s hs)

theorem vc_global_no_oob {k : KernelFunc}
    (h : spansWithinCheck (k.spansIn .global) k.globalCap = true) :
    KernelNoOobGlobal (k.spansIn .global) k.globalCap :=
  spansWithinCheck_sound h

theorem vc_shared_no_oob {k : KernelFunc}
    (h : spansWithinCheck (k.spansIn .shared) k.sharedCap = true) :
    KernelNoOobShared (k.spansIn .shared) k.sharedCap :=
  spansWithinCheck_sound h

theorem vc_tmem_no_oob {k : KernelFunc}
    (h : spansWithinCheck (k.spansIn .tmem) k.tmemCap = true) :
    KernelNoOobTmem (k.spansIn .tmem) k.tmemCap :=
  spansWithinCheck_sound h

theorem vc_cluster_rank_no_oob {ranks : List Nat} {clusterSize : Nat}
    (h : ranksWithinCheck ranks clusterSize = true) :
    KernelNoOobClusterRank ranks clusterSize := by
  intro r hr
  unfold ranksWithinCheck at h
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem vc_assert_redundant_of_symRange {t : SymTable} {e : ReqExpr} {r : SymRange} {bound : Nat}
    (hInf : inferSymExpr t (SymInt.ofReqExpr e) = some r)
    (hBound : r.hi ≤ bound) :
    KernelAssertRedundant t.holds ⟨.le, e, .const bound⟩ := by
  intro env hEnv
  have hCont := inferSymExpr_sound hEnv hInf
  rw [evalSymInt_ofReqExpr] at hCont
  exact Nat.le_trans hCont.2 hBound

theorem vc_assert_lt_redundant_of_symRange {t : SymTable} {e : ReqExpr} {r : SymRange} {bound : Nat}
    (hInf : inferSymExpr t (SymInt.ofReqExpr e) = some r)
    (hBound : r.hi < bound) :
    KernelAssertRedundant t.holds ⟨.lt, e, .const bound⟩ := by
  intro env hEnv
  have hCont := inferSymExpr_sound hEnv hInf
  rw [evalSymInt_ofReqExpr] at hCont
  exact Nat.lt_of_le_of_lt hCont.2 hBound

theorem vc_quant_block_bounds_of_sym {f : AprenderLean.Core.QuantFormat}
    {n bufBytes : Nat} {r : SymRange}
    (hLo : AprenderLean.Core.encodedBytes f n ≤ r.lo)
    (hCont : r.contains bufBytes) :
    QuantBlockBounds f n bufBytes :=
  QuantBlockBounds_of_padded f (Nat.le_trans hLo hCont.1)

theorem verifyKernelVC_sound {k : KernelFunc} {cfg : List CfgOp} {ranks : List Nat}
    (h : verifyKernelVC k cfg ranks = true) :
    KernelNoOobGlobal (k.spansIn .global) k.globalCap ∧
    KernelNoOobShared (k.spansIn .shared) k.sharedCap ∧
    KernelNoOobTmem (k.spansIn .tmem) k.tmemCap ∧
    KernelNoOobClusterRank ranks k.clusterSize ∧
    UniformBarriers cfg := by
  unfold verifyKernelVC at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hG, hS⟩, hT⟩, hR⟩, hCfg⟩
  refine ⟨vc_global_no_oob hG, vc_shared_no_oob hS, vc_tmem_no_oob hT,
          vc_cluster_rank_no_oob hR, ?_⟩
  cases hRun : stepCfgOps SyncState.init cfg with
  | none => rw [hRun] at hCfg; simp at hCfg
  | some st' => exact stepCfgOps_sound_UniformBarriers hRun

/-- Close symbolic-table and symbolic-range soundness obligations. -/
macro "apl_kernel_sym_table" : tactic =>
  `(tactic| first
    | exact AprenderLean.Core.Kernel.SymTable.holds_empty _
    | exact AprenderLean.Core.Kernel.inferSymTable_sound (by assumption) (by assumption)
    | (apply AprenderLean.Core.Kernel.inferSymExpr_sound <;> first | assumption | decide)
    | exact AprenderLean.Core.Kernel.SymRange.contains_const _
    | exact AprenderLean.Core.Kernel.SymRange.contains_add (by assumption) (by assumption)
    | exact AprenderLean.Core.Kernel.SymRange.contains_mul (by assumption) (by assumption)
    | omega)

/-- Close kernel verification-condition obligations backed by executable checkers and `omega`. -/
macro "apl_kernel_vc" : tactic =>
  `(tactic| first
    | exact AprenderLean.Core.Kernel.verifyKernelVC_sound (by decide)
    | exact AprenderLean.Core.Kernel.vc_global_no_oob (by decide)
    | exact AprenderLean.Core.Kernel.vc_shared_no_oob (by decide)
    | exact AprenderLean.Core.Kernel.vc_tmem_no_oob (by decide)
    | exact AprenderLean.Core.Kernel.vc_cluster_rank_no_oob (by decide)
    | exact AprenderLean.Core.Kernel.vc_assert_redundant_of_symRange rfl (by simp only [AprenderLean.Core.Kernel.SymRange.add, AprenderLean.Core.Kernel.SymRange.sub, AprenderLean.Core.Kernel.SymRange.mul, AprenderLean.Core.Kernel.SymRange.const]; omega)
    | exact AprenderLean.Core.Kernel.vc_assert_lt_redundant_of_symRange rfl (by simp only [AprenderLean.Core.Kernel.SymRange.add, AprenderLean.Core.Kernel.SymRange.sub, AprenderLean.Core.Kernel.SymRange.mul, AprenderLean.Core.Kernel.SymRange.const]; omega)
    | exact AprenderLean.Core.Kernel.AffineLoop.disjointWrites (by omega)
    | exact AprenderLean.Core.Kernel.SimdTailCoverage_exact (by omega)
    | exact AprenderLean.Core.Kernel.SimdAligned_mul (by omega)
    | omega)

-- Kernel-checked smoke tests exercising both macros above.

example (env : Nat → Nat) : SymTable.holds ⟨[], []⟩ env := by
  apl_kernel_sym_table

example (env : Nat → Nat)
    (ht : SymTable.holds ⟨[(0, ⟨0, 63⟩)], []⟩ env) :
    (⟨64, 127⟩ : SymRange).contains (evalSymInt env (.add (.param 0) (.const 64))) := by
  apl_kernel_sym_table

example :
    let k : KernelFunc :=
      { name := "tiled_gemm"
        domain := .cta
        globalCap := 1024
        sharedCap := 256
        tmemCap := 128
        clusterSize := 4
        stmts := [.load .global ⟨0, 512⟩, .store .shared ⟨0, 128⟩, .load .tmem ⟨0, 64⟩] }
    let cfg : List CfgOp :=
      [.stmt (.store .shared ⟨0, 128⟩), .barrier .barSync, .branch false [.stmt .nop] []]
    KernelNoOobGlobal (k.spansIn .global) k.globalCap ∧
    KernelNoOobShared (k.spansIn .shared) k.sharedCap ∧
    KernelNoOobTmem (k.spansIn .tmem) k.tmemCap ∧
    KernelNoOobClusterRank [0, 1, 2, 3] k.clusterSize ∧
    UniformBarriers cfg := by
  apl_kernel_vc

example (L : AffineLoop) (h : 4 ≤ L.stride) :
    KernelDisjointWrites (L.spanAt 4) L.steps := by
  apl_kernel_vc

example :
    KernelAssertRedundant
      (SymTable.holds ⟨[(0, ⟨0, 63⟩)], []⟩)
      ⟨.le, .add (.var 0) (.const 64), .const 128⟩ := by
  apl_kernel_vc

example :
    KernelAssertRedundant
      (SymTable.holds ⟨[(0, ⟨0, 63⟩)], []⟩)
      ⟨.lt, .add (.var 0) (.const 64), .const 128⟩ := by
  apl_kernel_vc

example (n : Nat) :
    SimdTailCoverage (AprenderLean.Core.ceilDiv n 8) 8 n := by
  apl_kernel_vc

example (k : Nat) :
    SimdAligned (k * 16) 16 := by
  apl_kernel_vc

end AprenderLean.Core.Kernel
