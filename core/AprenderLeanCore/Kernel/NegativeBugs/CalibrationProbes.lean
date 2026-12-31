import AprenderLeanCore.Kernel.Proofs.VCBridge

/-!
# AprenderLean.Core.Kernel.NegativeBugs.CalibrationProbes

10 boundary off-by-one calibration probe pairs confirming exactness of
bounds checkers, symbolic interval division/modulo guards, affine loop
disjointness, SIMD ceiling-division tail coverage, and quantized byte budgets.
-/

namespace AprenderLean.Core.Kernel

theorem cal_probe_01_global_cap_exact_vs_plus_one :
    ¬ KernelNoOobGlobal [⟨64, 65⟩] 128 ∧ KernelNoOobGlobal [⟨64, 64⟩] 128 := by
  refine ⟨fun h => ?_, spansWithinCheck_sound (by decide)⟩
  have h1 := h ⟨64, 65⟩ (List.Mem.head _)
  dsimp only [AccessSpan.within, AccessSpan.endAddr] at h1
  omega

theorem cal_probe_02_shared_cap_exact_vs_plus_one :
    ¬ KernelNoOobShared [⟨32, 33⟩] 64 ∧ KernelNoOobShared [⟨32, 32⟩] 64 := by
  refine ⟨fun h => ?_, spansWithinCheck_sound (by decide)⟩
  have h1 := h ⟨32, 33⟩ (List.Mem.head _)
  dsimp only [AccessSpan.within, AccessSpan.endAddr] at h1
  omega

theorem cal_probe_03_tmem_cap_exact_vs_plus_one :
    ¬ KernelNoOobTmem [⟨16, 17⟩] 32 ∧ KernelNoOobTmem [⟨16, 16⟩] 32 := by
  refine ⟨fun h => ?_, spansWithinCheck_sound (by decide)⟩
  have h1 := h ⟨16, 17⟩ (List.Mem.head _)
  dsimp only [AccessSpan.within, AccessSpan.endAddr] at h1
  omega

theorem cal_probe_04_cluster_rank_max_valid_vs_eq :
    ¬ KernelNoOobClusterRank [7, 8] 8 ∧ KernelNoOobClusterRank [0, 7] 8 := by
  refine ⟨fun h => ?_, vc_cluster_rank_no_oob (by decide)⟩
  have h1 := h 8 (List.Mem.tail _ (List.Mem.head _))
  omega

theorem cal_probe_05_sym_range_hi_eq_vs_plus_one :
    ¬ KernelAssertRedundant (SymTable.holds ⟨[(0, ⟨0, 64⟩)], []⟩) ⟨.le, .var 0, .const 63⟩ ∧
    KernelAssertRedundant (SymTable.holds ⟨[(0, ⟨0, 63⟩)], []⟩) ⟨.le, .var 0, .const 63⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · have hEnv : SymTable.holds ⟨[(0, ⟨0, 64⟩)], []⟩ (fun _ => 64) := by
      constructor
      · intro kv hkv
        cases hkv with
        | head => exact ⟨by decide, by decide⟩
        | tail _ hnil => cases hnil
      · intro _ hnil; cases hnil
    have h1 := h (fun _ => 64) hEnv
    dsimp only [evalReqPred, evalReqCmp, evalReqExpr] at h1
    omega
  · apl_kernel_vc

theorem cal_probe_06_sym_div_zero_lo_rejected_vs_pos_lo :
    inferSymExpr ⟨[(0, ⟨0, 16⟩), (1, ⟨0, 4⟩)], []⟩ (.div (.param 0) (.param 1)) = none ∧
    inferSymExpr ⟨[(0, ⟨0, 16⟩), (1, ⟨1, 4⟩)], []⟩ (.div (.param 0) (.param 1)) = some ⟨0, 16⟩ :=
  ⟨rfl, rfl⟩

theorem cal_probe_07_sym_mod_zero_lo_rejected_vs_pos_lo :
    inferSymExpr ⟨[(0, ⟨0, 16⟩), (1, ⟨0, 4⟩)], []⟩ (.mod (.param 0) (.param 1)) = none ∧
    inferSymExpr ⟨[(0, ⟨0, 16⟩), (1, ⟨1, 4⟩)], []⟩ (.mod (.param 0) (.param 1)) = some ⟨0, 3⟩ :=
  ⟨rfl, rfl⟩

theorem cal_probe_08_affine_loop_width_eq_stride_vs_plus_one :
    ¬ KernelDisjointWrites ((⟨0, 8, 2⟩ : AffineLoop).spanAt 9) 2 ∧
    KernelDisjointWrites ((⟨0, 8, 2⟩ : AffineLoop).spanAt 8) 2 := by
  refine ⟨fun h => ?_, AffineLoop.disjointWrites (by decide)⟩
  have h1 := h 0 1 (by omega) (by omega) (by omega)
  dsimp only [AccessSpan.disjoint, AccessSpan.endAddr, AffineLoop.spanAt, AffineLoop.iterVal] at h1
  omega

theorem cal_probe_09_simd_tail_ceil_div_vs_minus_one :
    ¬ SimdTailCoverage (AprenderLean.Core.ceilDiv 17 8 - 1) 8 17 ∧
    SimdTailCoverage (AprenderLean.Core.ceilDiv 17 8) 8 17 :=
  ⟨by unfold SimdTailCoverage; decide, SimdTailCoverage_exact (by omega)⟩

theorem cal_probe_10_quant_buf_exact_vs_minus_one :
    ¬ QuantBlockBounds .q4_k 256 (AprenderLean.Core.encodedBytes .q4_k 256 - 1) ∧
    QuantBlockBounds .q4_k 256 (AprenderLean.Core.encodedBytes .q4_k 256) := by
  refine ⟨fun h => absurd h.2 (by decide), QuantBlockBounds_of_padded .q4_k (Nat.le_refl _)⟩

end AprenderLean.Core.Kernel
