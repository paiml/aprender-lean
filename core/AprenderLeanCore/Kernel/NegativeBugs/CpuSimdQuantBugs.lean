import AprenderLeanCore.Kernel.Proofs.VCBridge

/-!
# AprenderLean.Core.Kernel.NegativeBugs.CpuSimdQuantBugs

15 paired CPU SIMD, Rayon chunking, quantized buffer (`Q4_0`, `Q4_K`, `Q6_K`, `FP8`),
WGSL, and Metal kernel bug counterexamples.
-/

namespace AprenderLean.Core.Kernel

theorem cpu_bug_01_avx2_tail_floor_div_miss :
    ¬ SimdTailCoverage (13 / 8) 8 13 ∧
    SimdTailCoverage (AprenderLean.Core.ceilDiv 13 8) 8 13 :=
  ⟨by unfold SimdTailCoverage; decide, SimdTailCoverage_exact (by omega)⟩

theorem cpu_bug_02_avx512_tail_floor_div_miss :
    ¬ SimdTailCoverage (17 / 16) 16 17 ∧
    SimdTailCoverage (AprenderLean.Core.ceilDiv 17 16) 16 17 :=
  ⟨by unfold SimdTailCoverage; decide, SimdTailCoverage_exact (by omega)⟩

theorem cpu_bug_03_neon_tail_floor_div_miss :
    ¬ SimdTailCoverage (7 / 4) 4 7 ∧
    SimdTailCoverage (AprenderLean.Core.ceilDiv 7 4) 4 7 :=
  ⟨by unfold SimdTailCoverage; decide, SimdTailCoverage_exact (by omega)⟩

theorem cpu_bug_04_simd_unaligned_16b_neon :
    ¬ SimdAligned 12 16 ∧ SimdAligned (1 * 16) 16 := by
  refine ⟨fun h => ?_, SimdAligned_mul (by omega)⟩
  rcases h.2 with ⟨k, hk⟩
  omega

theorem cpu_bug_05_simd_unaligned_32b_avx2 :
    ¬ SimdAligned 48 32 ∧ SimdAligned (2 * 32) 32 := by
  refine ⟨fun h => ?_, SimdAligned_mul (by omega)⟩
  rcases h.2 with ⟨k, hk⟩
  omega

theorem cpu_bug_06_simd_unaligned_64b_avx512 :
    ¬ SimdAligned 96 64 ∧ SimdAligned (2 * 64) 64 := by
  refine ⟨fun h => ?_, SimdAligned_mul (by omega)⟩
  rcases h.2 with ⟨k, hk⟩
  omega

theorem cpu_bug_07_simd_zero_alignment_degenerate :
    ¬ SimdAligned 0 0 ∧ SimdAligned (0 * 16) 16 := by
  refine ⟨fun h => ?_, SimdAligned_mul (by omega)⟩
  have hPos := h.1
  omega

theorem cpu_bug_08_rayon_chunk_overlap :
    ¬ KernelDisjointWrites ((⟨0, 64, 4⟩ : AffineLoop).spanAt 65) 4 ∧
    KernelDisjointWrites ((⟨0, 64, 4⟩ : AffineLoop).spanAt 64) 4 := by
  refine ⟨fun h => ?_, AffineLoop.disjointWrites (by decide)⟩
  have h1 := h 0 1 (by omega) (by omega) (by omega)
  dsimp only [AccessSpan.disjoint, AccessSpan.endAddr, AffineLoop.spanAt, AffineLoop.iterVal] at h1
  omega

theorem cpu_bug_09_rayon_chunk_oob_tail :
    ¬ ((⟨0, 64, 4⟩ : AffineLoop).spanAt 64 3).within 255 ∧
    ((⟨0, 64, 4⟩ : AffineLoop).spanAt 64 3).within 256 := by
  refine ⟨fun h => ?_, AffineLoop.spanAt_within (by decide) (by decide) (by decide)⟩
  dsimp only [AccessSpan.within, AccessSpan.endAddr, AffineLoop.spanAt, AffineLoop.iterVal] at h
  omega

theorem cpu_bug_10_q4_0_undersized_buffer :
    ¬ QuantBlockBounds .q4_0 33 18 ∧ QuantBlockBounds .q4_0 33 36 :=
  ⟨fun h => absurd h.2 (by decide), QuantBlockBounds_of_padded .q4_0 (by decide)⟩

theorem cpu_bug_11_q4_k_undersized_buffer :
    ¬ QuantBlockBounds .q4_k 257 144 ∧ QuantBlockBounds .q4_k 257 288 :=
  ⟨fun h => absurd h.2 (by decide), QuantBlockBounds_of_padded .q4_k (by decide)⟩

theorem cpu_bug_12_q6_k_undersized_buffer :
    ¬ QuantBlockBounds .q6_k 257 210 ∧ QuantBlockBounds .q6_k 257 420 :=
  ⟨fun h => absurd h.2 (by decide), QuantBlockBounds_of_padded .q6_k (by decide)⟩

theorem cpu_bug_13_fp8_undersized_buffer :
    ¬ QuantBlockBounds .fp8 100 99 ∧ QuantBlockBounds .fp8 100 100 :=
  ⟨fun h => absurd h.2 (by decide), QuantBlockBounds_of_padded .fp8 (by decide)⟩

theorem cpu_bug_14_wgsl_divergent_workgroup_barrier :
    verifyKernelVC ⟨"wgsl_bad", .workgroup, 256, 64, 0, 1, [.load .global ⟨0, 128⟩]⟩
      [.branch false [.barrier .workgroupBarrier] []] [0] = false ∧
    verifyKernelVC ⟨"wgsl_ok", .workgroup, 256, 64, 0, 1, [.load .global ⟨0, 128⟩]⟩
      [.branch true [.barrier .workgroupBarrier] []] [0] = true :=
  ⟨rfl, rfl⟩

theorem cpu_bug_15_metal_divergent_threadgroup_barrier :
    verifyKernelVC ⟨"metal_bad", .workgroup, 256, 64, 0, 1, [.store .shared ⟨0, 32⟩]⟩
      [.branch false [.barrier .threadgroupBarrier] []] [0] = false ∧
    verifyKernelVC ⟨"metal_ok", .workgroup, 256, 64, 0, 1, [.store .shared ⟨0, 32⟩]⟩
      [.branch true [.barrier .threadgroupBarrier] []] [0] = true :=
  ⟨rfl, rfl⟩

end AprenderLean.Core.Kernel
