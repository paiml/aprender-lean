import AprenderLeanCore.Kernel.ControlFlow
import AprenderLeanCore.Quantize

/-!
# AprenderLean.Core.Kernel.Contracts

All 13 declarative `Prop` safety specifications for universal GPU + CPU SIMD +
quantized kernel verification:
1. `KernelNoOobGlobal`
2. `KernelNoOobShared`
3. `KernelDisjointWrites`
4. `KernelNoSharedRace`
5. `KernelWritesAllElems`
6. `UniformBarriers`
7. `TmemLifecycle`
8. `KernelNoOobTmem`
9. `KernelNoOobClusterRank`
10. `KernelAssertRedundant`
11. `SimdTailCoverage`
12. `SimdAligned`
13. `QuantBlockBounds` (bridged to `AprenderLeanCore.Quantize`)
-/

namespace AprenderLean.Core.Kernel

/-- 1. Every global memory access span stays within `cap`. -/
def KernelNoOobGlobal (spans : List AccessSpan) (cap : Nat) : Prop :=
  ∀ s ∈ spans, s.within cap

/-- 2. Every shared memory access span stays within `cap`. -/
def KernelNoOobShared (spans : List AccessSpan) (cap : Nat) : Prop :=
  ∀ s ∈ spans, s.within cap

/-- 3. Distinct threads write to pairwise disjoint output spans. -/
def KernelDisjointWrites (writeSpan : Nat → AccessSpan) (numThreads : Nat) : Prop :=
  ∀ t₁ t₂ : Nat, t₁ < numThreads → t₂ < numThreads → t₁ ≠ t₂ →
    (writeSpan t₁).disjoint (writeSpan t₂)

/-- 4. Shared memory accesses across distinct threads within a barrier-free phase
are pairwise write/write and write/read disjoint. -/
def KernelNoSharedRace (writeSpan readSpan : Nat → AccessSpan) (numThreads : Nat) : Prop :=
  ∀ t₁ t₂ : Nat, t₁ < numThreads → t₂ < numThreads → t₁ ≠ t₂ →
    (writeSpan t₁).disjoint (writeSpan t₂) ∧ (writeSpan t₁).disjoint (readSpan t₂)

/-- 5. Every output element `i < totalElems` is covered by some thread's write span. -/
def KernelWritesAllElems (writeSpan : Nat → AccessSpan) (numThreads totalElems : Nat) : Prop :=
  ∀ i < totalElems, ∃ t < numThreads,
    (writeSpan t).base ≤ i ∧ i < (writeSpan t).endAddr

/-- 6. Every CFG operation in the kernel satisfies uniform barrier convergence. -/
def UniformBarriers (ops : List CfgOp) : Prop :=
  ∀ op ∈ ops, uniformBarrier op

/-- 7. TMEM operation trace obeys `unallocated → live → deallocated` with no UAF/leak. -/
def TmemLifecycle (ops : List TmemOp) : Prop :=
  tmemValidTrace ops

/-- 8. Every TMEM access span stays within `tmemCap`. -/
def KernelNoOobTmem (spans : List AccessSpan) (tmemCap : Nat) : Prop :=
  ∀ s ∈ spans, s.within tmemCap

/-- 9. Every DSMEM / cluster rank access targets a valid rank `< clusterSize`. -/
def KernelNoOobClusterRank (ranks : List Nat) (clusterSize : Nat) : Prop :=
  ∀ r ∈ ranks, r < clusterSize

/-- 10. A runtime kernel assertion predicate is redundant under precondition `pre`. -/
def KernelAssertRedundant (pre : (Nat → Nat) → Prop) (pred : ReqPred) : Prop :=
  ∀ env : Nat → Nat, pre env → evalReqPred env pred

/-- 11. SIMD vector loop with `iters` iterations of width `lanes` covers all `n` elements. -/
def SimdTailCoverage (iters lanes n : Nat) : Prop :=
  n ≤ iters * lanes

/-- 12. Base pointer offset is aligned to a positive `alignment` byte boundary. -/
def SimdAligned (base alignment : Nat) : Prop :=
  0 < alignment ∧ alignment ∣ base

/-- 13. Quantized kernel buffer of `bufBytes` covers `n` elements in `QuantFormat` `f`. -/
def QuantBlockBounds (f : AprenderLean.Core.QuantFormat) (n bufBytes : Nat) : Prop :=
  n ≤ AprenderLean.Core.paddedElems f n ∧ AprenderLean.Core.encodedBytes f n ≤ bufBytes

theorem KernelNoOobGlobal_mono {spans : List AccessSpan} {c₁ c₂ : Nat}
    (h : KernelNoOobGlobal spans c₁) (hle : c₁ ≤ c₂) :
    KernelNoOobGlobal spans c₂ :=
  fun s hs => AccessSpan.within_mono (h s hs) hle

theorem KernelNoOobShared_mono {spans : List AccessSpan} {c₁ c₂ : Nat}
    (h : KernelNoOobShared spans c₁) (hle : c₁ ≤ c₂) :
    KernelNoOobShared spans c₂ :=
  fun s hs => AccessSpan.within_mono (h s hs) hle

theorem KernelNoOobTmem_mono {spans : List AccessSpan} {c₁ c₂ : Nat}
    (h : KernelNoOobTmem spans c₁) (hle : c₁ ≤ c₂) :
    KernelNoOobTmem spans c₂ :=
  fun s hs => AccessSpan.within_mono (h s hs) hle

theorem KernelDisjointWrites_symm {writeSpan : Nat → AccessSpan} {numThreads t₁ t₂ : Nat}
    (h : KernelDisjointWrites writeSpan numThreads)
    (ht₁ : t₁ < numThreads) (ht₂ : t₂ < numThreads) (hne : t₁ ≠ t₂) :
    (writeSpan t₂).disjoint (writeSpan t₁) :=
  AccessSpan.disjoint_symm (h t₁ t₂ ht₁ ht₂ hne)

theorem KernelNoSharedRace_of_disjoint {writeSpan readSpan : Nat → AccessSpan} {numThreads : Nat}
    (hw : KernelDisjointWrites writeSpan numThreads)
    (hrw : ∀ t₁ t₂, t₁ < numThreads → t₂ < numThreads → t₁ ≠ t₂ →
      (writeSpan t₁).disjoint (readSpan t₂)) :
    KernelNoSharedRace writeSpan readSpan numThreads :=
  fun t₁ t₂ ht₁ ht₂ hne => ⟨hw t₁ t₂ ht₁ ht₂ hne, hrw t₁ t₂ ht₁ ht₂ hne⟩

theorem KernelWritesAllElems_of_cover {totalElems : Nat} :
    KernelWritesAllElems (fun t => ⟨t, 1⟩) totalElems totalElems := by
  intro i hi
  exact ⟨i, hi, Nat.le_refl i, by simp [AccessSpan.endAddr]⟩

theorem UniformBarriers_nil : UniformBarriers [] := by
  intro _ h
  cases h

theorem UniformBarriers_cons {op : CfgOp} {ops : List CfgOp}
    (hOp : uniformBarrier op) (hOps : UniformBarriers ops) :
    UniformBarriers (op :: ops) := by
  intro x hx
  cases hx with
  | head => exact hOp
  | tail _ hMem => exact hOps x hMem

theorem TmemLifecycle_alloc_dealloc :
    TmemLifecycle [.alloc, .store, .load, .dealloc] :=
  tmemValidTrace_alloc_use_dealloc

theorem KernelNoOobClusterRank_mono {ranks : List Nat} {c₁ c₂ : Nat}
    (h : KernelNoOobClusterRank ranks c₁) (hle : c₁ ≤ c₂) :
    KernelNoOobClusterRank ranks c₂ :=
  fun r hr => Nat.lt_of_lt_of_le (h r hr) hle

theorem KernelAssertRedundant_of_valid {pre : (Nat → Nat) → Prop} {a b : Nat} (h : a ≤ b) :
    KernelAssertRedundant pre ⟨.le, .const a, .const b⟩ :=
  fun env _ => evalReqPred_const_le env h

theorem SimdTailCoverage_exact {lanes n : Nat} (hl : 0 < lanes) :
    SimdTailCoverage (AprenderLean.Core.ceilDiv n lanes) lanes n :=
  AprenderLean.Core.ceilDiv_mul_ge hl

theorem SimdAligned_mul {k alignment : Nat} (hPos : 0 < alignment) :
    SimdAligned (k * alignment) alignment :=
  ⟨hPos, ⟨k, Nat.mul_comm k alignment⟩⟩

theorem QuantBlockBounds_of_padded (f : AprenderLean.Core.QuantFormat) {n bufBytes : Nat}
    (hBuf : AprenderLean.Core.encodedBytes f n ≤ bufBytes) :
    QuantBlockBounds f n bufBytes :=
  ⟨AprenderLean.Core.paddedElems_ge f n, hBuf⟩

theorem KernelNoOobGlobal_load_within {k : KernelFunc} {sp : AccessSpan}
    (hSafe : KernelNoOobGlobal (k.spansIn .global) k.globalCap)
    (hMem : KernelStmt.load .global sp ∈ k.stmts) :
    sp.within k.globalCap :=
  hSafe sp (KernelFunc.mem_spansIn_of_load hMem)

theorem KernelNoOobShared_store_within {k : KernelFunc} {sp : AccessSpan}
    (hSafe : KernelNoOobShared (k.spansIn .shared) k.sharedCap)
    (hMem : KernelStmt.store .shared sp ∈ k.stmts) :
    sp.within k.sharedCap :=
  hSafe sp (KernelFunc.mem_spansIn_of_store hMem)

theorem KernelNoOobTmem_load_within {k : KernelFunc} {sp : AccessSpan}
    (hSafe : KernelNoOobTmem (k.spansIn .tmem) k.tmemCap)
    (hMem : KernelStmt.load .tmem sp ∈ k.stmts) :
    sp.within k.tmemCap :=
  hSafe sp (KernelFunc.mem_spansIn_of_load hMem)

theorem KernelWritesAllElems_of_tiled {numThreads tileW totalElems : Nat}
    (hPos : 0 < tileW) (hCov : totalElems ≤ numThreads * tileW) :
    KernelWritesAllElems (fun t => ⟨t * tileW, tileW⟩) numThreads totalElems := by
  intro i hi
  have hiMul : i < numThreads * tileW := Nat.lt_of_lt_of_le hi hCov
  have hDiv : i / tileW < numThreads := by
    rw [Nat.div_lt_iff_lt_mul hPos]
    exact hiMul
  refine ⟨i / tileW, hDiv, ?_, ?_⟩
  · dsimp only
    have hEq := Nat.div_add_mod i tileW
    rw [Nat.mul_comm] at hEq
    omega
  · dsimp only [AccessSpan.endAddr]
    have hEq := Nat.div_add_mod i tileW
    have hMod := Nat.mod_lt i hPos
    rw [Nat.mul_comm] at hEq
    omega

theorem UniformBarriers_rejects_nested_divergent (b : BarrierKind) :
    ¬ UniformBarriers [.branch false [.branch true [.barrier b] []] []] := by
  intro h
  exact uniformBarrier_nonuniform_rejects_nested_barrier b
    (h (.branch false [.branch true [.barrier b] []] []) (List.Mem.head _))

theorem TmemLifecycle_no_uaf {ops : List TmemOp} (h : TmemLifecycle ops) (op : TmemOp) :
    tmemTrace .unallocated (ops ++ [op]) = none :=
  tmem_validTrace_rejects_trailing_op ops op h

theorem KernelAssertRedundant_of_var_le (id bound : Nat) :
    KernelAssertRedundant (fun env => env id ≤ bound) ⟨.le, .var id, .const bound⟩ :=
  fun _ h => h

end AprenderLean.Core.Kernel
