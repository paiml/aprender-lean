import AprenderLeanCore.Kernel.Proofs.VCBridge

/-!
# AprenderLean.Core.Kernel.NegativeBugs.GpuSyncBugs

45 paired GPU kernel bug counterexamples (Groups 1–4):
- Group 1 (`gpu_bug_01`..`11`): Divergent barriers across all 11 `BarrierKind` variants.
- Group 2 (`gpu_bug_12`..`20`): Shared-memory visibility and async pipeline ordering bugs.
- Group 3 (`gpu_bug_21`..`30`): Blackwell `tcgen05` TMEM lifecycle bugs.
- Group 4 (`gpu_bug_31`..`45`): Global/shared/TMEM OOB, cluster rank, disjointness, races, coverage, and assertions.

Every theorem proves BOTH that the buggy kernel is rejected and that its fixed pair passes.
-/

namespace AprenderLean.Core.Kernel

-- Group 1: Divergent barrier bugs across all 11 BarrierKind variants (11 pairs)

theorem gpu_bug_01_divergent_bar_sync :
    (stepCfgOps SyncState.init [.branch false [.barrier .barSync] []] = none ∧
     ¬ UniformBarriers [.branch false [.barrier .barSync] []]) ∧
    UniformBarriers [.branch true [.barrier .barSync] []] := by
  refine ⟨⟨rfl, fun h => ?_⟩, ?_⟩
  · exact uniformBarrier_nonuniform_rejects_barrier .barSync (h _ (List.Mem.head _))
  · exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

theorem gpu_bug_02_divergent_workgroup_barrier :
    (stepCfgOps SyncState.init [.branch false [] [.barrier .workgroupBarrier]] = none ∧
     ¬ UniformBarriers [.branch false [] [.barrier .workgroupBarrier]]) ∧
    UniformBarriers [.branch true [] [.barrier .workgroupBarrier]] := by
  refine ⟨⟨rfl, fun h => ?_⟩, ?_⟩
  · have h1 := h _ (List.Mem.head _)
    simp [uniformBarrier, noBarriers] at h1
  · exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

theorem gpu_bug_03_divergent_threadgroup_barrier :
    (stepCfgOps SyncState.init [.branch false [.branch true [.barrier .threadgroupBarrier] []] []] = none ∧
     ¬ UniformBarriers [.branch false [.branch true [.barrier .threadgroupBarrier] []] []]) ∧
    UniformBarriers [.branch true [.branch true [.barrier .threadgroupBarrier] []] []] := by
  refine ⟨⟨rfl, UniformBarriers_rejects_nested_divergent .threadgroupBarrier⟩, ?_⟩
  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

theorem gpu_bug_04_divergent_mbarrier_arrive :
    (stepCfgOps SyncState.init [.branch false [.barrier .mbarrierArrive] []] = none ∧
     ¬ UniformBarriers [.branch false [.barrier .mbarrierArrive] []]) ∧
    UniformBarriers [.branch true [.barrier .mbarrierArrive] []] := by
  refine ⟨⟨rfl, fun h => uniformBarrier_nonuniform_rejects_barrier .mbarrierArrive (h _ (List.Mem.head _))⟩, ?_⟩
  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

theorem gpu_bug_05_divergent_mbarrier_wait :
    (stepCfgOps SyncState.init [.branch false [.barrier .mbarrierWait] []] = none ∧
     ¬ UniformBarriers [.branch false [.barrier .mbarrierWait] []]) ∧
    UniformBarriers [.branch true [.barrier .mbarrierWait] []] := by
  refine ⟨⟨rfl, fun h => uniformBarrier_nonuniform_rejects_barrier .mbarrierWait (h _ (List.Mem.head _))⟩, ?_⟩
  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

theorem gpu_bug_06_divergent_cp_async_commit :
    (stepCfgOps SyncState.init [.branch false [.barrier .cpAsyncCommit] []] = none ∧
     ¬ UniformBarriers [.branch false [.barrier .cpAsyncCommit] []]) ∧
    UniformBarriers [.branch true [.barrier .cpAsyncCommit] []] := by
  refine ⟨⟨rfl, fun h => uniformBarrier_nonuniform_rejects_barrier .cpAsyncCommit (h _ (List.Mem.head _))⟩, ?_⟩
  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init)
    (st' := { SyncState.init with sharedClean := false, asyncPending := 1 }) rfl

theorem gpu_bug_07_divergent_cp_async_wait :
    (stepCfgOps SyncState.init [.branch false [.barrier .cpAsyncWait] []] = none ∧
     ¬ UniformBarriers [.branch false [.barrier .cpAsyncWait] []]) ∧
    UniformBarriers [.branch true [.barrier .cpAsyncWait] []] := by
  refine ⟨⟨rfl, fun h => uniformBarrier_nonuniform_rejects_barrier .cpAsyncWait (h _ (List.Mem.head _))⟩, ?_⟩
  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

theorem gpu_bug_08_divergent_tma_wait :
    (stepCfgOps SyncState.init [.branch false [.barrier .tmaWait] []] = none ∧
     ¬ UniformBarriers [.branch false [.barrier .tmaWait] []]) ∧
    UniformBarriers [.branch true [.barrier .tmaWait] []] := by
  refine ⟨⟨rfl, fun h => uniformBarrier_nonuniform_rejects_barrier .tmaWait (h _ (List.Mem.head _))⟩, ?_⟩
  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

theorem gpu_bug_09_divergent_proxy_fence :
    (stepCfgOps SyncState.init [.branch false [.barrier .proxyFence] []] = none ∧
     ¬ UniformBarriers [.branch false [.barrier .proxyFence] []]) ∧
    UniformBarriers [.branch true [.barrier .proxyFence] []] := by
  refine ⟨⟨rfl, fun h => uniformBarrier_nonuniform_rejects_barrier .proxyFence (h _ (List.Mem.head _))⟩, ?_⟩
  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

theorem gpu_bug_10_divergent_dsmem_fence :
    (stepCfgOps SyncState.init [.branch false [.barrier .dsmemFence] []] = none ∧
     ¬ UniformBarriers [.branch false [.barrier .dsmemFence] []]) ∧
    UniformBarriers [.branch true [.barrier .dsmemFence] []] := by
  refine ⟨⟨rfl, fun h => uniformBarrier_nonuniform_rejects_barrier .dsmemFence (h _ (List.Mem.head _))⟩, ?_⟩
  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

theorem gpu_bug_11_divergent_cluster_rendezvous :
    (stepCfgOps SyncState.init [.branch false [] [.branch true [] [.barrier .clusterRendezvous]]] = none ∧
     ¬ UniformBarriers [.branch false [] [.branch true [] [.barrier .clusterRendezvous]]]) ∧
    UniformBarriers [.branch true [] [.branch true [] [.barrier .clusterRendezvous]]] := by
  refine ⟨⟨rfl, fun h => uniformBarrier_nonuniform_rejects_else_nested_barrier .clusterRendezvous (h _ (List.Mem.head _))⟩, ?_⟩
  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st' := SyncState.init) rfl

-- Group 2: Shared-memory visibility and async pipeline ordering bugs (9 pairs)

theorem gpu_bug_12_shared_store_missing_bar_sync :
    (stepCfgOps SyncState.init [.stmt (.store .shared ⟨0, 16⟩)]).map SyncState.sharedClean = some false ∧
    (stepCfgOps SyncState.init [.stmt (.store .shared ⟨0, 16⟩), .barrier .barSync]).map SyncState.sharedClean = some true :=
  ⟨rfl, rfl⟩

theorem gpu_bug_13_shared_store_only_mbarrier_arrive :
    (stepCfgOps SyncState.init [.stmt (.store .shared ⟨0, 16⟩), .barrier .mbarrierArrive]).map SyncState.sharedClean = some false ∧
    (stepCfgOps SyncState.init [.stmt (.store .shared ⟨0, 16⟩), .barrier .mbarrierArrive, .barrier .mbarrierWait]).map SyncState.sharedClean = some true :=
  ⟨rfl, rfl⟩

theorem gpu_bug_14_cp_async_commit_missing_wait :
    (stepCfgOps SyncState.init [.barrier .cpAsyncCommit]).map SyncState.asyncPending = some 1 ∧
    (stepCfgOps SyncState.init [.barrier .cpAsyncCommit, .barrier .cpAsyncWait]).map SyncState.asyncPending = some 0 :=
  ⟨rfl, rfl⟩

theorem gpu_bug_15_double_cp_async_commit_unwaited :
    (stepCfgOps SyncState.init [.barrier .cpAsyncCommit, .barrier .cpAsyncCommit]).map SyncState.asyncPending = some 2 ∧
    (stepCfgOps SyncState.init [.barrier .cpAsyncCommit, .barrier .cpAsyncCommit, .barrier .tmaWait]).map SyncState.asyncPending = some 0 :=
  ⟨rfl, rfl⟩

theorem gpu_bug_16_shared_store_in_then_branch_unjoined :
    (stepCfgOps SyncState.init [.branch true [.stmt (.store .shared ⟨0, 8⟩)] []]).map SyncState.sharedClean = some false ∧
    (stepCfgOps SyncState.init [.branch true [.stmt (.store .shared ⟨0, 8⟩)] [], .barrier .barSync]).map SyncState.sharedClean = some true :=
  ⟨rfl, rfl⟩

theorem gpu_bug_17_shared_store_in_else_branch_unjoined :
    (stepCfgOps SyncState.init [.branch true [] [.stmt (.store .shared ⟨0, 8⟩)]]).map SyncState.sharedClean = some false ∧
    (stepCfgOps SyncState.init [.branch true [] [.stmt (.store .shared ⟨0, 8⟩)], .barrier .workgroupBarrier]).map SyncState.sharedClean = some true :=
  ⟨rfl, rfl⟩

theorem gpu_bug_18_cp_async_in_branch_max_pending :
    (stepCfgOps SyncState.init [.branch true [.barrier .cpAsyncCommit] []]).map SyncState.asyncPending = some 1 ∧
    (stepCfgOps SyncState.init [.branch true [.barrier .cpAsyncCommit] [], .barrier .cpAsyncWait]).map SyncState.asyncPending = some 0 :=
  ⟨rfl, rfl⟩

theorem gpu_bug_19_post_barrier_shared_store_dirty :
    (stepCfgOps SyncState.init [.barrier .barSync, .stmt (.store .shared ⟨0, 32⟩)]).map SyncState.sharedClean = some false ∧
    (stepCfgOps SyncState.init [.barrier .barSync, .stmt (.store .shared ⟨0, 32⟩), .barrier .barSync]).map SyncState.sharedClean = some true :=
  ⟨rfl, rfl⟩

theorem gpu_bug_20_cp_async_after_wait_dirty :
    (stepCfgOps SyncState.init [.barrier .cpAsyncCommit, .barrier .cpAsyncWait, .barrier .cpAsyncCommit]).map SyncState.asyncPending = some 1 ∧
    (stepCfgOps SyncState.init [.barrier .cpAsyncCommit, .barrier .cpAsyncWait, .barrier .cpAsyncCommit, .barrier .cpAsyncWait]).map SyncState.asyncPending = some 0 :=
  ⟨rfl, rfl⟩

-- Group 3: Blackwell tcgen05 TMEM lifecycle bugs (10 pairs)

theorem gpu_bug_21_tmem_use_before_alloc_load :
    ¬ TmemLifecycle [.load, .dealloc] ∧ TmemLifecycle [.alloc, .load, .dealloc] :=
  ⟨by simp [TmemLifecycle, tmemValidTrace, tmemTrace, tmemStep], rfl⟩

theorem gpu_bug_22_tmem_use_before_alloc_store :
    ¬ TmemLifecycle [.store, .dealloc] ∧ TmemLifecycle [.alloc, .store, .dealloc] :=
  ⟨by simp [TmemLifecycle, tmemValidTrace, tmemTrace, tmemStep], rfl⟩

theorem gpu_bug_23_tmem_dealloc_without_alloc :
    ¬ TmemLifecycle [.dealloc] ∧ TmemLifecycle [.alloc, .dealloc] :=
  ⟨by simp [TmemLifecycle, tmemValidTrace, tmemTrace, tmemStep], rfl⟩

theorem gpu_bug_24_tmem_double_alloc :
    ¬ TmemLifecycle [.alloc, .alloc, .dealloc] ∧ TmemLifecycle [.alloc, .store, .dealloc] :=
  ⟨by simp [TmemLifecycle, tmemValidTrace, tmemTrace, tmemStep], rfl⟩

theorem gpu_bug_25_tmem_double_dealloc :
    ¬ TmemLifecycle [.alloc, .dealloc, .dealloc] ∧ TmemLifecycle [.alloc, .dealloc] :=
  ⟨by simp [TmemLifecycle, tmemValidTrace, tmemTrace, tmemStep], rfl⟩

theorem gpu_bug_26_tmem_use_after_free_load :
    ¬ TmemLifecycle [.alloc, .dealloc, .load] ∧ TmemLifecycle [.alloc, .load, .dealloc] :=
  ⟨by simp [TmemLifecycle, tmemValidTrace, tmemTrace, tmemStep], rfl⟩

theorem gpu_bug_27_tmem_use_after_free_store :
    ¬ TmemLifecycle [.alloc, .dealloc, .store] ∧ TmemLifecycle [.alloc, .store, .dealloc] :=
  ⟨by simp [TmemLifecycle, tmemValidTrace, tmemTrace, tmemStep], rfl⟩

theorem gpu_bug_28_tmem_realloc_after_dealloc :
    ¬ TmemLifecycle [.alloc, .dealloc, .alloc] ∧ TmemLifecycle [.alloc, .store, .load, .dealloc] :=
  ⟨by simp [TmemLifecycle, tmemValidTrace, tmemTrace, tmemStep], rfl⟩

theorem gpu_bug_29_tmem_leak_missing_dealloc :
    ¬ TmemLifecycle [.alloc, .store, .load] ∧ TmemLifecycle [.alloc, .store, .load, .dealloc] :=
  ⟨by simp [TmemLifecycle, tmemValidTrace, tmemTrace, tmemStep], rfl⟩

theorem gpu_bug_30_tmem_branch_lifecycle_mismatch :
    stepCfgOps SyncState.init [.branch true [.tmem .alloc] []] = none ∧
    (stepCfgOps SyncState.init [.branch true [.tmem .alloc] [.tmem .alloc], .tmem .dealloc]).map SyncState.tmem = some .deallocated :=
  ⟨rfl, rfl⟩

-- Group 4: Memory OOB, cluster rank, disjointness, races, coverage, and assertions (15 pairs)

theorem gpu_bug_31_global_load_oob :
    ¬ KernelNoOobGlobal [⟨96, 64⟩] 128 ∧ KernelNoOobGlobal [⟨64, 64⟩] 128 := by
  refine ⟨fun h => ?_, spansWithinCheck_sound (by decide)⟩
  have h1 := h ⟨96, 64⟩ (List.Mem.head _)
  dsimp only [AccessSpan.within, AccessSpan.endAddr] at h1
  omega

theorem gpu_bug_32_global_store_oob :
    verifyKernelVC ⟨"g_oob", .cta, 64, 64, 64, 4, [.store .global ⟨32, 48⟩]⟩ [] [0] = false ∧
    verifyKernelVC ⟨"g_ok", .cta, 64, 64, 64, 4, [.store .global ⟨32, 32⟩]⟩ [] [0] = true :=
  ⟨rfl, rfl⟩

theorem gpu_bug_33_shared_load_oob :
    verifyKernelVC ⟨"s_oob", .cta, 64, 64, 64, 4, [.load .shared ⟨48, 32⟩]⟩ [] [0] = false ∧
    verifyKernelVC ⟨"s_ok", .cta, 64, 64, 64, 4, [.load .shared ⟨32, 32⟩]⟩ [] [0] = true :=
  ⟨rfl, rfl⟩

theorem gpu_bug_34_shared_store_oob :
    ¬ KernelNoOobShared [⟨100, 50⟩] 128 ∧ KernelNoOobShared [⟨64, 64⟩] 128 := by
  refine ⟨fun h => ?_, spansWithinCheck_sound (by decide)⟩
  have h1 := h ⟨100, 50⟩ (List.Mem.head _)
  dsimp only [AccessSpan.within, AccessSpan.endAddr] at h1
  omega

theorem gpu_bug_35_tmem_load_oob :
    verifyKernelVC ⟨"t_oob", .cta, 64, 64, 64, 4, [.load .tmem ⟨32, 64⟩]⟩ [] [0] = false ∧
    verifyKernelVC ⟨"t_ok", .cta, 64, 64, 64, 4, [.load .tmem ⟨0, 64⟩]⟩ [] [0] = true :=
  ⟨rfl, rfl⟩

theorem gpu_bug_36_tmem_store_oob :
    ¬ KernelNoOobTmem [⟨64, 1⟩] 64 ∧ KernelNoOobTmem [⟨63, 1⟩] 64 := by
  refine ⟨fun h => ?_, spansWithinCheck_sound (by decide)⟩
  have h1 := h ⟨64, 1⟩ (List.Mem.head _)
  dsimp only [AccessSpan.within, AccessSpan.endAddr] at h1
  omega

theorem gpu_bug_37_cluster_rank_eq_size :
    ¬ KernelNoOobClusterRank [0, 4] 4 ∧ KernelNoOobClusterRank [0, 3] 4 := by
  refine ⟨fun h => ?_, vc_cluster_rank_no_oob (by decide)⟩
  have h1 := h 4 (List.Mem.tail _ (List.Mem.head _))
  omega

theorem gpu_bug_38_cluster_rank_gt_size :
    verifyKernelVC ⟨"c_oob", .cluster, 64, 64, 64, 4, []⟩ [] [0, 5] = false ∧
    verifyKernelVC ⟨"c_ok", .cluster, 64, 64, 64, 4, []⟩ [] [0, 3] = true :=
  ⟨rfl, rfl⟩

theorem gpu_bug_39_cluster_empty_zero_size :
    ¬ KernelNoOobClusterRank [0] 0 ∧ KernelNoOobClusterRank [0] 1 := by
  refine ⟨fun h => ?_, vc_cluster_rank_no_oob (by decide)⟩
  have h1 := h 0 (List.Mem.head _)
  omega

theorem gpu_bug_40_overlapping_cta_writes :
    ¬ KernelDisjointWrites (fun t => ⟨t, 2⟩) 4 ∧
    KernelDisjointWrites (fun t => ⟨t * 2, 2⟩) 4 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := h 0 1 (by omega) (by omega) (by omega)
    dsimp only [AccessSpan.disjoint, AccessSpan.endAddr] at h1
    omega
  · intro t₁ t₂ _ _ hne
    dsimp only [AccessSpan.disjoint, AccessSpan.endAddr]
    omega

theorem gpu_bug_41_constant_addr_write_collision :
    ¬ KernelDisjointWrites (fun _ => ⟨0, 4⟩) 2 ∧
    KernelDisjointWrites (fun t => ⟨t * 4, 4⟩) 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := h 0 1 (by omega) (by omega) (by omega)
    dsimp only [AccessSpan.disjoint, AccessSpan.endAddr] at h1
    omega
  · intro t₁ t₂ _ _ hne
    dsimp only [AccessSpan.disjoint, AccessSpan.endAddr]
    omega

theorem gpu_bug_42_shared_write_read_race :
    ¬ KernelNoSharedRace (fun t => ⟨t * 4, 4⟩) (fun _ => ⟨0, 4⟩) 2 ∧
    KernelNoSharedRace (fun t => ⟨t * 4, 4⟩) (fun t => ⟨t * 4, 4⟩) 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (h 0 1 (by omega) (by omega) (by omega)).2
    dsimp only [AccessSpan.disjoint, AccessSpan.endAddr] at h1
    omega
  · have hd : KernelDisjointWrites (fun t => ⟨t * 4, 4⟩) 2 := by
      intro t₁ t₂ _ _ hne
      dsimp only [AccessSpan.disjoint, AccessSpan.endAddr]
      omega
    exact KernelNoSharedRace_of_disjoint hd hd

theorem gpu_bug_43_shared_partial_overlap_race :
    ¬ KernelNoSharedRace (fun t => ⟨t * 4, 4⟩) (fun t => ⟨t * 2, 4⟩) 2 ∧
    KernelNoSharedRace (fun t => ⟨t * 8, 4⟩) (fun t => ⟨t * 8 + 4, 4⟩) 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (h 0 1 (by omega) (by omega) (by omega)).2
    dsimp only [AccessSpan.disjoint, AccessSpan.endAddr] at h1
    omega
  · refine KernelNoSharedRace_of_disjoint ?_ ?_
    · intro t₁ t₂ _ _ hne
      dsimp only [AccessSpan.disjoint, AccessSpan.endAddr]
      omega
    · intro t₁ t₂ _ _ hne
      dsimp only [AccessSpan.disjoint, AccessSpan.endAddr]
      omega

theorem gpu_bug_44_missing_last_elem_coverage :
    ¬ KernelWritesAllElems (fun t => ⟨t * 4, 4⟩) 3 13 ∧
    KernelWritesAllElems (fun t => ⟨t * 4, 4⟩) 4 13 := by
  refine ⟨fun h => ?_, KernelWritesAllElems_of_tiled (by omega) (by omega)⟩
  rcases h 12 (by omega) with ⟨t, ht, _, hhi⟩
  dsimp only [AccessSpan.endAddr] at hhi
  omega

theorem gpu_bug_45_false_assert_not_redundant :
    ¬ KernelAssertRedundant (fun env => env 0 ≤ 10) ⟨.le, .var 0, .const 8⟩ ∧
    KernelAssertRedundant (fun env => env 0 ≤ 8) ⟨.le, .var 0, .const 8⟩ := by
  refine ⟨fun h => ?_, KernelAssertRedundant_of_var_le 0 8⟩
  have h1 := h (fun _ => 10) (by dsimp; omega)
  dsimp only [evalReqPred, evalReqCmp, evalReqExpr] at h1
  omega

end AprenderLean.Core.Kernel
