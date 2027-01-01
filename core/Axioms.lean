import Lean
import AprenderLeanCore

open Lean in
def aplPinned : List Name := [``propext, ``Classical.choice, ``Quot.sound]

open Lean in
private def aplUsedConstants (ci : ConstantInfo) : Array Name :=
  let ts := ci.type.getUsedConstants
  match ci.value? with
  | some v => ts ++ v.getUsedConstants
  | none => ts

open Lean in
private partial def aplWalkAxioms (env : Environment) (c : Name) :
    StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains c then return
  modify fun (v, a) => (v.insert c, a)
  match env.find? c with
  | some (.axiomInfo _) => modify fun (v, a) => (v, a.push c)
  | some ci => for d in aplUsedConstants ci do aplWalkAxioms env d
  | none => pure ()

open Lean Elab Command in
elab "apl_axioms_subset " roots:ident* : command => do
  let env ← getEnv
  let localBad := env.constants.map₂.foldl (init := (#[] : Array Name)) fun acc declName ci =>
    match ci with
    | .axiomInfo _ => acc.push declName
    | _ => acc
  if !localBad.isEmpty then
    logError m!"FORBIDDEN-LOCAL-AXIOM: {localBad.toList}"
  let mut clean : NameSet := {}
  for root in roots do
    let n := root.getId
    unless env.contains n do
      logErrorAt root m!"MISSING-ROOT {n}"
      continue
    let (_, (visited', axioms)) := (aplWalkAxioms env n).run (clean, #[])
    let extra := axioms.toList.filter (fun a => !aplPinned.contains a)
    if extra.isEmpty then
      clean := visited'
    else
      logErrorAt root m!"AXIOMS {n}: {extra} outside the pinned set"

open Lean Elab Command in
elab "apl_no_custom_axioms " prefixIdent:ident : command => do
  let env ← getEnv
  let pfx := prefixIdent.getId
  if !env.header.moduleNames.contains pfx then
    logErrorAt prefixIdent m!"MISSING-ROOT-IMPORT {pfx}"
    return
  let mut bad : Array (Name × Name) := #[]
  for (declName, ci) in env.constants.map₁ do
    if let .axiomInfo _ := ci then
      if let some modIdx := env.getModuleIdxFor? declName then
        if h : modIdx.toNat < env.header.moduleNames.size then
          let modName := env.header.moduleNames[modIdx.toNat]
          if modName == pfx || pfx.isPrefixOf modName then
            bad := bad.push (declName, modName)
  bad := env.constants.map₂.foldl (init := bad) fun acc declName ci =>
    match ci with
    | .axiomInfo _ => acc.push (declName, `Axioms)
    | _ => acc
  if !bad.isEmpty then
    logErrorAt prefixIdent m!"FORBIDDEN-AXIOM {pfx}: {bad.toList}"
  for modName in env.header.moduleNames do
    if modName == pfx || pfx.isPrefixOf modName then
      IO.println s!"APL-LOADED-MODULE {modName}"

apl_no_custom_axioms AprenderLeanCore

apl_axioms_subset
  AprenderLean.Core.numElements_nil
  AprenderLean.Core.numElements_cons
  AprenderLean.Core.numElements_pos
  AprenderLean.Core.numElements_append
  AprenderLean.Core.ceilDiv_mul_ge
  AprenderLean.Core.ceilDiv_mono
  AprenderLean.Core.ceilDiv_mul_cancel
  AprenderLean.Core.headDim_pos_of_hidden_pos
  AprenderLean.Core.gqa_kv_heads_le
  AprenderLean.Core.axisBroadcastCompat_refl
  AprenderLean.Core.axisBroadcastCompat_symm
  AprenderLean.Core.axisBroadcastDim_comm
  AprenderLean.Core.QuantFormat.blockSize_pos
  AprenderLean.Core.QuantFormat.blockBytes_pos
  AprenderLean.Core.paddedElems_ge
  AprenderLean.Core.encodedBytes_mono
  AprenderLean.Core.encodedBytes_pos
  AprenderLean.Core.clampInt_bounds
  AprenderLean.Core.clampInt_idempotent
  AprenderLean.Core.flatIdx2D_lt
  AprenderLean.Core.flatIdx2D_div
  AprenderLean.Core.flatIdx2D_mod
  AprenderLean.Core.flatIdx2D_injective
  AprenderLean.Core.flatIdx3D_lt
  AprenderLean.Core.slice_elem_lt
  AprenderLean.Core.fullTiles_mul_add_tailLen
  AprenderLean.Core.tailLen_lt
  AprenderLean.Core.fullTiles_le_tileCount
  AprenderLean.Core.tileCount_mul_ge
  AprenderLean.Core.fullTile_elem_lt
  AprenderLean.Core.tail_elem_lt
  AprenderLean.Core.tile_elem_lt
  AprenderLean.Core.tileLen_le_tileSize
  AprenderLean.Core.tile_index_injective
  AprenderLean.Core.tile2D_flatIdx_lt
  AprenderLean.Core.Pretrain.PV001.ofLinear_valid
  AprenderLean.Core.Pretrain.PV001.toLinear_ofLinear
  AprenderLean.Core.Pretrain.PV001.ofLinear_toLinear
  AprenderLean.Core.Pretrain.PV001.resume_equiv_continuous
  AprenderLean.Core.Pretrain.PV002.no_future_attention
  AprenderLean.Core.Pretrain.PV002.no_cross_doc_attention
  AprenderLean.Core.Pretrain.PV002.self_attention_allowed
  AprenderLean.Core.Pretrain.PV002.future_weight_zero
  AprenderLean.Core.Pretrain.PV002.cross_doc_weight_zero
  AprenderLean.Core.Pretrain.PV005.pass_implies_bounds
  AprenderLean.Core.Pretrain.PV005.nan_always_halts
  AprenderLean.Core.Pretrain.PV007.writeTemp_preserves
  AprenderLean.Core.Pretrain.PV007.fsyncTemp_preserves
  AprenderLean.Core.Pretrain.PV007.crashRecover_preserves
  AprenderLean.Core.Pretrain.PV007.atomicRename_preserves
  AprenderLean.Core.AprCode.PV001.airgap_blocks_external
  AprenderLean.Core.AprCode.PV001.telemetry_always_blocked
  AprenderLean.Core.AprCode.PV002.drop_triggers_not_consumed
  AprenderLean.Core.AprCode.PV002.ok_implies_integrity
  AprenderLean.Core.AprCode.PV004.readonly_eval_immutable
  AprenderLean.Core.AprCode.PV004.contract_pin_immutable
  AprenderLean.Core.AprCode.PV004.outside_workspace_blocked
  AprenderLean.Core.AprCode.PV004.pass_requires_measured_green
  AprenderLean.Core.AprCode.PV004.unmeasured_never_passes
  AprenderLean.Core.stridedIdx_zero
  AprenderLean.Core.stridedIdx_step
  AprenderLean.Core.stridedIdx_lt
  AprenderLean.Core.stridedIdx_injective
  AprenderLean.Core.strided2D_lt
  AprenderLean.Core.strided2D_injective
  AprenderLean.Core.transposeIdx_lt
  AprenderLean.Core.transposeIdx_injective
  AprenderLean.Core.packedTileIdx_lt
  AprenderLean.Core.packedTileIdx_injective
  AprenderLean.Core.Speech.chunk_never_exceeds_encoder_limit
  AprenderLean.Core.Speech.cursor_strictly_advances
  AprenderLean.Core.Speech.cursor_never_overshoots
  AprenderLean.Core.Speech.lora_zero_up_eq_base
  AprenderLean.Core.Speech.lora_zero_down_eq_base
  AprenderLean.Core.Speech.lora_zero_scale_eq_base
  AprenderLean.Core.Speech.lora_speaker_isolation
  AprenderLean.Core.Speech.loraRankDot_all_zero_up
  AprenderLean.Core.Speech.loraRankForward_zero_up_eq_base
  AprenderLean.Core.Speech.loraRankForward_zero_scale_eq_base
  AprenderLean.Core.Speech.loraRankForward_speaker_isolation
  AprenderLean.Core.Speech.loraQuantBytes_eq_numBlocks
  AprenderLean.Core.Speech.loraQuantBytes_q4k_pos
  AprenderLean.Core.Speech.loraQuantBytes_q40_pos
  AprenderLean.Core.Speech.loraQuantBytes_mono_rank
  AprenderLean.Core.Speech.loraQuantBytes_mono_dims
  AprenderLean.Core.Speech.totalModelBytes_mono_rank
  AprenderLean.Core.Speech.prefixMin_le
  AprenderLean.Core.Speech.prefixArgmin_le
  AprenderLean.Core.Speech.prefixArgmin_achieves
  AprenderLean.Core.Speech.prefixArgmin_earliest
  AprenderLean.Core.Speech.pathCost_congr
  AprenderLean.Core.Speech.dp_le_pathCost
  AprenderLean.Core.Speech.backtrack_end
  AprenderLean.Core.Speech.backtrack_le_end
  AprenderLean.Core.Speech.backtrack_monotonic
  AprenderLean.Core.Speech.backtrack_cost
  AprenderLean.Core.Speech.optimalPath_monotonic
  AprenderLean.Core.Speech.optimalPath_bounded
  AprenderLean.Core.Speech.optimalPath_global_min
  AprenderLean.Core.Speech.clampNat_le_hi
  AprenderLean.Core.Speech.lo_le_clampNat
  AprenderLean.Core.Speech.clampedStart_bound
  AprenderLean.Core.Speech.clampedStart_strict_mono
  AprenderLean.Core.Speech.private_speaker_always_blocked
  AprenderLean.Core.Speech.gpl_always_blocked
  AprenderLean.Core.Speech.oversized_int4_blocked
  AprenderLean.Core.Speech.missing_cert_blocked
  AprenderLean.Core.Speech.airgap_telemetry_blocked
  AprenderLean.Core.Speech.clean_public_release_allowed
  AprenderLean.Core.Speech.tdt_step_frame_le_total
  AprenderLean.Core.Speech.tdt_step_frame_mono
  AprenderLean.Core.Speech.tdt_blank_strict_progress
  AprenderLean.Core.Speech.tdt_step_sym_lt_maxSym
  AprenderLean.Core.Speech.tdt_measure_decreases
  AprenderLean.Core.Speech.reward_bounded
  AprenderLean.Core.Speech.silence_hallucination_zero_reward
  AprenderLean.Core.Speech.unverified_fixture_zero_reward
  AprenderLean.Core.Speech.checkEdgeBudget_iff
  AprenderLean.Core.Speech.any_alloc_rejected
  AprenderLean.Core.Data.ofLinear_valid
  AprenderLean.Core.Data.advance_valid
  AprenderLean.Core.Data.toLinear_ofLinear
  AprenderLean.Core.Data.ofLinear_toLinear
  AprenderLean.Core.Data.resume_equiv_continuous
  AprenderLean.Core.Config.bpsSum_append
  AprenderLean.Core.Config.validMixture_of_append
  AprenderLean.Core.Config.alignUp_ge
  AprenderLean.Core.Config.alignUp_dvd
  AprenderLean.Core.Config.alignUp_lt_add
  AprenderLean.Core.Config.wsdLrBps_le_max
  AprenderLean.Core.Config.withinDiet_mono
  AprenderLean.Core.State.writeTemp_preserves_gen
  AprenderLean.Core.State.fsync_preserves_gen
  AprenderLean.Core.State.verify_preserves_gen
  AprenderLean.Core.State.rename_requires_verified
  AprenderLean.Core.State.rename_advances_gen
  AprenderLean.Core.State.crashRecover_preserves_gen
  AprenderLean.Core.Mask.canAttend_iff
  AprenderLean.Core.Mask.canAttend_no_future_leak
  AprenderLean.Core.Mask.canAttend_no_cross_doc
  AprenderLean.Core.Mask.canAttend_refl
  AprenderLean.Core.Mask.canAttend_trans
  AprenderLean.Core.Mask.canAttend_antisymm_idx
  AprenderLean.Core.Kernel.flatThreadIndex_in_bounds
  AprenderLean.Core.Kernel.flatThreadIndex_injective
  AprenderLean.Core.Kernel.chunkEnd_le_total
  AprenderLean.Core.Kernel.chunkLen_le_max
  AprenderLean.Core.Kernel.advanceChunk_strict_progress
  AprenderLean.Core.Kernel.advanceChunk_no_overshoot
  AprenderLean.Core.Optim.mup_width_invariant
  AprenderLean.Core.Optim.nsCubicNum_fixed_point
  AprenderLean.Core.Optim.nsCubicNum_residual_factor
  AprenderLean.Core.Optim.nsCubicNum_le_two_cube
  AprenderLean.Core.Optim.nsCubicNum_ge_linear
  AprenderLean.Core.Optim.nsCubicStep_le_scale
  AprenderLean.Core.RLVR.gateReward_le_1000
  AprenderLean.Core.RLVR.gateReward_fail_zero
  AprenderLean.Core.RLVR.left_gate_fail_zeroes
  AprenderLean.Core.RLVR.right_gate_fail_zeroes
  AprenderLean.Core.RLVR.combineGates_comm
  AprenderLean.Core.RLVR.allGatesPass_false_zeroes
  AprenderLean.Core.Security.approved_implies_full_integrity
  AprenderLean.Core.Security.telemetry_rejects_receipt
  AprenderLean.Core.Security.skipped_test_rejects_receipt
  AprenderLean.Core.Security.byte_drop_rejects_receipt
  AprenderLean.Core.Security.hash_mismatch_rejects_receipt
  AprenderLean.Core.Security.failed_pv_rejects_receipt
  AprenderLean.Core.Discrete.modCongr_refl
  AprenderLean.Core.Discrete.modCongr_add
  AprenderLean.Core.Discrete.modCongr_mul
  AprenderLean.Core.Discrete.modCongr_pow
  AprenderLean.Core.Discrete.dvd_add_iff_right_of_dvd
  AprenderLean.Core.Discrete.gcd_dvd_add
  AprenderLean.Core.Discrete.two_mul_triSum
  AprenderLean.Core.Discrete.triSum_succ
  AprenderLean.Core.KV.physSlot_lt_totalSlots
  AprenderLean.Core.KV.physSlot_div
  AprenderLean.Core.KV.physSlot_mod
  AprenderLean.Core.KV.physSlot_injective
  AprenderLean.Core.KV.canEvict_iff
  AprenderLean.Core.KV.acquireRef_blocks_evict
  AprenderLean.Core.KV.releaseRef_acquireRef
  AprenderLean.Core.KV.releaseRef_le_self
  AprenderLean.Core.KV.releaseRef_blocks_evict_of_gt_one
  AprenderLean.Core.KV.kvCacheBytes_mono_blocks
  AprenderLean.Core.KV.kvCacheBytes_mono_blockSize
  AprenderLean.Core.KV.kvCacheBytes_pos
  AprenderLean.Core.Format.ggufPadOffset_ge
  AprenderLean.Core.Format.ggufPadOffset_dvd
  AprenderLean.Core.Format.ggufPadOffset_lt_add
  AprenderLean.Core.Format.ggufPadOffset_eq_self_of_dvd
  AprenderLean.Core.Format.ggufPadOffset_idempotent
  AprenderLean.Core.Format.ggufPadOffset_mono
  AprenderLean.Core.Format.nextTensorOffset_disjoint
  AprenderLean.Core.Format.nextTensorOffset_strict_mono
  AprenderLean.Core.Format.nextTensorOffset_dvd
  AprenderLean.Core.Format.tensorSlice_byteAddr_lt
  AprenderLean.Core.Format.tensorSlice_subSlice_inBounds
  AprenderLean.Core.Format.tensorSlice_consecutive_disjoint
  AprenderLean.Core.Batch.canAdmit_iff
  AprenderLean.Core.Batch.canAdmit_seqs_le_maxBatch
  AprenderLean.Core.Batch.canAdmit_tokens_le_maxTokens
  AprenderLean.Core.Batch.token_budget_conservation
  AprenderLean.Core.Batch.canAdmit_mono_budget
  AprenderLean.Core.Batch.canAdmit_of_admitRequest
  AprenderLean.Core.Batch.canAdmit_single_decode_liveness
  AprenderLean.Core.Batch.advanceDecodeLen_le_maxSeqLen
  AprenderLean.Core.Batch.advanceDecodeLen_strict_progress
  AprenderLean.Core.Batch.isFinished_iff
  AprenderLean.Core.Batch.evictFinished_lt_of_pos
  AprenderLean.Core.Batch.evictFinished_preserves_le_maxBatch
  AprenderLean.Core.Token.vocabSize_ge_baseBytes
  AprenderLean.Core.Token.byte_merge_disjoint
  AprenderLean.Core.Token.byte_special_disjoint
  AprenderLean.Core.Token.merge_special_disjoint
  AprenderLean.Core.Token.validToken_iff_partition
  AprenderLean.Core.Token.applyMerge_length_le
  AprenderLean.Core.Token.applyMerge_length_lt_of_hasAdjacentPair
  AprenderLean.Core.Token.applyMerge_eq_self_of_not_hasAdjacentPair
  AprenderLean.Core.Token.applyMerge_length_lt_iff
  AprenderLean.Core.Token.applyMerge_mem_or_eq
  AprenderLean.Core.Token.applyMerge_preserves_valid
  AprenderLean.Core.Token.applyMerge_nonempty_of_nonempty
  AprenderLean.Core.Decode.acceptedPrefixLen_le_draft
  AprenderLean.Core.Decode.acceptedPrefixLen_le_target
  AprenderLean.Core.Decode.acceptedPrefixLen_eq_of_eq
  AprenderLean.Core.Decode.acceptedPrefixLen_symm
  AprenderLean.Core.Decode.one_le_emittedTokens
  AprenderLean.Core.Decode.emittedTokens_le_draft_succ
  AprenderLean.Core.Decode.kvLenAfter_gt_base
  AprenderLean.Core.Decode.kvLenAfter_le_max
  AprenderLean.Core.Decode.kvLenAfter_eq_base_add_emitted
  AprenderLean.Core.Decode.accepted_add_rollback_eq_draft
  AprenderLean.Core.Decode.emittedPrefix_eq_target_take
  AprenderLean.Core.Decode.le_acceptedPrefixLen_of_take_eq
  AprenderLean.Core.Parallel.tpSize_mul_shardWidth
  AprenderLean.Core.Parallel.shardStart_lt_shardEnd
  AprenderLean.Core.Parallel.shardEnd_le_totalDim
  AprenderLean.Core.Parallel.globalIdx_lt_totalDim
  AprenderLean.Core.Parallel.ownerRank_lt_tpSize
  AprenderLean.Core.Parallel.localOffset_lt_shardWidth
  AprenderLean.Core.Parallel.ownerRank_globalIdx
  AprenderLean.Core.Parallel.localOffset_globalIdx
  AprenderLean.Core.Parallel.globalIdx_owner_local
  AprenderLean.Core.Parallel.shards_disjoint
  AprenderLean.Core.Parallel.ringAllReduceBytes_add_two_chunks
  AprenderLean.Core.Parallel.ringAllReduceBytes_mono
  AprenderLean.Core.MoE.validRoute_expert_lt
  AprenderLean.Core.MoE.validRoute_nonempty
  AprenderLean.Core.MoE.validRoute_length_le_numExperts
  AprenderLean.Core.MoE.admittedCount_le_cap
  AprenderLean.Core.MoE.admittedCount_le_load
  AprenderLean.Core.MoE.admitted_add_dropped_eq_load
  AprenderLean.Core.MoE.droppedCount_eq_zero_iff
  AprenderLean.Core.MoE.sumList_append
  AprenderLean.Core.MoE.totalAdmitted_le_capacity_ceiling
  AprenderLean.Core.MoE.totalAdmitted_add_totalDropped_eq_sumList
  AprenderLean.Core.MoE.totalDropped_eq_zero_iff
  AprenderLean.Core.MoE.totalRoutedAssignments_mono
  AprenderLean.Core.Quant.superBlock_geometry_pos
  AprenderLean.Core.Quant.alignToSuperBlock_ge
  AprenderLean.Core.Quant.alignToSuperBlock_dvd
  AprenderLean.Core.Quant.clipQuant_in_range
  AprenderLean.Core.Quant.clipQuant_mono
  AprenderLean.Core.Quant.backoffLossScale_ge_min
  AprenderLean.Core.Quant.backoffLossScale_le_self
  AprenderLean.Core.Quant.growLossScale_le_max
  AprenderLean.Core.Quant.growLossScale_ge_self
  AprenderLean.Core.Quant.stepLossScale_in_bounds
  AprenderLean.Core.Quant.dequantize_quantize_error_bound
  AprenderLean.Core.Quant.packedBlockBytes_conservation
  AprenderLean.Core.Grad.globalBatchSize_eq_localAccum_mul_dp
  AprenderLean.Core.Grad.globalBatchSize_pos
  AprenderLean.Core.Grad.isOptimizerStep_iff
  AprenderLean.Core.Grad.isOptimizerStep_mul
  AprenderLean.Core.Grad.optimizerSteps_conservation
  AprenderLean.Core.Grad.clipGradInt_bounds
  AprenderLean.Core.Grad.clipGradInt_idempotent
  AprenderLean.Core.Grad.clipGradInt_mono
  AprenderLean.Core.Grad.gradL1Norm_clipGradVec_le
  AprenderLean.Core.Grad.shardSize_covers_total
  AprenderLean.Core.Grad.zeroPerRankBytes_stage_hierarchy
  AprenderLean.Core.Grad.zeroPerRankBytes_cluster_covers
  AprenderLean.Core.Attn.qTileCount_covers_seqLen
  AprenderLean.Core.Attn.kvTileCount_covers_seqLen
  AprenderLean.Core.Attn.tileCount_mono_seqLen
  AprenderLean.Core.Attn.tile_index_bounds
  AprenderLean.Core.Attn.causalSkip_iff
  AprenderLean.Core.Attn.causalSkip_strictly_upper
  AprenderLean.Core.Attn.causalSkip_keeps_diagonal
  AprenderLean.Core.Attn.mergeRunningMax_ge_old
  AprenderLean.Core.Attn.mergeRunningMax_ge_tile
  AprenderLean.Core.Attn.mergeRunningMax_assoc
  AprenderLean.Core.Attn.sramBytes_mono
  AprenderLean.Core.Attn.sramFits_of_le_cap
  AprenderLean.Core.Lora.adapterParams_eq_sum_factors
  AprenderLean.Core.Lora.strictCompression_of_two_rank_lt
  AprenderLean.Core.Lora.strictCompression_implies_rank_lt_dims
  AprenderLean.Core.Lora.adapterParams_mono_rank
  AprenderLean.Core.Lora.adapterParams_rank_zero
  AprenderLean.Core.Lora.adapterFactor_inner_dim_match
  AprenderLean.Core.Lora.mergedShape_preserves_base_dims
  AprenderLean.Core.Lora.updateAdapter_preserves_baseParams
  AprenderLean.Core.Lora.updateAdapter_preserves_totalLayerParams
  AprenderLean.Core.Lora.setSlot_isolates_other_slots
  AprenderLean.Core.Lora.registerAdapterCount_le_maxSlots
  AprenderLean.Core.Lora.lookupSlot_after_setSlot
  AprenderLean.Core.Kernel.AccessSpan.endAddr_ge_base
  AprenderLean.Core.Kernel.AccessSpan.within_mono
  AprenderLean.Core.Kernel.AccessSpan.within_of_subspan
  AprenderLean.Core.Kernel.AccessSpan.disjoint_symm
  AprenderLean.Core.Kernel.evalReqExpr_const
  AprenderLean.Core.Kernel.evalReqCmp_le_refl
  AprenderLean.Core.Kernel.evalReqCmp_eq_refl
  AprenderLean.Core.Kernel.evalReqCmp_lt_implies_le
  AprenderLean.Core.Kernel.evalReqPred_const_le
  AprenderLean.Core.Kernel.Reachable.trans
  AprenderLean.Core.Kernel.Reachable.pc_mono
  AprenderLean.Core.Kernel.tmemStep_alloc_live
  AprenderLean.Core.Kernel.tmemStep_dealloc_done
  AprenderLean.Core.Kernel.tmemStep_use_live
  AprenderLean.Core.Kernel.tmemTrace_append
  AprenderLean.Core.Kernel.tmemValidTrace_alloc_use_dealloc
  AprenderLean.Core.Kernel.tmem_no_use_after_free
  AprenderLean.Core.Kernel.uniformBarrier_stmt
  AprenderLean.Core.Kernel.uniformBarrier_barrier
  AprenderLean.Core.Kernel.KernelNoOobGlobal_mono
  AprenderLean.Core.Kernel.KernelNoOobShared_mono
  AprenderLean.Core.Kernel.KernelNoOobTmem_mono
  AprenderLean.Core.Kernel.KernelDisjointWrites_symm
  AprenderLean.Core.Kernel.KernelNoSharedRace_of_disjoint
  AprenderLean.Core.Kernel.KernelWritesAllElems_of_cover
  AprenderLean.Core.Kernel.UniformBarriers_nil
  AprenderLean.Core.Kernel.UniformBarriers_cons
  AprenderLean.Core.Kernel.TmemLifecycle_alloc_dealloc
  AprenderLean.Core.Kernel.KernelNoOobClusterRank_mono
  AprenderLean.Core.Kernel.KernelAssertRedundant_of_valid
  AprenderLean.Core.Kernel.SimdTailCoverage_exact
  AprenderLean.Core.Kernel.SimdAligned_mul
  AprenderLean.Core.Kernel.QuantBlockBounds_of_padded
  AprenderLean.Core.Kernel.KernelFunc.mem_spansIn_of_load
  AprenderLean.Core.Kernel.KernelFunc.mem_spansIn_of_store
  AprenderLean.Core.Kernel.noBarriers_imp_uniformBarrier
  AprenderLean.Core.Kernel.uniformBarrier_nonuniform_rejects_barrier
  AprenderLean.Core.Kernel.uniformBarrier_nonuniform_rejects_nested_barrier
  AprenderLean.Core.Kernel.uniformBarrier_nonuniform_rejects_else_nested_barrier
  AprenderLean.Core.Kernel.tmem_validTrace_rejects_trailing_op
  AprenderLean.Core.Kernel.tmemValidTrace_nonempty
  AprenderLean.Core.Kernel.KernelNoOobGlobal_load_within
  AprenderLean.Core.Kernel.KernelNoOobShared_store_within
  AprenderLean.Core.Kernel.KernelNoOobTmem_load_within
  AprenderLean.Core.Kernel.KernelWritesAllElems_of_tiled
  AprenderLean.Core.Kernel.UniformBarriers_rejects_nested_divergent
  AprenderLean.Core.Kernel.TmemLifecycle_no_uaf
  AprenderLean.Core.Kernel.KernelAssertRedundant_of_var_le
  AprenderLean.Core.Kernel.evalSymInt_ofReqExpr
  AprenderLean.Core.Kernel.evalSymBool_ofReqPred
  AprenderLean.Core.Kernel.SymRange.contains_const
  AprenderLean.Core.Kernel.SymRange.contains_add
  AprenderLean.Core.Kernel.SymRange.contains_sub
  AprenderLean.Core.Kernel.SymRange.contains_mul
  AprenderLean.Core.Kernel.SymRange.contains_mono
  AprenderLean.Core.Kernel.SymTable.holds_empty
  AprenderLean.Core.Kernel.SymTable.lookup_holds
  AprenderLean.Core.Kernel.inferSymExpr_sound
  AprenderLean.Core.Kernel.inferSymTable_preserves_entries
  AprenderLean.Core.Kernel.inferSymTable_assert_mem
  AprenderLean.Core.Kernel.inferSymTable_sound
  AprenderLean.Core.Kernel.SymTable.fact_holds
  AprenderLean.Core.Kernel.AffineLoop.iterVal_zero
  AprenderLean.Core.Kernel.AffineLoop.iterVal_succ
  AprenderLean.Core.Kernel.AffineLoop.inductive_invariant
  AprenderLean.Core.Kernel.AffineLoop.iterVal_lt_endBound
  AprenderLean.Core.Kernel.AffineLoop.iterVal_le_endBound
  AprenderLean.Core.Kernel.AffineLoop.spanAt_within
  AprenderLean.Core.Kernel.AffineLoop.spanAt_disjoint
  AprenderLean.Core.Kernel.AffineLoop.disjointWrites
  AprenderLean.Core.Kernel.AffineLoop.writesAllElems_of_zero_init
  AprenderLean.Core.Kernel.AffineLoop.simdAligned_all
  AprenderLean.Core.Kernel.SyncState.init_clean
  AprenderLean.Core.Kernel.SyncState.le_refl
  AprenderLean.Core.Kernel.SyncState.le_trans
  AprenderLean.Core.Kernel.SyncState.le_antisymm
  AprenderLean.Core.Kernel.SyncState.join_self
  AprenderLean.Core.Kernel.SyncState.join_comm
  AprenderLean.Core.Kernel.SyncState.join_le_left
  AprenderLean.Core.Kernel.SyncState.join_le_right
  AprenderLean.Core.Kernel.SyncState.join_lub
  AprenderLean.Core.Kernel.stepBarrier_divergent_none
  AprenderLean.Core.Kernel.stepCfgOp_preserves_divergent
  AprenderLean.Core.Kernel.stepCfgOps_preserves_divergent
  AprenderLean.Core.Kernel.stepCfgOp_divergent_implies_noBarriers
  AprenderLean.Core.Kernel.stepCfgOp_sound_uniformBarrier
  AprenderLean.Core.Kernel.stepCfgOps_sound_UniformBarriers
  AprenderLean.Core.Kernel.stepCfgOps_tmem_sound
  AprenderLean.Core.Kernel.spanWithinCheck_sound
  AprenderLean.Core.Kernel.spansWithinCheck_sound
  AprenderLean.Core.Kernel.vc_global_no_oob
  AprenderLean.Core.Kernel.vc_shared_no_oob
  AprenderLean.Core.Kernel.vc_tmem_no_oob
  AprenderLean.Core.Kernel.vc_cluster_rank_no_oob
  AprenderLean.Core.Kernel.vc_assert_redundant_of_symRange
  AprenderLean.Core.Kernel.vc_assert_lt_redundant_of_symRange
  AprenderLean.Core.Kernel.vc_quant_block_bounds_of_sym
  AprenderLean.Core.Kernel.verifyKernelVC_sound
  AprenderLean.Core.Kernel.gpu_bug_01_divergent_bar_sync
  AprenderLean.Core.Kernel.gpu_bug_02_divergent_workgroup_barrier
  AprenderLean.Core.Kernel.gpu_bug_03_divergent_threadgroup_barrier
  AprenderLean.Core.Kernel.gpu_bug_04_divergent_mbarrier_arrive
  AprenderLean.Core.Kernel.gpu_bug_05_divergent_mbarrier_wait
  AprenderLean.Core.Kernel.gpu_bug_06_divergent_cp_async_commit
  AprenderLean.Core.Kernel.gpu_bug_07_divergent_cp_async_wait
  AprenderLean.Core.Kernel.gpu_bug_08_divergent_tma_wait
  AprenderLean.Core.Kernel.gpu_bug_09_divergent_proxy_fence
  AprenderLean.Core.Kernel.gpu_bug_10_divergent_dsmem_fence
  AprenderLean.Core.Kernel.gpu_bug_11_divergent_cluster_rendezvous
  AprenderLean.Core.Kernel.gpu_bug_12_shared_store_missing_bar_sync
  AprenderLean.Core.Kernel.gpu_bug_13_shared_store_only_mbarrier_arrive
  AprenderLean.Core.Kernel.gpu_bug_14_cp_async_commit_missing_wait
  AprenderLean.Core.Kernel.gpu_bug_15_double_cp_async_commit_unwaited
  AprenderLean.Core.Kernel.gpu_bug_16_shared_store_in_then_branch_unjoined
  AprenderLean.Core.Kernel.gpu_bug_17_shared_store_in_else_branch_unjoined
  AprenderLean.Core.Kernel.gpu_bug_18_cp_async_in_branch_max_pending
  AprenderLean.Core.Kernel.gpu_bug_19_post_barrier_shared_store_dirty
  AprenderLean.Core.Kernel.gpu_bug_20_cp_async_after_wait_dirty
  AprenderLean.Core.Kernel.gpu_bug_21_tmem_use_before_alloc_load
  AprenderLean.Core.Kernel.gpu_bug_22_tmem_use_before_alloc_store
  AprenderLean.Core.Kernel.gpu_bug_23_tmem_dealloc_without_alloc
  AprenderLean.Core.Kernel.gpu_bug_24_tmem_double_alloc
  AprenderLean.Core.Kernel.gpu_bug_25_tmem_double_dealloc
  AprenderLean.Core.Kernel.gpu_bug_26_tmem_use_after_free_load
  AprenderLean.Core.Kernel.gpu_bug_27_tmem_use_after_free_store
  AprenderLean.Core.Kernel.gpu_bug_28_tmem_realloc_after_dealloc
  AprenderLean.Core.Kernel.gpu_bug_29_tmem_leak_missing_dealloc
  AprenderLean.Core.Kernel.gpu_bug_30_tmem_branch_lifecycle_mismatch
  AprenderLean.Core.Kernel.gpu_bug_31_global_load_oob
  AprenderLean.Core.Kernel.gpu_bug_32_global_store_oob
  AprenderLean.Core.Kernel.gpu_bug_33_shared_load_oob
  AprenderLean.Core.Kernel.gpu_bug_34_shared_store_oob
  AprenderLean.Core.Kernel.gpu_bug_35_tmem_load_oob
  AprenderLean.Core.Kernel.gpu_bug_36_tmem_store_oob
  AprenderLean.Core.Kernel.gpu_bug_37_cluster_rank_eq_size
  AprenderLean.Core.Kernel.gpu_bug_38_cluster_rank_gt_size
  AprenderLean.Core.Kernel.gpu_bug_39_cluster_empty_zero_size
  AprenderLean.Core.Kernel.gpu_bug_40_overlapping_cta_writes
  AprenderLean.Core.Kernel.gpu_bug_41_constant_addr_write_collision
  AprenderLean.Core.Kernel.gpu_bug_42_shared_write_read_race
  AprenderLean.Core.Kernel.gpu_bug_43_shared_partial_overlap_race
  AprenderLean.Core.Kernel.gpu_bug_44_missing_last_elem_coverage
  AprenderLean.Core.Kernel.gpu_bug_45_false_assert_not_redundant
  AprenderLean.Core.Kernel.cal_probe_01_global_cap_exact_vs_plus_one
  AprenderLean.Core.Kernel.cal_probe_02_shared_cap_exact_vs_plus_one
  AprenderLean.Core.Kernel.cal_probe_03_tmem_cap_exact_vs_plus_one
  AprenderLean.Core.Kernel.cal_probe_04_cluster_rank_max_valid_vs_eq
  AprenderLean.Core.Kernel.cal_probe_05_sym_range_hi_eq_vs_plus_one
  AprenderLean.Core.Kernel.cal_probe_06_sym_div_zero_lo_rejected_vs_pos_lo
  AprenderLean.Core.Kernel.cal_probe_07_sym_mod_zero_lo_rejected_vs_pos_lo
  AprenderLean.Core.Kernel.cal_probe_08_affine_loop_width_eq_stride_vs_plus_one
  AprenderLean.Core.Kernel.cal_probe_09_simd_tail_ceil_div_vs_minus_one
  AprenderLean.Core.Kernel.cal_probe_10_quant_buf_exact_vs_minus_one
  AprenderLean.Core.Kernel.cpu_bug_01_avx2_tail_floor_div_miss
  AprenderLean.Core.Kernel.cpu_bug_02_avx512_tail_floor_div_miss
  AprenderLean.Core.Kernel.cpu_bug_03_neon_tail_floor_div_miss
  AprenderLean.Core.Kernel.cpu_bug_04_simd_unaligned_16b_neon
  AprenderLean.Core.Kernel.cpu_bug_05_simd_unaligned_32b_avx2
  AprenderLean.Core.Kernel.cpu_bug_06_simd_unaligned_64b_avx512
  AprenderLean.Core.Kernel.cpu_bug_07_simd_zero_alignment_degenerate
  AprenderLean.Core.Kernel.cpu_bug_08_rayon_chunk_overlap
  AprenderLean.Core.Kernel.cpu_bug_09_rayon_chunk_oob_tail
  AprenderLean.Core.Kernel.cpu_bug_10_q4_0_undersized_buffer
  AprenderLean.Core.Kernel.cpu_bug_11_q4_k_undersized_buffer
  AprenderLean.Core.Kernel.cpu_bug_12_q6_k_undersized_buffer
  AprenderLean.Core.Kernel.cpu_bug_13_fp8_undersized_buffer
  AprenderLean.Core.Kernel.cpu_bug_14_wgsl_divergent_workgroup_barrier
  AprenderLean.Core.Kernel.cpu_bug_15_metal_divergent_threadgroup_barrier
