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
  AprenderLean.Core.Config.bpsSum_append
  AprenderLean.Core.Config.validMixture_of_append
  AprenderLean.Core.Config.alignUp_ge
  AprenderLean.Core.Config.alignUp_dvd
  AprenderLean.Core.Config.alignUp_lt_add
  AprenderLean.Core.Config.wsdLrBps_le_max
  AprenderLean.Core.Config.withinDiet_mono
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
  AprenderLean.Core.Discrete.modCongr_refl
  AprenderLean.Core.Discrete.modCongr_add
  AprenderLean.Core.Discrete.modCongr_mul
  AprenderLean.Core.Discrete.modCongr_pow
  AprenderLean.Core.Discrete.dvd_add_iff_right_of_dvd
  AprenderLean.Core.Discrete.gcd_dvd_add
  AprenderLean.Core.Discrete.two_mul_triSum
  AprenderLean.Core.Discrete.triSum_succ
