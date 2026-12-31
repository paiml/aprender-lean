import Lean
import AprenderLeanMath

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

apl_no_custom_axioms AprenderLeanMath

apl_axioms_subset
  AprenderLean.Math.RVec.sum_nonneg
  AprenderLean.Math.RVec.sum_pos
  AprenderLean.Math.RVec.sum_le_sum
  AprenderLean.Math.RVec.sum_const
  AprenderLean.Math.RVec.dot_comm
  AprenderLean.Math.RVec.normSq_nonneg
  AprenderLean.Math.RVec.normSq_eq_dot
  AprenderLean.Math.softmax_partition_pos
  AprenderLean.Math.softmax_pos
  AprenderLean.Math.softmax_le_one
  AprenderLean.Math.softmax_sum_eq_one
  AprenderLean.Math.softmax_shift_invariant
  AprenderLean.Math.softmax_max_sub_invariant
  AprenderLean.Math.softmax_mono
  AprenderLean.Math.logSoftmax_le_zero
  AprenderLean.Math.sqrt_headDim_pos
  AprenderLean.Math.scaledScore_comm
  AprenderLean.Math.attentionWeights_pos
  AprenderLean.Math.attentionWeights_sum_eq_one
  AprenderLean.Math.alibiBias_nonpos
  AprenderLean.Math.alibiBias_diag
  AprenderLean.Math.alibiBias_symm
  AprenderLean.Math.alibiBias_anti_dist
  AprenderLean.Math.rvecMeanSq_nonneg
  AprenderLean.Math.rmsDenom_pos
  AprenderLean.Math.layerNormDenom_pos
  AprenderLean.Math.centered_sum_zero
  AprenderLean.Math.centered_mean_zero
  AprenderLean.Math.rmsDenom_zero_scale
  AprenderLean.Math.clampReal_le_hi
  AprenderLean.Math.clampReal_ge_lo
  AprenderLean.Math.clampReal_mem
  AprenderLean.Math.clampReal_idempotent
  AprenderLean.Math.abs_sub_round_le_half
  AprenderLean.Math.affine_quant_error_le_half_scale
  AprenderLean.Math.ropeMat_add
  AprenderLean.Math.ropeMat_transpose_mul
  AprenderLean.Math.ropeMat_centralizer
  AprenderLean.Math.bilinear_gauge_invariant
  AprenderLean.Math.gaugeCost_ge_two_sqrt
  AprenderLean.Math.gaugeCost_opt
  AprenderLean.Math.gaugeCost_mono_right
  AprenderLean.Math.gaugeCost_anti_left
  AprenderLean.Math.gaugeCost_clippedOpt_le
  AprenderLean.Math.hadamardMat_entry_sq
  AprenderLean.Math.hadamardMat_entry_abs
  AprenderLean.Math.hadamardMat_symm
  AprenderLean.Math.hadamardMat_mul_self
  AprenderLean.Math.normHadamardMat_mul_transpose
  AprenderLean.Math.hadamardApply_normSq
  AprenderLean.Math.hadamardApply_incoherence
  AprenderLean.Math.quadObj_opt_step
  AprenderLean.Math.quadObj_ge_opt
  AprenderLean.Math.quadObj_step_le_zero
  AprenderLean.Math.altStep_le
  AprenderLean.Math.altIter_le
  AprenderLean.Math.rlvrVar_nonneg
  AprenderLean.Math.rlvrPolicy_sum_eq_one
  AprenderLean.Math.rlvrPolicy_expected_reward_gain
  AprenderLean.Math.rlvrPolicy_expected_reward_nonneg
  AprenderLean.Math.CslibBridge.run_zero
