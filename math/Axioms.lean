import Lean
import AprenderLeanMath

open Lean in
def aplPinned : List Name := [``propext, ``Classical.choice, ``Quot.sound]

open Lean in
private partial def aplWalkAxioms (env : Environment) (c : Name) :
    StateM (NameSet × Array Name) Unit := do
  let (vis, _) ← get
  if vis.contains c then return
  modify fun (v, a) => (v.insert c, a)
  match env.find? c with
  | some (.axiomInfo _) => modify fun (v, a) => (v, a.push c)
  | some (.defnInfo v) =>
    for d in v.type.getUsedConstants do aplWalkAxioms env d
    for d in v.value.getUsedConstants do aplWalkAxioms env d
  | some (.thmInfo v) =>
    for d in v.type.getUsedConstants do aplWalkAxioms env d
    for d in v.value.getUsedConstants do aplWalkAxioms env d
  | some (.opaqueInfo v) =>
    for d in v.type.getUsedConstants do aplWalkAxioms env d
    for d in v.value.getUsedConstants do aplWalkAxioms env d
  | some (.inductInfo v) =>
    for d in v.type.getUsedConstants do aplWalkAxioms env d
  | some (.ctorInfo v) =>
    for d in v.type.getUsedConstants do aplWalkAxioms env d
  | some (.recInfo v) =>
    for d in v.type.getUsedConstants do aplWalkAxioms env d
  | some (.quotInfo v) =>
    for d in v.type.getUsedConstants do aplWalkAxioms env d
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
  AprenderLean.Math.CslibBridge.run_zero
