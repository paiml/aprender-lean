import Lean
import AprenderLeanCore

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
