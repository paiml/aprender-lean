import AprenderLeanCore.Kernel.Contracts

/-!
# AprenderLean.Core.Kernel.Proofs.SyncLattice

Zero-Mathlib `SyncState` abstract lattice and CFG transfer semantics with
soundness proofs bridging directly to `noBarriers`, `UniformBarriers`, and
`tmemTrace` / `TmemLifecycle`.
-/

namespace AprenderLean.Core.Kernel

/-- Abstract synchronization and memory-visibility state across GPU/CPU lanes. -/
structure SyncState where
  sharedClean : Bool
  asyncPending : Nat
  proxySynced : Bool
  dsmemSynced : Bool
  tmem : TmemState
  divergent : Bool
  deriving DecidableEq, Repr

/-- Clean initial synchronization state at kernel entry. -/
def SyncState.init : SyncState :=
  { sharedClean := true
    asyncPending := 0
    proxySynced := true
    dsmemSynced := true
    tmem := .unallocated
    divergent := false }

/-- Conservative lattice join across control-flow reconvergence; requires matching `tmem`. -/
def SyncState.join (a b : SyncState) : Option SyncState :=
  if a.tmem = b.tmem then
    some
      { sharedClean := a.sharedClean && b.sharedClean
        asyncPending := Nat.max a.asyncPending b.asyncPending
        proxySynced := a.proxySynced && b.proxySynced
        dsmemSynced := a.dsmemSynced && b.dsmemSynced
        tmem := a.tmem
        divergent := a.divergent || b.divergent }
  else
    none

/-- Information order `a ⊑ b` (`b` is at least as conservative as `a`, with identical `tmem`). -/
def SyncState.le (a b : SyncState) : Prop :=
  (b.sharedClean = true → a.sharedClean = true) ∧
  a.asyncPending ≤ b.asyncPending ∧
  (b.proxySynced = true → a.proxySynced = true) ∧
  (b.dsmemSynced = true → a.dsmemSynced = true) ∧
  a.tmem = b.tmem ∧
  (a.divergent = true → b.divergent = true)

/-- Abstract transfer for a barrier operation; rejects barriers under divergent control flow. -/
def stepBarrier (st : SyncState) (b : BarrierKind) : Option SyncState :=
  if st.divergent then
    none
  else
    match b with
    | .barSync | .workgroupBarrier | .threadgroupBarrier =>
      some { st with sharedClean := true }
    | .mbarrierArrive =>
      some st
    | .mbarrierWait =>
      some { st with sharedClean := true, asyncPending := 0 }
    | .cpAsyncCommit =>
      some { st with asyncPending := st.asyncPending + 1, sharedClean := false }
    | .cpAsyncWait | .tmaWait =>
      some { st with asyncPending := 0, sharedClean := true }
    | .proxyFence =>
      some { st with proxySynced := true }
    | .dsmemFence =>
      some { st with dsmemSynced := true }
    | .clusterRendezvous =>
      some { st with sharedClean := true, dsmemSynced := true }

mutual
/-- Abstract transfer for a single structured `CfgOp`. -/
def stepCfgOp (st : SyncState) : CfgOp → Option SyncState
  | .stmt (.store .shared _) => some { st with sharedClean := false }
  | .stmt _ => some st
  | .barrier b => stepBarrier st b
  | .tmem op =>
    match tmemStep st.tmem op with
    | some t' => some { st with tmem := t' }
    | none => none
  | .branch uniform tOps eOps =>
    let stIn := { st with divergent := st.divergent || !uniform }
    match stepCfgOps stIn tOps, stepCfgOps stIn eOps with
    | some stT, some stE =>
      match SyncState.join stT stE with
      | some stJ => some { stJ with divergent := st.divergent }
      | none => none
    | _, _ => none

/-- Abstract transfer folded across a sequence of structured `CfgOp`s. -/
def stepCfgOps (st : SyncState) : List CfgOp → Option SyncState
  | [] => some st
  | op :: rest =>
    match stepCfgOp st op with
    | some st' => stepCfgOps st' rest
    | none => none
end

theorem SyncState.init_clean :
    SyncState.init.sharedClean = true ∧
    SyncState.init.asyncPending = 0 ∧
    SyncState.init.divergent = false ∧
    SyncState.init.tmem = .unallocated :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem SyncState.le_refl (a : SyncState) :
    SyncState.le a a :=
  ⟨id, Nat.le_refl _, id, id, rfl, id⟩

theorem SyncState.le_trans {a b c : SyncState}
    (hab : SyncState.le a b) (hbc : SyncState.le b c) :
    SyncState.le a c :=
  ⟨fun h => hab.1 (hbc.1 h),
   Nat.le_trans hab.2.1 hbc.2.1,
   fun h => hab.2.2.1 (hbc.2.2.1 h),
   fun h => hab.2.2.2.1 (hbc.2.2.2.1 h),
   Eq.trans hab.2.2.2.2.1 hbc.2.2.2.2.1,
   fun h => hbc.2.2.2.2.2 (hab.2.2.2.2.2 h)⟩

theorem SyncState.le_antisymm {a b : SyncState}
    (hab : SyncState.le a b) (hba : SyncState.le b a) :
    a = b := by
  cases a with
  | mk sc1 ap1 ps1 ds1 tm1 dv1 =>
    cases b with
    | mk sc2 ap2 ps2 ds2 tm2 dv2 =>
      rcases hab with ⟨hsc1, hap1, hps1, hds1, htm1, hdv1⟩
      rcases hba with ⟨hsc2, hap2, hps2, hds2, _, hdv2⟩
      have hsc : sc1 = sc2 := by cases sc1 <;> cases sc2 <;> simp_all
      have hap : ap1 = ap2 := Nat.le_antisymm hap1 hap2
      have hps : ps1 = ps2 := by cases ps1 <;> cases ps2 <;> simp_all
      have hds : ds1 = ds2 := by cases ds1 <;> cases ds2 <;> simp_all
      have hdv : dv1 = dv2 := by cases dv1 <;> cases dv2 <;> simp_all
      subst hsc; subst hap; subst hps; subst hds; subst htm1; subst hdv
      rfl

theorem SyncState.join_self (a : SyncState) :
    SyncState.join a a = some a := by
  cases a with
  | mk sc ap ps ds tm dv =>
    simp [SyncState.join]

theorem SyncState.join_comm (a b : SyncState) :
    SyncState.join a b = SyncState.join b a := by
  cases a with
  | mk sc1 ap1 ps1 ds1 tm1 dv1 =>
    cases b with
    | mk sc2 ap2 ps2 ds2 tm2 dv2 =>
      unfold SyncState.join
      by_cases h : tm1 = tm2
      · subst h
        simp [Bool.and_comm, Bool.or_comm, Nat.max_comm]
      · have h' : tm2 ≠ tm1 := fun heq => h heq.symm
        simp [h, h']

theorem SyncState.join_le_left {a b j : SyncState}
    (h : SyncState.join a b = some j) :
    SyncState.le a j := by
  unfold SyncState.join at h
  split at h
  · next hTm =>
    cases h
    refine ⟨?_, Nat.le_max_left _ _, ?_, ?_, rfl, ?_⟩
    · intro hb; simp at hb; exact hb.1
    · intro hb; simp at hb; exact hb.1
    · intro hb; simp at hb; exact hb.1
    · intro ha; simp [ha]
  · cases h

theorem SyncState.join_le_right {a b j : SyncState}
    (h : SyncState.join a b = some j) :
    SyncState.le b j := by
  rw [SyncState.join_comm] at h
  exact SyncState.join_le_left h

theorem SyncState.join_lub {a b u : SyncState}
    (ha : SyncState.le a u) (hb : SyncState.le b u) :
    ∃ j, SyncState.join a b = some j ∧ SyncState.le j u := by
  have hTm : a.tmem = b.tmem := Eq.trans ha.2.2.2.2.1 hb.2.2.2.2.1.symm
  refine ⟨{ sharedClean := a.sharedClean && b.sharedClean
            asyncPending := Nat.max a.asyncPending b.asyncPending
            proxySynced := a.proxySynced && b.proxySynced
            dsmemSynced := a.dsmemSynced && b.dsmemSynced
            tmem := a.tmem
            divergent := a.divergent || b.divergent }, ?_, ?_⟩
  · simp [SyncState.join, hTm]
  · refine ⟨?_, Nat.max_le.mpr ⟨ha.2.1, hb.2.1⟩, ?_, ?_, ha.2.2.2.2.1, ?_⟩
    · intro hu; simp [ha.1 hu, hb.1 hu]
    · intro hu; simp [ha.2.2.1 hu, hb.2.2.1 hu]
    · intro hu; simp [ha.2.2.2.1 hu, hb.2.2.2.1 hu]
    · intro hd
      simp at hd
      rcases hd with hda | hdb
      · exact ha.2.2.2.2.2 hda
      · exact hb.2.2.2.2.2 hdb

theorem stepBarrier_divergent_none {st : SyncState} (hDiv : st.divergent = true) (b : BarrierKind) :
    stepBarrier st b = none := by
  simp [stepBarrier, hDiv]

theorem stepCfgOp_preserves_divergent {st st' : SyncState} {op : CfgOp}
    (h : stepCfgOp st op = some st') :
    st'.divergent = st.divergent := by
  cases op with
  | stmt s =>
    cases s with
    | store sp _ =>
      cases sp <;> (simp only [stepCfgOp, Option.some.injEq] at h; subst h; rfl)
    | load _ _ => simp only [stepCfgOp, Option.some.injEq] at h; subst h; rfl
    | assertPred _ => simp only [stepCfgOp, Option.some.injEq] at h; subst h; rfl
    | nop => simp only [stepCfgOp, Option.some.injEq] at h; subst h; rfl
  | barrier b =>
    simp only [stepCfgOp, stepBarrier] at h
    split at h
    · cases h
    · cases b <;> (simp only [Option.some.injEq] at h; subst h; rfl)
  | tmem t =>
    simp only [stepCfgOp] at h
    cases ht : tmemStep st.tmem t with
    | none => rw [ht] at h; cases h
    | some t' => rw [ht] at h; cases h; rfl
  | branch u tOps eOps =>
    simp only [stepCfgOp] at h
    cases ht : stepCfgOps { st with divergent := st.divergent || !u } tOps with
    | none => rw [ht] at h; cases h
    | some stT =>
      cases he : stepCfgOps { st with divergent := st.divergent || !u } eOps with
      | none => rw [ht, he] at h; cases h
      | some stE =>
        rw [ht, he] at h
        dsimp only at h
        cases hj : SyncState.join stT stE with
        | none => rw [hj] at h; cases h
        | some stJ => rw [hj] at h; cases h; rfl

theorem stepCfgOps_preserves_divergent {st st' : SyncState} {ops : List CfgOp}
    (h : stepCfgOps st ops = some st') :
    st'.divergent = st.divergent := by
  induction ops generalizing st with
  | nil =>
    simp only [stepCfgOps, Option.some.injEq] at h
    subst h
    rfl
  | cons op rest ih =>
    simp only [stepCfgOps] at h
    cases h1 : stepCfgOp st op with
    | none => rw [h1] at h; cases h
    | some st1 =>
      rw [h1] at h
      exact Eq.trans (ih h) (stepCfgOp_preserves_divergent h1)

mutual
private theorem stepCfgOp_divergent_noBarriers_aux (op : CfgOp) (st st' : SyncState)
    (hDiv : st.divergent = true) (hStep : stepCfgOp st op = some st') :
    noBarriers op := by
  match op with
  | .stmt _ => simp [noBarriers]
  | .barrier b =>
    simp [stepCfgOp, stepBarrier, hDiv] at hStep
  | .tmem _ => simp [noBarriers]
  | .branch u tOps eOps =>
    simp only [stepCfgOp] at hStep
    cases ht : stepCfgOps { st with divergent := st.divergent || !u } tOps with
    | none => rw [ht] at hStep; cases hStep
    | some stT =>
      cases he : stepCfgOps { st with divergent := st.divergent || !u } eOps with
      | none => rw [ht, he] at hStep; cases hStep
      | some stE =>
        have hDivIn : ({ st with divergent := st.divergent || !u } : SyncState).divergent = true := by
          simp [hDiv]
        simp only [noBarriers]
        exact ⟨stepCfgOps_divergent_noBarriers_aux tOps _ stT hDivIn ht,
               stepCfgOps_divergent_noBarriers_aux eOps _ stE hDivIn he⟩
termination_by sizeOf op

private theorem stepCfgOps_divergent_noBarriers_aux (ops : List CfgOp) (st st' : SyncState)
    (hDiv : st.divergent = true) (hStep : stepCfgOps st ops = some st') :
    ∀ o ∈ ops, noBarriers o := by
  match ops with
  | [] => intro _ hMem; cases hMem
  | op :: rest =>
    intro o ho
    simp only [stepCfgOps] at hStep
    cases h1 : stepCfgOp st op with
    | none => rw [h1] at hStep; cases hStep
    | some st1 =>
      rw [h1] at hStep
      cases ho with
      | head => exact stepCfgOp_divergent_noBarriers_aux op st st1 hDiv h1
      | tail _ hMem =>
        have hDiv1 : st1.divergent = true := Eq.trans (stepCfgOp_preserves_divergent h1) hDiv
        exact stepCfgOps_divergent_noBarriers_aux rest st1 st' hDiv1 hStep o hMem
termination_by sizeOf ops
end

theorem stepCfgOp_divergent_implies_noBarriers {st st' : SyncState} {op : CfgOp}
    (hDiv : st.divergent = true) (hStep : stepCfgOp st op = some st') :
    noBarriers op :=
  stepCfgOp_divergent_noBarriers_aux op st st' hDiv hStep

mutual
private theorem stepCfgOp_sound_uniform_aux (op : CfgOp) (st st' : SyncState)
    (hStep : stepCfgOp st op = some st') :
    uniformBarrier op := by
  match op with
  | .stmt _ => simp [uniformBarrier]
  | .barrier _ => simp [uniformBarrier]
  | .tmem _ => simp [uniformBarrier]
  | .branch true tOps eOps =>
    simp only [stepCfgOp] at hStep
    cases ht : stepCfgOps { st with divergent := st.divergent || !true } tOps with
    | none => rw [ht] at hStep; cases hStep
    | some stT =>
      cases he : stepCfgOps { st with divergent := st.divergent || !true } eOps with
      | none => rw [ht, he] at hStep; cases hStep
      | some stE =>
        simp only [uniformBarrier]
        exact ⟨stepCfgOps_sound_uniform_aux tOps _ stT ht,
               stepCfgOps_sound_uniform_aux eOps _ stE he⟩
  | .branch false tOps eOps =>
    simp only [stepCfgOp] at hStep
    cases ht : stepCfgOps { st with divergent := st.divergent || !false } tOps with
    | none => rw [ht] at hStep; cases hStep
    | some stT =>
      cases he : stepCfgOps { st with divergent := st.divergent || !false } eOps with
      | none => rw [ht, he] at hStep; cases hStep
      | some stE =>
        have hDivIn : ({ st with divergent := st.divergent || !false } : SyncState).divergent = true := by
          simp
        simp only [uniformBarrier]
        exact ⟨stepCfgOps_divergent_noBarriers_aux tOps _ stT hDivIn ht,
               stepCfgOps_divergent_noBarriers_aux eOps _ stE hDivIn he⟩
termination_by sizeOf op

private theorem stepCfgOps_sound_uniform_aux (ops : List CfgOp) (st st' : SyncState)
    (hStep : stepCfgOps st ops = some st') :
    ∀ o ∈ ops, uniformBarrier o := by
  match ops with
  | [] => intro _ hMem; cases hMem
  | op :: rest =>
    intro o ho
    simp only [stepCfgOps] at hStep
    cases h1 : stepCfgOp st op with
    | none => rw [h1] at hStep; cases hStep
    | some st1 =>
      rw [h1] at hStep
      cases ho with
      | head => exact stepCfgOp_sound_uniform_aux op st st1 h1
      | tail _ hMem => exact stepCfgOps_sound_uniform_aux rest st1 st' hStep o hMem
termination_by sizeOf ops
end

theorem stepCfgOp_sound_uniformBarrier {st st' : SyncState} {op : CfgOp}
    (hStep : stepCfgOp st op = some st') :
    uniformBarrier op :=
  stepCfgOp_sound_uniform_aux op st st' hStep

theorem stepCfgOps_sound_UniformBarriers {st st' : SyncState} {ops : List CfgOp}
    (hStep : stepCfgOps st ops = some st') :
    UniformBarriers ops :=
  stepCfgOps_sound_uniform_aux ops st st' hStep

theorem stepCfgOps_tmem_sound {st st' : SyncState} {ops : List TmemOp}
    (hStep : stepCfgOps st (ops.map CfgOp.tmem) = some st') :
    tmemTrace st.tmem ops = some st'.tmem := by
  induction ops generalizing st with
  | nil =>
    simp only [List.map_nil, stepCfgOps, Option.some.injEq] at hStep
    subst hStep
    rfl
  | cons op rest ih =>
    simp only [List.map_cons, stepCfgOps, stepCfgOp, tmemTrace] at hStep ⊢
    cases hTm : tmemStep st.tmem op with
    | none => rw [hTm] at hStep; cases hStep
    | some t1 =>
      rw [hTm] at hStep
      exact ih hStep

end AprenderLean.Core.Kernel
