/-!
# AprenderLean.Core.Pretrain.PV007

PV-PRETRAIN-007: Atomic checkpoint integrity state machine. Proves that staging
a temporary checkpoint, fsyncing, crash recovery, and atomic rename all preserve
the invariant that any committed snapshot has a valid digest. Zero external
dependencies (pure Lean 4).
-/

namespace AprenderLean.Core.Pretrain.PV007

/-- Checkpoint snapshot metadata with its step index and digest validity bit. -/
structure Snapshot where
  step : Nat
  digestValid : Bool
  deriving DecidableEq, Repr

/-- Checkpoint store state tracking the committed snapshot and staged temporary file. -/
structure StoreState where
  committed : Option Snapshot
  tempFile : Option Snapshot
  tempSynced : Bool
  deriving DecidableEq, Repr

/-- Store safety invariant: any committed checkpoint has a valid digest. -/
def StoreInvariant (st : StoreState) : Prop :=
  match st.committed with
  | none => True
  | some snap => snap.digestValid = true

/-- Stage a snapshot into the temporary file (unsynced). -/
def writeTemp (st : StoreState) (snap : Snapshot) : StoreState :=
  { st with tempFile := some snap, tempSynced := false }

/-- Mark a staged temporary file as durably fsynced. -/
def fsyncTemp (st : StoreState) : StoreState :=
  match st.tempFile with
  | none => st
  | some _ => { st with tempSynced := true }

/-- Atomically promote a synced, digest-valid temporary snapshot to committed. -/
def atomicRename (st : StoreState) : StoreState :=
  match st.tempFile, st.tempSynced with
  | some snap, true =>
      if snap.digestValid then
        { committed := some snap, tempFile := none, tempSynced := false }
      else
        { st with tempFile := none, tempSynced := false }
  | _, _ => st

/-- Crash recovery discards any uncommitted temporary file while keeping the committed snapshot. -/
def crashRecover (st : StoreState) : StoreState :=
  { committed := st.committed, tempFile := none, tempSynced := false }

/-- Writing a temporary checkpoint preserves the committed-store invariant. -/
theorem writeTemp_preserves (st : StoreState) (snap : Snapshot) (h : StoreInvariant st) :
    StoreInvariant (writeTemp st snap) := h

/-- Fsyncing the temporary checkpoint preserves the committed-store invariant. -/
theorem fsyncTemp_preserves (st : StoreState) (h : StoreInvariant st) :
    StoreInvariant (fsyncTemp st) := by
  unfold fsyncTemp
  cases st.tempFile <;> exact h

/-- Crash recovery preserves the committed-store invariant. -/
theorem crashRecover_preserves (st : StoreState) (h : StoreInvariant st) :
    StoreInvariant (crashRecover st) := h

/-- Atomic rename preserves the committed-store invariant in all branches. -/
theorem atomicRename_preserves (st : StoreState) (h : StoreInvariant st) :
    StoreInvariant (atomicRename st) := by
  unfold atomicRename
  cases htmp : st.tempFile with
  | none => exact h
  | some snap =>
      cases hsync : st.tempSynced with
      | false => exact h
      | true =>
          cases hdig : snap.digestValid with
          | false =>
              simp [hdig]
              exact h
          | true =>
              simp [StoreInvariant, hdig]

end AprenderLean.Core.Pretrain.PV007
