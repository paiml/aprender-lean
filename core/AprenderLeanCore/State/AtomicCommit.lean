/-!
# AprenderLean.Core.State.AtomicCommit
Zero-Mathlib crash-safe checkpoint commit state machine (`writeTemp -> fsync -> verify -> atomicRename`)
proving prior committed generation preservation under crash (`PV-PRETRAIN-007`).
-/

namespace AprenderLean.Core.State

/-- Lifecycle phases of an atomic checkpoint commit protocol. -/
inductive CommitPhase where
  | idle
  | tempWritten
  | fsynced
  | verified
  | committed
  deriving DecidableEq, Repr

/-- Checkpoint store tracking durable `committedGen`, staged `stagedGen`, and current `phase`. -/
structure CommitState where
  committedGen : Nat
  stagedGen : Nat
  phase : CommitPhase
  deriving DecidableEq, Repr

/-- Stage a new candidate generation `nextGen` into a temporary file. -/
def stepWriteTemp (s : CommitState) (nextGen : Nat) : CommitState :=
  { s with stagedGen := nextGen, phase := .tempWritten }

/-- Flush the temporary checkpoint file to durable storage. -/
def stepFsync (s : CommitState) : CommitState :=
  match s.phase with
  | .tempWritten => { s with phase := .fsynced }
  | _ => s

/-- Verify checksum/integrity of the fsynced temporary checkpoint. -/
def stepVerify (s : CommitState) : CommitState :=
  match s.phase with
  | .fsynced => { s with phase := .verified }
  | _ => s

/-- Atomically rename the verified temporary checkpoint to become the active generation. -/
def stepRename (s : CommitState) : CommitState :=
  match s.phase with
  | .verified => { committedGen := s.stagedGen, stagedGen := s.stagedGen, phase := .committed }
  | _ => s

/-- Crash recovery discards any unrenamed temporary state and keeps `committedGen` intact. -/
def crashRecover (s : CommitState) : CommitState :=
  { committedGen := s.committedGen, stagedGen := s.committedGen, phase := .idle }

/-- Writing a temporary checkpoint never alters the durable committed generation. -/
theorem writeTemp_preserves_gen (s : CommitState) (nextGen : Nat) :
    (stepWriteTemp s nextGen).committedGen = s.committedGen := rfl

/-- Fsyncing a temporary checkpoint never alters the durable committed generation. -/
theorem fsync_preserves_gen (s : CommitState) :
    (stepFsync s).committedGen = s.committedGen := by
  unfold stepFsync; cases s.phase <;> rfl

/-- Verifying a temporary checkpoint never alters the durable committed generation. -/
theorem verify_preserves_gen (s : CommitState) :
    (stepVerify s).committedGen = s.committedGen := by
  unfold stepVerify; cases s.phase <;> rfl

/-- Atomic rename is a no-op unless the checkpoint is in the `verified` phase. -/
theorem rename_requires_verified (s : CommitState) (h : s.phase ≠ .verified) :
    stepRename s = s := by
  unfold stepRename
  cases hp : s.phase
  · rfl
  · rfl
  · rfl
  · exact absurd hp h
  · rfl

/-- Completing the full `writeTemp -> fsync -> verify -> rename` sequence commits `nextGen`. -/
theorem rename_advances_gen (s : CommitState) (nextGen : Nat) :
    (stepRename (stepVerify (stepFsync (stepWriteTemp s nextGen)))).committedGen = nextGen := rfl

/-- Crash recovery at any phase preserves the durable committed generation and resets to `idle`. -/
theorem crashRecover_preserves_gen (s : CommitState) :
    (crashRecover s).committedGen = s.committedGen ∧ (crashRecover s).phase = .idle :=
  ⟨rfl, rfl⟩

end AprenderLean.Core.State
