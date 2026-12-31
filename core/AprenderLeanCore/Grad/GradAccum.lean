/-!
# AprenderLean.Core.Grad.GradAccum

Zero-Mathlib distributed training gradient accumulation conservation, optimizer
step-trigger cadence, integer L1/L-infinity gradient clipping invariants, and
ZeRO-1/2/3 parameter/optimizer shard partition coverage and memory budgets
(`PV-GRAD-001`).
-/

namespace AprenderLean.Core.Grad

/-- Distributed training micro-batch gradient accumulation configuration. -/
structure GradAccumConfig where
  microBatch : Nat
  accumSteps : Nat
  dpWorld : Nat
  hMicroPos : 0 < microBatch
  hAccumPos : 0 < accumSteps
  hDpPos : 0 < dpWorld

/-- ZeRO memory-optimization sharding stage (stages 1, 2, and 3). -/
inductive ZeroStage where
  | stage1
  | stage2
  | stage3
  deriving DecidableEq, Repr

/-- Per-rank accumulated batch size `microBatch * accumSteps`. -/
def localAccumBatch (cfg : GradAccumConfig) : Nat :=
  cfg.microBatch * cfg.accumSteps

/-- Global effective batch size `microBatch * accumSteps * dpWorld`. -/
def globalBatchSize (cfg : GradAccumConfig) : Nat :=
  cfg.microBatch * cfg.accumSteps * cfg.dpWorld

/-- Optimizer step trigger predicate: fires when `step % accumSteps == 0`. -/
def isOptimizerStep (step accumSteps : Nat) : Bool :=
  step % accumSteps == 0

/-- Total completed optimizer steps over `totalMicroSteps` micro-steps. -/
def optimizerSteps (totalMicroSteps accumSteps : Nat) : Nat :=
  totalMicroSteps / accumSteps

/-- Buffered micro-steps remaining after the last completed optimizer step. -/
def remainderMicroSteps (totalMicroSteps accumSteps : Nat) : Nat :=
  totalMicroSteps % accumSteps

/-- Symmetric integer L-infinity elementwise gradient clipping to `[-bound, bound]`. -/
def clipGradInt (g bound : Int) : Int :=
  if g > bound then bound
  else if g < -bound then -bound
  else g

/-- Elementwise gradient clipping over an integer gradient vector. -/
def clipGradVec (grads : List Int) (bound : Int) : List Int :=
  List.map (fun g => clipGradInt g bound) grads

/-- Integer L1 norm of a gradient vector (sum of elementwise absolute values). -/
def gradL1Norm : List Int → Nat
  | [] => 0
  | g :: gs => g.natAbs + gradL1Norm gs

/-- Ceiling shard size per data-parallel rank: `(totalElems + dpWorld - 1) / dpWorld`. -/
def shardSize (totalElems dpWorld : Nat) : Nat :=
  (totalElems + dpWorld - 1) / dpWorld

/-- Per-rank memory footprint in bytes under ZeRO stages 1, 2, or 3. -/
def zeroPerRankBytes (stage : ZeroStage) (paramBytes gradBytes optimBytes dpWorld : Nat) : Nat :=
  match stage with
  | .stage1 => paramBytes + gradBytes + shardSize optimBytes dpWorld
  | .stage2 => paramBytes + shardSize gradBytes dpWorld + shardSize optimBytes dpWorld
  | .stage3 => shardSize paramBytes dpWorld + shardSize gradBytes dpWorld + shardSize optimBytes dpWorld

/-- Unsharded DDP per-rank memory footprint in bytes. -/
def ddpPerRankBytes (paramBytes gradBytes optimBytes : Nat) : Nat :=
  paramBytes + gradBytes + optimBytes

/-- Global effective batch size equals per-rank accumulated batch times `dpWorld`. -/
theorem globalBatchSize_eq_localAccum_mul_dp (cfg : GradAccumConfig) :
    globalBatchSize cfg = localAccumBatch cfg * cfg.dpWorld :=
  rfl

/-- Any valid distributed gradient accumulation configuration has strictly positive global batch size. -/
theorem globalBatchSize_pos (cfg : GradAccumConfig) :
    0 < globalBatchSize cfg := by
  unfold globalBatchSize
  exact Nat.mul_pos (Nat.mul_pos cfg.hMicroPos cfg.hAccumPos) cfg.hDpPos

/-- An optimizer step triggers if and only if `step % accumSteps = 0`. -/
theorem isOptimizerStep_iff (step accumSteps : Nat) :
    isOptimizerStep step accumSteps = true ↔ step % accumSteps = 0 := by
  unfold isOptimizerStep
  simp

/-- Every `k`-th multiple of `accumSteps` triggers an optimizer step. -/
theorem isOptimizerStep_mul (k accumSteps : Nat) :
    isOptimizerStep (k * accumSteps) accumSteps = true := by
  unfold isOptimizerStep
  simp [Nat.mul_mod_left]

/-- Exact micro-step conservation: completed optimizer steps times `accumSteps` plus remainder equals `totalMicroSteps`. -/
theorem optimizerSteps_conservation (totalMicroSteps accumSteps : Nat) :
    optimizerSteps totalMicroSteps accumSteps * accumSteps +
      remainderMicroSteps totalMicroSteps accumSteps = totalMicroSteps := by
  unfold optimizerSteps remainderMicroSteps
  rw [Nat.mul_comm]
  exact Nat.div_add_mod totalMicroSteps accumSteps

/-- Symmetric integer L-infinity clipping preserves the `[-bound, bound]` envelope when `0 ≤ bound`. -/
theorem clipGradInt_bounds {g bound : Int} (hBound : 0 ≤ bound) :
    -bound ≤ clipGradInt g bound ∧ clipGradInt g bound ≤ bound := by
  unfold clipGradInt
  split <;> try split
  all_goals omega

/-- Symmetric integer L-infinity gradient clipping is idempotent when `0 ≤ bound`. -/
theorem clipGradInt_idempotent {g bound : Int} (hBound : 0 ≤ bound) :
    clipGradInt (clipGradInt g bound) bound = clipGradInt g bound := by
  unfold clipGradInt
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- Symmetric integer L-infinity gradient clipping is monotonically non-decreasing in the gradient value. -/
theorem clipGradInt_mono {g₁ g₂ bound : Int} (hLe : g₁ ≤ g₂) (hBound : 0 ≤ bound) :
    clipGradInt g₁ bound ≤ clipGradInt g₂ bound := by
  unfold clipGradInt
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- Elementwise clipping never increases the integer L1 gradient norm and bounds it by `grads.length * bound.toNat`. -/
theorem gradL1Norm_clipGradVec_le (grads : List Int) {bound : Int} (hBound : 0 ≤ bound) :
    gradL1Norm (clipGradVec grads bound) ≤ gradL1Norm grads ∧
      gradL1Norm (clipGradVec grads bound) ≤ grads.length * bound.toNat := by
  unfold clipGradVec
  induction grads with
  | nil =>
    simp [gradL1Norm]
  | cons g gs ih =>
    simp only [List.map, gradL1Norm, List.length_cons]
    have hClipNatAbs : (clipGradInt g bound).natAbs ≤ g.natAbs ∧
        (clipGradInt g bound).natAbs ≤ bound.toNat := by
      unfold clipGradInt
      split <;> try split
      all_goals omega
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- `dpWorld` shards of size `shardSize totalElems dpWorld` cover all `totalElems` elements without loss. -/
theorem shardSize_covers_total {totalElems dpWorld : Nat} (hDp : 0 < dpWorld) :
    totalElems ≤ shardSize totalElems dpWorld * dpWorld := by
  unfold shardSize
  have hDiv := Nat.div_add_mod (totalElems + dpWorld - 1) dpWorld
  have hMod : (totalElems + dpWorld - 1) % dpWorld < dpWorld := Nat.mod_lt _ hDp
  rw [Nat.mul_comm] at hDiv
  omega

/-- Per-rank memory footprint is monotonically non-increasing from DDP through ZeRO-1, ZeRO-2, to ZeRO-3. -/
theorem zeroPerRankBytes_stage_hierarchy (paramBytes gradBytes optimBytes : Nat)
    {dpWorld : Nat} (hDp : 0 < dpWorld) :
    zeroPerRankBytes .stage3 paramBytes gradBytes optimBytes dpWorld ≤
      zeroPerRankBytes .stage2 paramBytes gradBytes optimBytes dpWorld ∧
    zeroPerRankBytes .stage2 paramBytes gradBytes optimBytes dpWorld ≤
      zeroPerRankBytes .stage1 paramBytes gradBytes optimBytes dpWorld ∧
    zeroPerRankBytes .stage1 paramBytes gradBytes optimBytes dpWorld ≤
      ddpPerRankBytes paramBytes gradBytes optimBytes := by
  have hShardLe : ∀ x : Nat, shardSize x dpWorld ≤ x := by
    intro x
    unfold shardSize
    cases x with
    | zero =>
      have hLt : dpWorld - 1 < dpWorld := by omega
      simp [Nat.div_eq_of_lt hLt]
    | succ k =>
      have hMul : k + 1 + dpWorld - 1 ≤ dpWorld * (k + 1) := by
        have h1 : 1 ≤ dpWorld := hDp
        have h2 : k * 1 ≤ k * dpWorld := Nat.mul_le_mul_left k h1
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm dpWorld k]
        rw [Nat.mul_one] at h2
        omega
      exact Nat.div_le_of_le_mul hMul
  have hp := hShardLe paramBytes
  have hg := hShardLe gradBytes
  have ho := hShardLe optimBytes
  dsimp only [zeroPerRankBytes, ddpPerRankBytes]
  omega

/-- Cluster-wide memory across `dpWorld` ranks under any ZeRO stage covers the full model, gradient, and optimizer state. -/
theorem zeroPerRankBytes_cluster_covers (stage : ZeroStage)
    (paramBytes gradBytes optimBytes : Nat) {dpWorld : Nat} (hDp : 0 < dpWorld) :
    paramBytes + gradBytes + optimBytes ≤
      zeroPerRankBytes stage paramBytes gradBytes optimBytes dpWorld * dpWorld := by
  have hpCov : paramBytes ≤ shardSize paramBytes dpWorld * dpWorld := shardSize_covers_total hDp
  have hgCov : gradBytes ≤ shardSize gradBytes dpWorld * dpWorld := shardSize_covers_total hDp
  have hoCov : optimBytes ≤ shardSize optimBytes dpWorld * dpWorld := shardSize_covers_total hDp
  have hpRep : paramBytes ≤ paramBytes * dpWorld := Nat.le_mul_of_pos_right paramBytes hDp
  have hgRep : gradBytes ≤ gradBytes * dpWorld := Nat.le_mul_of_pos_right gradBytes hDp
  cases stage <;> unfold zeroPerRankBytes <;> simp only [Nat.add_mul] <;> omega

end AprenderLean.Core.Grad
