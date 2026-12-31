/-!
# AprenderLean.Core.MoE.TopKRouter
Zero-Mathlib Mixture-of-Experts (MoE) Top-K router configuration, route validity,
per-expert dispatch capacity conservation, total capacity ceiling, zero-drop
characterization, and routed assignment monotonicity (`PV-MOE-001`).
-/

namespace AprenderLean.Core.MoE

/-- Valid Mixture-of-Experts Top-K routing configuration. -/
structure MoEConfig where
  numExperts : Nat
  topK : Nat
  capacityPerExpert : Nat
  hExpertsPos : 0 < numExperts
  hTopKPos : 0 < topK
  hTopKLe : topK ≤ numExperts

/-- A token's routed expert list is valid when it selects exactly `topK` in-bounds experts. -/
def ValidRoute (cfg : MoEConfig) (experts : List Nat) : Prop :=
  experts.length = cfg.topK ∧ (∀ e, e ∈ experts → e < cfg.numExperts)

/-- Number of tokens admitted to an expert given its incoming `load` and slot `cap`. -/
def admittedCount (load cap : Nat) : Nat :=
  min load cap

/-- Number of tokens dropped by an expert when `load` exceeds its slot `cap`. -/
def droppedCount (load cap : Nat) : Nat :=
  load - min load cap

/-- Sum of a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Total admitted token assignments across all experts for uniform capacity `cap`. -/
def totalAdmitted (loads : List Nat) (cap : Nat) : Nat :=
  sumList (List.map (fun l => admittedCount l cap) loads)

/-- Total dropped token assignments across all experts for uniform capacity `cap`. -/
def totalDropped (loads : List Nat) (cap : Nat) : Nat :=
  sumList (List.map (fun l => droppedCount l cap) loads)

/-- Total token-to-expert routing assignments for `numTokens` tokens with `topK` experts each. -/
def totalRoutedAssignments (numTokens topK : Nat) : Nat :=
  numTokens * topK

/-- Every expert index in a valid route is strictly less than `numExperts`. -/
theorem validRoute_expert_lt {cfg : MoEConfig} {experts : List Nat} {e : Nat}
    (hValid : ValidRoute cfg experts) (hMem : e ∈ experts) :
    e < cfg.numExperts :=
  hValid.2 e hMem

/-- Every valid route selects at least one expert (`0 < experts.length`). -/
theorem validRoute_nonempty {cfg : MoEConfig} {experts : List Nat}
    (hValid : ValidRoute cfg experts) :
    0 < experts.length := by
  rw [hValid.1]
  exact cfg.hTopKPos

/-- A valid route never selects more experts than `numExperts`. -/
theorem validRoute_length_le_numExperts {cfg : MoEConfig} {experts : List Nat}
    (hValid : ValidRoute cfg experts) :
    experts.length ≤ cfg.numExperts := by
  rw [hValid.1]
  exact cfg.hTopKLe

/-- Admitted token count for an expert never exceeds its dispatch slot capacity `cap`. -/
theorem admittedCount_le_cap (load cap : Nat) :
    admittedCount load cap ≤ cap :=
  Nat.min_le_right load cap

/-- Admitted token count for an expert never exceeds its incoming `load`. -/
theorem admittedCount_le_load (load cap : Nat) :
    admittedCount load cap ≤ load :=
  Nat.min_le_left load cap

/-- Exact per-expert token conservation: admitted plus dropped equals incoming load. -/
theorem admitted_add_dropped_eq_load (load cap : Nat) :
    admittedCount load cap + droppedCount load cap = load := by
  unfold admittedCount droppedCount
  have hle : min load cap ≤ load := Nat.min_le_left load cap
  omega

/-- An expert drops zero tokens if and only if its incoming load does not exceed `cap`. -/
theorem droppedCount_eq_zero_iff (load cap : Nat) :
    droppedCount load cap = 0 ↔ load ≤ cap := by
  unfold droppedCount
  omega

/-- `sumList` is additive over list concatenation. -/
theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]

/-- Total admitted tokens across experts never exceed `loads.length * cap`. -/
theorem totalAdmitted_le_capacity_ceiling (loads : List Nat) (cap : Nat) :
    totalAdmitted loads cap ≤ loads.length * cap := by
  unfold totalAdmitted
  induction loads with
  | nil => simp [sumList]
  | cons l ls ih =>
    simp only [List.map, sumList, List.length_cons]
    have hHead : admittedCount l cap ≤ cap := admittedCount_le_cap l cap
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Global token conservation across all experts: total admitted plus total dropped equals total load. -/
theorem totalAdmitted_add_totalDropped_eq_sumList (loads : List Nat) (cap : Nat) :
    totalAdmitted loads cap + totalDropped loads cap = sumList loads := by
  unfold totalAdmitted totalDropped
  induction loads with
  | nil => simp [sumList]
  | cons l ls ih =>
    simp only [List.map, sumList]
    have hHead : admittedCount l cap + droppedCount l cap = l :=
      admitted_add_dropped_eq_load l cap
    omega

/-- Zero tokens are dropped across the router if and only if every expert load is at most `cap`. -/
theorem totalDropped_eq_zero_iff (loads : List Nat) (cap : Nat) :
    totalDropped loads cap = 0 ↔ ∀ l, l ∈ loads → l ≤ cap := by
  unfold totalDropped
  induction loads with
  | nil =>
    simp [sumList]
  | cons l ls ih =>
    simp only [List.map, sumList, List.mem_cons]
    constructor
    · intro hZero x hx
      have hHeadZero : droppedCount l cap = 0 := by omega
      have hTailZero : sumList (List.map (fun l => droppedCount l cap) ls) = 0 := by omega
      rcases hx with rfl | hxMem
      · exact (droppedCount_eq_zero_iff x cap).mp hHeadZero
      · exact (ih.mp hTailZero) x hxMem
    · intro hAll
      have hHeadLe : l ≤ cap := hAll l (Or.inl rfl)
      have hHeadZero : droppedCount l cap = 0 := (droppedCount_eq_zero_iff l cap).mpr hHeadLe
      have hTailZero : sumList (List.map (fun l => droppedCount l cap) ls) = 0 :=
        ih.mpr (fun x hx => hAll x (Or.inr hx))
      omega

/-- Total routed assignments are monotone in both token count and `topK`. -/
theorem totalRoutedAssignments_mono {n₁ n₂ k₁ k₂ : Nat}
    (hn : n₁ ≤ n₂) (hk : k₁ ≤ k₂) :
    totalRoutedAssignments n₁ k₁ ≤ totalRoutedAssignments n₂ k₂ := by
  unfold totalRoutedAssignments
  exact Nat.mul_le_mul hn hk

end AprenderLean.Core.MoE
