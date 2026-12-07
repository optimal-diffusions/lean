import SqrtDiffusion.Algorithm.ControllerEdges
import SqrtDiffusion.Algorithm.ControllerProtocolTrace
import SqrtDiffusion.Algorithm.ControllerDeterminism
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The exact-schedule bounded adaptive controller

Constants precede problem data; the original shift, squared fine scale, margin
three and real local allowance are unchanged. The initialized point is a raw
Euclidean value. Gaussian initialization and actual local code remain suppliers.
These are interaction/reservation theorems, not a completed sampler theorem.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm
open ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}

abbrev ExactControllerValue (data : Parameters.ProblemData) := EuclideanSpace ℝ (Fin data.d)

abbrev ExactControllerState (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) :=
  (exactGrid s x hx0 hx1).ControllerState s.hF 3 (ExactControllerValue data)

abbrev ExactControllerMemory (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) :=
  (exactGrid s x hx0 hx1).ControllerMemory s.hF 3 (ExactControllerValue data)

def exactControllerInitial (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (z : ExactControllerValue data) :
    ExactControllerState s x hx0 hx1 :=
  (exactGrid s x hx0 hx1).controllerInitial s.hF_pos z

abbrev ExactControllerStep (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (N : ℕ) :=
  (exactGrid s x hx0 hx1).ControllerStep (X := ExactControllerValue data)
    s.hF_pos (by decide : 1 ≤ 3) s.common.localAllowance N

abbrev ExactControllerRun (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (N : ℕ) :=
  (exactGrid s x hx0 hx1).ControllerRun (X := ExactControllerValue data)
    s.hF_pos (by decide : 1 ≤ 3) s.common.localAllowance N

abbrev ExactControllerReachable (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (N : ℕ) (z : ExactControllerValue data) :=
  (exactGrid s x hx0 hx1).ControllerReachable s.hF_pos (by decide : 1 ≤ 3)
    s.common.localAllowance N z

def exactControllerTree (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (N : ℕ) (z : ExactControllerValue data) :=
  controllerTree s.hF_pos (by decide : 1 ≤ 3) s.common.localAllowance N
    (((exactGrid s x hx0 hx1).forestSeeds s.hF_pos 3).map (exactGrid s x hx0 hx1).seedAddress)
    (⟨s.common.uMin, z, 0, [], [], []⟩ : ExactControllerMemory s x hx0 hx1)

/-- This is exactly the source's terminal projection; the flag is retained
separately, so a completed zero value is never mistaken for budget exhaustion. -/
def exactControllerOutput (result : ControllerResult (ExactControllerValue data)) :
    ExactControllerValue data :=
  match result with
  | .completed z => Real.sqrt data.delta • z
  | .budgetExhausted => 0

section Exact
variable (s : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC)
variable (N : ℕ) (z : ExactControllerValue data)

theorem exactController_initial_partition :
    ((exactControllerInitial s x hx0 hx1 z).pending.map (exactGrid s x hx0 hx1).intervalView) =
      exactInitialPartition s x hx0 hx1 := by
  simp only [exactControllerInitial, controllerInitial, ControllerState.pending,
    List.map_map, Function.comp_def, ShiftedGrid.seedAddress_view, ShiftedGrid.forestSeeds_view]
  rfl

theorem exactController_tree_bounded :
    ControllerProtocol.Bounded (Fintype.card (ExactPotentialAddress s x hx0 hx1))
      (exactControllerTree s x hx0 hx1 N z) :=
  controllerTree_initial_bounded s.hF_pos (by decide) s.common.localAllowance N z

theorem exactController_branch_run {r : ℕ} {t : ExactControllerState s x hx0 hx1}
    (h : ControllerProtocol.Branch (exactControllerTree s x hx0 hx1 N z) r t) :
    ExactControllerRun s x hx0 hx1 N (exactControllerInitial s x hx0 hx1 z) (2 * r + 1) t :=
  controllerTree_branch_run s.hF_pos (by decide) s.common.localAllowance N _ _ h

theorem exactController_transition_bound {t : ExactControllerState s x hx0 hx1} {n : ℕ}
    (h : ExactControllerRun s x hx0 hx1 N (exactControllerInitial s x hx0 hx1 z) n t) :
    n ≤ 2 * Fintype.card (ExactPotentialAddress s x hx0 hx1) + 1 :=
  controller_transition_bound s.hF_pos (by decide) s.common.localAllowance N z h

theorem exactController_request_bounds {t : ExactControllerState s x hx0 hx1}
    (h : ExactControllerReachable s x hx0 hx1 N z t) :
    t.memory.requested.Nodup ∧
      t.memory.requested.length ≤ Fintype.card (ExactPotentialAddress s x hx0 hx1) ∧
      t.memory.requested.length ≤ ⌊(N : ℝ) / s.common.localAllowance⌋₊ :=
  ⟨controller_requested_nodup s.hF_pos (by decide) s.common.localAllowance N z h,
    controller_request_bound s.hF_pos (by decide) s.common.localAllowance N z h,
    controller_request_floor_bound s.hF_pos (by decide) s.common.localAllowance N
      s.common.localAllowance_pos z h⟩

theorem exactController_reservations {t : ExactControllerState s x hx0 hx1}
    (h : ExactControllerReachable s x hx0 hx1 N z t) :
    t.memory.reserved = (t.memory.requested.length : ℝ) * s.common.localAllowance ∧
      0 ≤ t.memory.reserved ∧ t.memory.reserved ≤ N :=
  controller_reservations s.hF_pos (by decide) s.common.localAllowance N
    s.common.localAllowance_pos.le z h

theorem exactController_chains {t : ExactControllerState s x hx0 hx1}
    (h : ExactControllerReachable s x hx0 hx1 N z t) :
    IntervalChain s.common.uMin (t.memory.accepted.map (exactGrid s x hx0 hx1).intervalView)
      t.memory.time ∧
    IntervalChain t.memory.time (t.pending.map (exactGrid s x hx0 hx1).intervalView) s.common.uMax :=
  controller_chains s.hF_pos (by decide) s.common.localAllowance N z h

theorem exactController_completed_forest {d : ExactControllerMemory s x hx0 hx1}
    (h : ExactControllerReachable s x hx0 hx1 N z (.completed d)) :
    d.requested = exactForestNodes s x hx0 hx1 (extractedChoice d) ∧
      d.accepted = exactForestLeaves s x hx0 hx1 (extractedChoice d) :=
  controller_completed_forest s.hF_pos (by decide) s.common.localAllowance N z h

theorem exactController_completed_counts {d : ExactControllerMemory s x hx0 hx1}
    (h : ExactControllerReachable s x hx0 hx1 N z (.completed d)) :
    d.requested.length = (exactInitialPartition s x hx0 hx1).length + 2 * d.rejected.length ∧
      d.accepted.length = (exactInitialPartition s x hx0 hx1).length + d.rejected.length :=
  controller_completed_counts s.hF_pos (by decide) s.common.localAllowance N z h

theorem exactController_completed_time {d : ExactControllerMemory s x hx0 hx1}
    (h : ExactControllerReachable s x hx0 hx1 N z (.completed d)) : d.time = s.common.uMax :=
  controller_completed_time s.hF_pos (by decide) s.common.localAllowance N z h

theorem exactController_completed_reservation {d : ExactControllerMemory s x hx0 hx1}
    (h : ExactControllerReachable s x hx0 hx1 N z (.completed d)) :
    d.reserved = s.common.localAllowance *
      ((exactInitialPartition s x hx0 hx1).length + 2 * d.rejected.length : ℕ) ∧
    d.reserved ≤ s.common.localAllowance * Fintype.card (ExactPotentialAddress s x hx0 hx1) := by
  have he := (exactController_reservations s x hx0 hx1 N z h).1
  have hn := (exactController_completed_counts s x hx0 hx1 N z h).1
  have hb := (exactController_request_bounds s x hx0 hx1 N z h).2.1
  change d.reserved = (d.requested.length : ℝ) * s.common.localAllowance at he
  constructor
  · rw [he, hn, mul_comm]
  · rw [he, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) s.common.localAllowance_pos.le

theorem exactController_sufficient_cap
    (hcap : s.common.localAllowance * Fintype.card (ExactPotentialAddress s x hx0 hx1) ≤ N)
    (v : ExactPotentialAddress s x hx0 hx1) (vs : List (ExactPotentialAddress s x hx0 hx1))
    (d : ExactControllerMemory s x hx0 hx1) :
    ¬ExactControllerReachable s x hx0 hx1 N z (.exhausted v vs d) :=
  controller_no_exhaustion s.hF_pos (by decide) s.common.localAllowance N
    s.common.localAllowance_pos.le hcap z

/-- An explicit sufficient-budget estimate. The manuscript's W remains unchanged;
its simultaneous constant compatibility has not been proved by this estimate. -/
theorem exactController_numerical_allowance :
    s.common.localAllowance * Fintype.card (ExactPotentialAddress s x hx0 hx1) <
      s.common.localAllowance * (4 * (s.common.uMax - s.common.uMin + s.hC) / s.hF + 2) :=
  mul_lt_mul_of_pos_left (exactPotential_count_lt s x hx0 hx1) s.common.localAllowance_pos

theorem exactController_matched_cap_endpoints (M : ℕ) (hNM : N ≤ M)
    (inputs : List (ControllerInput (ExactControllerValue data)))
    {low high : ExactControllerState s x hx0 hx1}
    (hlow : controllerReplay s.hF_pos (by decide) s.common.localAllowance N
      (exactControllerInitial s x hx0 hx1 z) inputs = some low)
    (hhigh : controllerReplay s.hF_pos (by decide) s.common.localAllowance M
      (exactControllerInitial s x hx0 hx1 z) inputs = some high)
    (hstop : ¬low.isExhausted) : low = high :=
  controllerReplay_matched_caps_eq s.hF_pos (by decide) s.common.localAllowance N M hNM hlow hhigh hstop

@[simp] theorem exactController_completed_output (value : ExactControllerValue data) :
    exactControllerOutput (.completed value) = Real.sqrt data.delta • value := rfl

@[simp] theorem exactController_budget_output :
    exactControllerOutput (ControllerResult.budgetExhausted : ControllerResult (ExactControllerValue data)) = 0 := rfl

end Exact
end SqrtDiffusion.Algorithm
