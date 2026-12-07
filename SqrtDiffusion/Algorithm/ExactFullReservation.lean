import SqrtDiffusion.Algorithm.ExactReservationBound
import SqrtDiffusion.Algorithm.ExactAdaptiveController

/-! # Source-W reservation consumers for the bounded exact controller

The new arithmetic theorem discharges the old sufficient-cap premise. These
results concern requested reservations, including failures without refunds.
A finite protocol branch supplies replies; no theorem below asserts that an
external local implementation returns or counts its actual score evaluations.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm
open Parameters ShiftedGrid
variable {c : Constants} {data : ProblemData}
variable (s : ExactSchedule c data) (hc : FullReservationCalibration c)
variable (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC)
variable (z : ExactControllerValue data)

include hc in
theorem exactController_no_budget_stop_at_W
    (v : ExactPotentialAddress s x hx0 hx1) (vs : List (ExactPotentialAddress s x hx0 hx1))
    (d : ExactControllerMemory s x hx0 hx1) :
    ¬ExactControllerReachable s x hx0 hx1 s.common.W z (.exhausted v vs d) :=
  exactController_sufficient_cap s x hx0 hx1 s.common.W z
    (exactPotential_reservation_lt_W s hc x hx0 hx1).le v vs d

include hc in
theorem exactController_no_budget_stop_above_W (N : ℕ) (hWN : s.common.W ≤ N)
    (v : ExactPotentialAddress s x hx0 hx1) (vs : List (ExactPotentialAddress s x hx0 hx1))
    (d : ExactControllerMemory s x hx0 hx1) :
    ¬ExactControllerReachable s x hx0 hx1 N z (.exhausted v vs d) :=
  exactController_sufficient_cap s x hx0 hx1 N z
    ((exactPotential_reservation_lt_W s hc x hx0 hx1).le.trans (by exact_mod_cast hWN)) v vs d

include hc in
theorem exactController_reached_reservation_at_W {t : ExactControllerState s x hx0 hx1}
    (h : ExactControllerReachable s x hx0 hx1 s.common.W z t) :
    t.memory.reserved = (t.memory.requested.length : ℝ) * s.common.localAllowance ∧
    0 ≤ t.memory.reserved ∧ t.memory.reserved ≤ s.common.W ∧
    t.memory.reserved < s.common.W := by
  have hr := exactController_reservations s x hx0 hx1 s.common.W z h
  have hn := (exactController_request_bounds s x hx0 hx1 s.common.W z h).2.1
  refine ⟨hr.1, hr.2.1, hr.2.2, ?_⟩
  rw [hr.1, mul_comm]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) s.common.localAllowance_pos.le).trans_lt
    (exactPotential_reservation_lt_W s hc x hx0 hx1)

include hc in
theorem exactController_completed_reservation_at_W {d : ExactControllerMemory s x hx0 hx1}
    (h : ExactControllerReachable s x hx0 hx1 s.common.W z (.completed d)) :
    d.reserved = s.common.localAllowance *
      ((exactInitialPartition s x hx0 hx1).length + 2 * d.rejected.length : ℕ) ∧
    d.reserved ≤ s.common.localAllowance * Fintype.card (ExactPotentialAddress s x hx0 hx1) ∧
    d.reserved < s.common.W := by
  have hr := exactController_completed_reservation s x hx0 hx1 s.common.W z h
  exact ⟨hr.1, hr.2, hr.2.trans_lt (exactPotential_reservation_lt_W s hc x hx0 hx1)⟩

include hc in
/-- Every terminal branch of the actual tree at W is a completed endpoint at uMax. -/
theorem exactController_branch_completed_at_W {r : ℕ} {t : ExactControllerState s x hx0 hx1}
    (h : ControllerProtocol.Branch (exactControllerTree s x hx0 hx1 s.common.W z) r t) :
    ∃ d : ExactControllerMemory s x hx0 hx1,
      t = .completed d ∧ d.time = s.common.uMax ∧
      exactControllerOutput (ControllerResult.completed d.value) = Real.sqrt data.delta • d.value ∧
      d.reserved < s.common.W := by
  have hr : ExactControllerReachable s x hx0 hx1 s.common.W z t :=
    ⟨2 * r + 1, exactController_branch_run s x hx0 hx1 s.common.W z h⟩
  have ht := h.terminal
  cases t with
  | ready pending d => exact False.elim ht
  | coarse a vs d => exact False.elim ht
  | fine v vs d => exact False.elim ht
  | exhausted v vs d => exact False.elim (exactController_no_budget_stop_at_W s hc x hx0 hx1 z v vs d hr)
  | completed d =>
    exact ⟨d, rfl, exactController_completed_time s x hx0 hx1 s.common.W z hr,
      rfl, (exactController_completed_reservation_at_W s hc x hx0 hx1 z hr).2.2⟩

/-- No arithmetic supplier premise remains after constructing the absolute constants,
before arbitrary problem data, original shift, starting point and reply history. -/
theorem calibratedController_no_budget_stop (earlier : Constants)
    (data : ProblemData) (s : ExactSchedule (calibrateFullReservation earlier) data)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (z : ExactControllerValue data)
    (v : ExactPotentialAddress s x hx0 hx1) (vs : List (ExactPotentialAddress s x hx0 hx1))
    (d : ExactControllerMemory s x hx0 hx1) :
    ¬ExactControllerReachable s x hx0 hx1 s.common.W z (.exhausted v vs d) :=
  exactController_no_budget_stop_at_W s (calibrateFullReservation_calibrated earlier) x hx0 hx1 z v vs d

theorem calibratedController_branch_completed (earlier : Constants)
    (data : ProblemData) (s : ExactSchedule (calibrateFullReservation earlier) data)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (z : ExactControllerValue data)
    {r : ℕ} {t : ExactControllerState s x hx0 hx1}
    (h : ControllerProtocol.Branch (exactControllerTree s x hx0 hx1 s.common.W z) r t) :
    ∃ d : ExactControllerMemory s x hx0 hx1,
      t = .completed d ∧ d.time = s.common.uMax ∧
      exactControllerOutput (ControllerResult.completed d.value) = Real.sqrt data.delta • d.value ∧
      d.reserved < s.common.W :=
  exactController_branch_completed_at_W s (calibrateFullReservation_calibrated earlier) x hx0 hx1 z h

end SqrtDiffusion.Algorithm
