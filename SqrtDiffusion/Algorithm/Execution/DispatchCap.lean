import SqrtDiffusion.Algorithm.Execution.DispatchBounded

/-! # Actual physical cap and a guaranteed handoff at the original full allowance -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid

namespace ShiftedGrid.ControllerRun
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}
variable {hf : 0 < f} {hm : 1 ≤ m} {A : ℝ} {N : ℕ}
theorem dispatch_trans {s t u : g.ControllerState f m X} {n k : ℕ}
    (h : g.ControllerRun hf hm A N s n t) (h' : g.ControllerRun hf hm A N t k u) :
    g.ControllerRun hf hm A N s (n + k) u := by
  induction h' with
  | nil => simpa using h
  | snoc hr hs ih => simpa only [Nat.add_assoc] using ControllerRun.snoc ih hs
end ShiftedGrid.ControllerRun

variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance

namespace DispatchTrace
variable {pending d result trace}
variable (h : DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace)
include h

theorem reachable (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    ExactControllerReachable schedule shift hx0 hx1 N z result.state := by
  obtain ⟨k, hk⟩ := hstart
  obtain ⟨n, hn⟩ := h.controllerRun schedule shift hx0 hx1 Cstar N seeds
  exact ⟨k + n, hk.dispatch_trans hn⟩

theorem cost_le_half_reservation (hc : Parameters.PrecorrectorCalibration c) :
    (trace.length : ℝ) ≤ (result.state.memory.reserved - d.reserved) / 2 := by
  have hb : (trace.length : ℝ) ≤ (result.2.length : ℝ) * (dispatchCoarseCost schedule.common.J : ℝ) := by
    exact_mod_cast h.cost_le schedule shift hx0 hx1 Cstar N seeds
  have hcost := schedule.common.dispatchCoarseCost_le_half_allowance hc
  have hm := mul_le_mul_of_nonneg_left hcost (show (0 : ℝ) ≤ result.2.length by positivity)
  have hr := h.reservations schedule shift hx0 hx1 Cstar N seeds
  nlinarith

theorem cost_le_cap (hc : Parameters.PrecorrectorCalibration c) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) : trace.length ≤ N := by
  have h0 := (exactController_reservations schedule shift hx0 hx1 N z hstart).2.1
  have hN := (exactController_reservations schedule shift hx0 hx1 N z
    (h.reachable schedule shift hx0 hx1 Cstar N seeds z hstart)).2.2
  have hcost := h.cost_le_half_reservation schedule shift hx0 hx1 Cstar N seeds hc
  have hb : (trace.length : ℝ) ≤ N := by
    have hN0 : (0 : ℝ) ≤ N := by positivity
    change 0 ≤ d.reserved at h0
    linarith
  exact_mod_cast hb

theorem requested_nodup (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    (result.2.map DispatchAttempt.address).Nodup := by
  have hn := (exactController_request_bounds schedule shift hx0 hx1 N z
    (h.reachable schedule shift hx0 hx1 Cstar N seeds z hstart)).1
  rw [h.requested schedule shift hx0 hx1 Cstar N seeds] at hn
  exact (List.nodup_append.mp hn).2.1

theorem handoff_above_W (hc : Parameters.PrecorrectorCalibration c) (hWN : schedule.common.W ≤ N)
    (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d))
    (htime : d.time < schedule.common.uMax) : result.1.isHandoff := by
  have hr := h.reachable schedule shift hx0 hx1 Cstar N seeds z hstart
  have hu := (h.unchanged schedule shift hx0 hx1 Cstar N seeds).1
  rcases result with ⟨boundary, ledger⟩
  cases boundary with
  | completed final =>
    have ht := exactController_completed_time schedule shift hx0 hx1 N z hr
    change final.time = d.time at hu
    exact False.elim (by linarith)
  | exhausted v vs final =>
    exact False.elim (exactController_no_budget_stop_above_W schedule hc.1 shift hx0 hx1 z N hWN v vs final hr)
  | fine => trivial
  | coarse => trivial

end DispatchTrace

theorem dispatchProgram_replies_cap (hc : Parameters.PrecorrectorCalibration c) (z : ExactControllerValue data)
    {pending d result trace}
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d))
    (h : Replies (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) result trace) : trace.length ≤ N :=
  (dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N seeds h).cost_le_cap
    schedule shift hx0 hx1 Cstar N seeds hc z hstart

/-- Arbitrary prior raw answers need not agree with the score chosen on the residual tail. -/
theorem dispatchProgram_prefix_cap (hc : Parameters.PrecorrectorCalibration c) (z : ExactControllerValue data)
    {pending d trace tail}
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d))
    (h : Prefix (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) trace tail) : trace.length ≤ N := by
  have hr := h.replies_append (run_replies (fun _ _ => 0) tail)
  have hb := dispatchProgram_replies_cap schedule shift hx0 hx1 Cstar N seeds hc z hstart hr
  rw [List.length_append] at hb
  omega

theorem initialDispatchProgram_replies_cap (hc : Parameters.PrecorrectorCalibration c)
    (z : ExactControllerValue data) {result trace}
    (h : Replies (initialDispatchProgram schedule shift hx0 hx1 Cstar N seeds z) result trace) : trace.length ≤ N :=
  dispatchProgram_replies_cap schedule shift hx0 hx1 Cstar N seeds hc z ⟨0, .nil _⟩ h

theorem initialDispatchProgram_prefix_cap (hc : Parameters.PrecorrectorCalibration c)
    (z : ExactControllerValue data) {trace tail}
    (h : Prefix (initialDispatchProgram schedule shift hx0 hx1 Cstar N seeds z) trace tail) : trace.length ≤ N :=
  dispatchProgram_prefix_cap schedule shift hx0 hx1 Cstar N seeds hc z ⟨0, .nil _⟩ h

theorem initialDispatchProgram_handoff (hc : Parameters.PrecorrectorCalibration c)
    (hWN : schedule.common.W ≤ N) (z : ExactControllerValue data) {result trace}
    (h : Replies (initialDispatchProgram schedule shift hx0 hx1 Cstar N seeds z) result trace) :
    result.1.isHandoff ∧ result.1.prepared := by
  have ht := dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N seeds h
  exact ⟨ht.handoff_above_W schedule shift hx0 hx1 Cstar N seeds hc hWN z
    ⟨0, .nil _⟩ schedule.common.uMin_lt_uMax,
    ht.prepared schedule shift hx0 hx1 Cstar N seeds⟩

end SqrtDiffusion.Algorithm
