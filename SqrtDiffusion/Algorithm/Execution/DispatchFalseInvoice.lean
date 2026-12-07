import SqrtDiffusion.Algorithm.Execution.DispatchFalseCount

/-! # The actual non-refunded reservation invoice for executed attempts -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)
local notation "A" => schedule.common.localAllowance

/-- Charges count every attempted entry, not only accepted or long-running entries. -/
theorem DispatchTrace.count_invoice {pending d result trace}
    (h : DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace)
    (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    A * (result.2.length : ℝ) = result.state.memory.reserved - d.reserved ∧
      0 ≤ d.reserved ∧ d.reserved ≤ result.state.memory.reserved ∧ result.state.memory.reserved ≤ N ∧
      (dispatchCoarseCount schedule shift hx0 hx1 result.2 : ℝ) ≤ (N - d.reserved) / A := by
  have hr := h.reservations schedule shift hx0 hx1 Cstar N seeds
  have h0 := (exactController_reservations schedule shift hx0 hx1 N z hstart).2.1
  have hN := (exactController_reservations schedule shift hx0 hx1 N z
    (h.reachable schedule shift hx0 hx1 Cstar N seeds z hstart)).2.2
  change 0 ≤ d.reserved at h0
  have hn : 0 ≤ (result.2.length : ℝ) * A := mul_nonneg (by positivity) schedule.common.localAllowance_pos.le
  have hlen : (result.2.length : ℝ) ≤ (N - d.reserved) / A := by
    apply (le_div_iff₀ schedule.common.localAllowance_pos).2
    linarith
  have hc : (dispatchCoarseCount schedule shift hx0 hx1 result.2 : ℝ) ≤ result.2.length := by
    exact_mod_cast dispatchCoarseCount_le_length schedule shift hx0 hx1 result.2
  refine ⟨?_, h0, ?_, hN, hc.trans hlen⟩ <;> nlinarith

variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (hscore : Measurable (Function.uncurry score))
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1

theorem dispatchRun_coarseCount_le (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    (dispatchCoarseCount schedule shift hx0 hx1
      (run score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d)).1.2 : ℝ) ≤
        (N - d.reserved) / A :=
  (dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N seeds (run_replies score _)).count_invoice
    schedule shift hx0 hx1 Cstar N seeds z hstart |>.2.2.2.2

omit seeds in
/-- The probabilistic cap is inherited from the pathwise invoice via the proved full-law equality. -/
theorem freshDispatchKernel_coarseCount_le (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    ∀ᵐ r ∂freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore pending d,
      (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ) ≤ (N - d.reserved) / A := by
  rw [← dispatchTape_eq_fresh schedule shift hx0 hx1 Cstar N score hscore pending d z hstart]
  have hm : Measurable (fun r : R => (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((measurable_dispatchCoarseCount schedule shift hx0 hx1).comp (measurable_snd.comp measurable_fst))
  have hr : Measurable (fun t : DispatchSeedTape schedule shift hx0 hx1 =>
      run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d)) := by
    simpa only [Function.comp_def, id_eq] using
      (measurable_dispatchRun schedule shift hx0 hx1 Cstar N score hscore pending).comp
        (measurable_const.prodMk measurable_id)
  apply (ae_map_iff hr.aemeasurable (measurableSet_le hm measurable_const)).2
  exact ae_of_all _ fun t => dispatchRun_coarseCount_le schedule shift hx0 hx1 Cstar N t score pending d z hstart

end SqrtDiffusion.Algorithm
