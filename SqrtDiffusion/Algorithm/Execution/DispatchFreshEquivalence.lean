import SqrtDiffusion.Algorithm.Execution.DispatchCoarseStitch

/-! # Actual address-tape execution equals independently fresh retry semantics -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (hscore : Measurable (Function.uncurry score))
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "S" => DispatchSeedTape schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance
local notation "Λ" => dispatchTapeLaw schedule shift hx0 hx1

/-- Exact full-record equality; failures are retained and never conditioned away. -/
theorem dispatchTape_eq_fresh (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    (Λ).map (fun t => run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d)) =
      freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore pending d := by
  generalize he : (g).frontierWeight pending = k
  induction k using Nat.strong_induction_on generalizing pending d with
  | h k ih =>
    classical
    cases pending with
    | nil =>
      simp only [dispatchProgram, run, Measure.map_const, measure_univ, one_smul,
        freshDispatchKernel, Kernel.deterministic_apply]
    | cons v vs =>
      by_cases hb : (N : ℝ) < d.reserved + A
      · have hrun : (fun t : S => run score (dispatchProgram schedule shift hx0 hx1 Cstar N t (v :: vs) d)) =
            (fun _ : S => (((DispatchBoundary.exhausted v vs d, []), []) : R)) := by
          funext t
          rw [dispatchProgram]
          simp only [hb, ite_true, run]
        rw [hrun, Measure.map_const, measure_univ, one_smul, freshDispatchKernel, Kernel.piecewise_apply]
        simp only [Set.mem_ofPred_eq, hb, ite_true, Kernel.deterministic_apply]
      · by_cases hc : schedule.hF < ((g).intervalView v).length
        · let a := (g).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc
          have hincl : (g).coarseInclusion a = v := testedCoarse_inclusion _ _ _ _ _
          let pending' := (g).coarseLeft a :: (g).coarseRight a :: vs
          let d' := (d.reserve v A).reject a
          have hnext : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending' d') :=
            dispatchRejectedReady_reachable schedule shift hx0 hx1 N v vs d z hstart (le_of_not_gt hb) hc
          have hlt := (g).frontierWeight_reject_lt a vs
          rw [hincl, he] at hlt
          let future (t : S) := run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending' d')
          have hf : Measurable future := by
            simpa only [Function.comp_def, id_eq] using
              (measurable_dispatchRun schedule shift hx0 hx1 Cstar N score hscore pending').comp
                ((measurable_const (a := d')).prodMk measurable_id)
          have ha : (g).coarseInclusion a ∈ d'.requested := by
            simp only [d', ControllerMemory.reject, ControllerMemory.reserve, hincl, List.mem_append,
              List.mem_singleton, or_true]
          have hj : (Λ).map (fun t : S => (t a, future t)) =
              (coarseSeedLaw schedule.common.J).prod ((Λ).map future) :=
            dispatchRun_requested_seed_joint schedule shift hx0 hx1 Cstar N score hscore pending' d' z hnext a ha
          have hrec : (Λ).map future = freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore pending' d' := by
            exact ih _ hlt pending' d' hnext rfl
          have hs := measurable_dispatchCoarseStitch schedule shift hx0 hx1 Cstar score hscore a vs d
          have hk := freshCoarseStepKernel_eq_prod schedule shift hx0 hx1 Cstar score hscore a vs
            (freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore pending') d
          rw [hincl] at hk
          rw [freshDispatchKernel, Kernel.piecewise_apply]
          simp only [Set.mem_ofPred_eq, hb, ite_false, hc, dite_true]
          change (Λ).map (fun t => run score (dispatchProgram schedule shift hx0 hx1 Cstar N t (v :: vs) d)) =
            freshCoarseStepKernel schedule shift hx0 hx1 Cstar score a vs
              (freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore pending') d
          calc
            _ = ((Λ).map (fun t : S => (t a, future t))).map
                (dispatchCoarseStitch schedule shift hx0 hx1 Cstar score a vs d) := by
              rw [Measure.map_map hs ((measurable_pi_apply a).prodMk hf)]
              congr 1
              funext t
              exact dispatchRun_coarse_stitch schedule shift hx0 hx1 Cstar score N t v vs d (le_of_not_gt hb) hc
            _ = ((coarseSeedLaw schedule.common.J).prod ((Λ).map future)).map
                (dispatchCoarseStitch schedule shift hx0 hx1 Cstar score a vs d) := by rw [hj]
            _ = _ := by rw [hrec]; exact hk.symm
        · let a : ExactFinePredictorAddress schedule shift hx0 hx1 := ⟨v, le_of_not_gt hc⟩
          let out := run score (exactFinePredictorProgram schedule shift hx0 hx1 a d.value)
          have hrun : (fun t : S => run score (dispatchProgram schedule shift hx0 hx1 Cstar N t (v :: vs) d)) =
              (fun _ : S => dispatchFineRecord schedule shift hx0 hx1 a vs d out) := by
            funext t
            rw [dispatchProgram]
            simp only [hb, ite_false, hc, dite_false, run_map, dispatchFineRecord, a, out]
          rw [hrun, Measure.map_const, measure_univ, one_smul, freshDispatchKernel, Kernel.piecewise_apply]
          simp only [Set.mem_ofPred_eq, hb, ite_false, hc, dite_false, freshFineKernel,
            Kernel.deterministic_apply, a, out]

/-- Initialization supplies the actual initial frontier and its reachability itself. -/
theorem initialDispatchTape_eq_fresh (z : ExactControllerValue data) :
    (Λ).map (fun t => run score (initialDispatchProgram schedule shift hx0 hx1 Cstar N t z)) =
      freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore
        (exactControllerInitial schedule shift hx0 hx1 z).pending
        (exactControllerInitial schedule shift hx0 hx1 z).memory :=
  dispatchTape_eq_fresh schedule shift hx0 hx1 Cstar N score hscore _ _ z ⟨0, .nil _⟩

end SqrtDiffusion.Algorithm
