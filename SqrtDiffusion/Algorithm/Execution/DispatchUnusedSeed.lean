import SqrtDiffusion.Algorithm.Execution.DispatchRunMeasurable
import SqrtDiffusion.Algorithm.Execution.DispatchTapeLaw

/-! # A reachable continuation ignores every previously requested coarse seed

This is the actual non-reuse argument needed for full fresh-retry disintegration.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "S" => DispatchSeedTape schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance

theorem dispatchAttempt_coarse_mem {rs : List (DispatchAttempt schedule shift hx0 hx1)} {a : C}
    (ha : a ∈ rs.filterMap DispatchAttempt.coarseAddress) :
    (g).coarseInclusion a ∈ rs.map DispatchAttempt.address := by
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp ha
  cases r with
  | fine v out => simp [DispatchAttempt.coarseAddress] at he
  | coarse b out =>
    simp only [DispatchAttempt.coarseAddress, Option.some.injEq] at he
    subst b
    exact List.mem_map.mpr ⟨.coarse a out, hr, rfl⟩

/-- The old requested history and the new complete ledger are disjoint. -/
theorem dispatchRun_ignore_requested (pending : List P) (d : M)
    (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d))
    (a : C) (ha : (g).coarseInclusion a ∈ d.requested)
    (s t : S) (hst : ∀ i, i ≠ a → s i = t i) :
    run score (dispatchProgram schedule shift hx0 hx1 Cstar N s pending d) =
      run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d) := by
  have h := dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N t
    (run_replies score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d))
  have hn := (exactController_request_bounds schedule shift hx0 hx1 N z
    (h.reachable schedule shift hx0 hx1 Cstar N t z hstart)).1
  rw [h.requested schedule shift hx0 hx1 Cstar N t] at hn
  have hd := (List.nodup_append.mp hn).2.2
  apply dispatchProgram_run_changeSeeds schedule shift hx0 hx1 Cstar N t s pending d score
  intro i hi
  apply hst i
  intro he
  subst i
  exact hd _ ha _ (dispatchAttempt_coarse_mem schedule shift hx0 hx1 hi) rfl

/-- Exact joint law of the consumed entry and the whole later record. -/
theorem dispatchRun_requested_seed_joint (hscore : Measurable (Function.uncurry score))
    (pending : List P) (d : M) (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d))
    (a : C) (ha : (g).coarseInclusion a ∈ d.requested) :
    (dispatchTapeLaw schedule shift hx0 hx1).map
      (fun t => (t a, run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d))) =
      (coarseSeedLaw schedule.common.J).prod ((dispatchTapeLaw schedule shift hx0 hx1).map
        (fun t => run score (dispatchProgram schedule shift hx0 hx1 Cstar N t pending d))) := by
  apply dispatchTape_fresh_joint schedule shift hx0 hx1 a
  · simpa only [Function.comp_def, id_eq] using
      (measurable_dispatchRun schedule shift hx0 hx1 Cstar N score hscore pending).comp
        ((measurable_const (a := d)).prodMk measurable_id)
  · exact dispatchRun_ignore_requested schedule shift hx0 hx1 Cstar N score pending d z hstart a ha

/-- The source controller's actual dispatch/fail transitions preserve reachability. -/
theorem dispatchRejectedReady_reachable (v : P) (vs : List P) (d : M)
    (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready (v :: vs) d))
    (hb : d.reserved + A ≤ N) (hc : schedule.hF < ((g).intervalView v).length) :
    let a := (g).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc
    ExactControllerReachable schedule shift hx0 hx1 N z
      (.ready ((g).coarseLeft a :: (g).coarseRight a :: vs) ((d.reserve v A).reject a)) := by
  obtain ⟨n, hn⟩ := hstart
  exact ⟨n + 1 + 1, .snoc (.snoc hn (.dispatchCoarse _ _ _ hb hc)) (.fail _ _ _)⟩

end SqrtDiffusion.Algorithm
