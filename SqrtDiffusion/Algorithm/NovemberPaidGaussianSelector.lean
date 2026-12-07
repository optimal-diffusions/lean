import SqrtDiffusion.Algorithm.NovemberGridGaussianSelector
import SqrtDiffusion.Algorithm.Execution.BoundedScoreExecution

/-! Literal one-cache Gaussian selector. The already paid normalized cache is
returned beside the level, not evaluated again by the predictor. A forced
finest row charges the one cache but no covariance probe. -/
noncomputable section
open SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open ScoreProgram

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def paidProbeSq (s a : ℝ) (z cache g : E) : ScoreProgram ι ℝ :=
  let b := Real.sqrt (1+a)
  (normalizedAsk ⟨s + Real.log b, b⁻¹ • (z + a • cache + Real.sqrt a • g)⟩).map
    (fun v => ‖b⁻¹ • v - cache‖^2)

theorem paidProbeSq_exact (s a : ℝ) (z cache g : E) :
    ExactCalls 1 (paidProbeSq s a z cache g) :=
  (normalizedAsk_exactCalls _).map _

theorem paidProbeSq_run (s a : ℝ) (z cache g : E) (score : ℝ → E → E) :
    (ScoreProgram.run score (paidProbeSq s a z cache g)).1 =
    ‖probe (Function.uncurry (Oracle.normalizedField score)) s a z cache g - cache‖^2 := by
  rw [paidProbeSq,run_map,run_normalizedAsk]
  rfl

def paidProbeSum (s a : ℝ) (z cache : E) : List E → ScoreProgram ι ℝ
  | [] => .done 0
  | g :: gs => (paidProbeSq s a z cache g).bind
      (fun h => (paidProbeSum s a z cache gs).map (fun total => h + total))

theorem paidProbeSum_exact (s a : ℝ) (z cache : E) (gs : List E) :
    ExactCalls gs.length (paidProbeSum s a z cache gs) := by
  induction gs with
  | nil => exact ExactCalls.done _
  | cons g gs ih =>
    simpa [paidProbeSum,Nat.add_comm] using
      (paidProbeSq_exact s a z cache g).bind
        (fun h => (paidProbeSum s a z cache gs).map (fun total => h+total))
        (fun h => ih.map (fun total => h+total))

theorem paidProbeSum_run (s a : ℝ) (z cache : E) (gs : List E) (score : ℝ → E → E) :
    (ScoreProgram.run score (paidProbeSum s a z cache gs)).1 =
    (gs.map (fun g => ‖probe (Function.uncurry (Oracle.normalizedField score)) s a z cache g - cache‖^2)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [paidProbeSum,run_bind,run_map,paidProbeSq_run,ih,List.map_cons,List.sum_cons]

def paidSelectorAt {N J i q : ℕ} (hi : i < N) (hf σa σh s : ℝ)
    (z : E) (g : Fin q → E) : ScoreProgram ι (Level J × E) :=
  (normalizedAsk ⟨s,z⟩).bind fun cache =>
    if capacity J i hi = 0 then .done (0,cache) else
      let a := σa * step hf (capacity J i hi)
      (paidProbeSum s a z cache (List.ofFn g)).map fun ss =>
        let F := Real.sqrt (ss / ((q : ℝ)*a))
        (⟨chooseLevel J i hi hf σh F, Nat.lt_succ_of_le (chooseLevel_valid hi hf σh F).1.1⟩,cache)

theorem paidSelectorAt_run {N J i q : ℕ} (hi : i < N) (hf σa σh s : ℝ)
    (z : E) (g : Fin q → E) (score : ℝ → E → E) :
    (ScoreProgram.run score (paidSelectorAt (J:=J) hi hf σa σh s z g)).1 =
      (selectAt (J:=J) hi hf σa σh s (Function.uncurry (Oracle.normalizedField score)) z g,
        Oracle.normalizedField score s z) := by
  rw [paidSelectorAt,run_bind,run_normalizedAsk]
  by_cases h : capacity J i hi = 0
  · simp [h,selectAt,ScoreProgram.run,Oracle.ScoreEvaluation.evaluate_eq]
  · simp [h,selectAt,estimate,run_map,paidProbeSum_run,Oracle.ScoreEvaluation.evaluate_eq,
      List.map_ofFn,List.sum_ofFn]

theorem paidSelectorAt_exactCalls {N J i q : ℕ} (hi : i < N) (hf σa σh s : ℝ)
    (z : E) (g : Fin q → E) :
    ExactCalls (if capacity J i hi = 0 then 1 else 1+q)
      (paidSelectorAt (J:=J) hi hf σa σh s z g) := by
  by_cases h : capacity J i hi = 0
  · simp only [ite_eq_left h, paidSelectorAt]
    simpa using (normalizedAsk_exactCalls (ι:=ι) ⟨s,z⟩).bind
      (fun c => ScoreProgram.done ((0 : Level J),c)) (fun c => ExactCalls.done ((0 : Level J),c))
  · simp only [h, paidSelectorAt]
    apply ExactCalls.bind (normalizedAsk_exactCalls _)
    intro cache
    apply ExactCalls.map
    simpa using paidProbeSum_exact s (σa * step hf (capacity J i hi)) z cache (List.ofFn g)

theorem paidSelectorAt_replies_length_le {N J i q : ℕ} (hi : i < N) (hf σa σh s : ℝ)
    (z : E) (g : Fin q → E) (v : Level J × E) (trace : List (ScoreEvent ι))
    (h : Replies (paidSelectorAt (J:=J) hi hf σa σh s z g) v trace) :
    trace.length ≤ 1+q := by
  rw [(paidSelectorAt_exactCalls hi hf σa σh s z g).replies_length h]
  split <;> omega

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
