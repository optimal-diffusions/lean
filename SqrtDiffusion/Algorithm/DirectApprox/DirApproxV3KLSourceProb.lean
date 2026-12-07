import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSourceEvents

/-! # Probability of the literal frozen-source first exception

All larger events in this proof are probability envelopes only. Actual source
randomization remains the reached-only primitive union, and no source-good
history is asserted to satisfy all-potential retention.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u
section Probability
variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF≤h) (hhi : h≤S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (hκ : S.X.κ≤1/64) (hκmix : S.X.κmix≤1)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ≤Channel.outputLaw prior s)
include G hlo hhi hκ hκmix hprior hscore hmu

/-- Direct primitive union plus the all-potential Gaussian density failure,
counted only once. This is an analytic envelope, not a source event identity. -/
theorem dirKLSourceEnvelope_measure_le (umax εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLSourceRandomization S h prior score s ∪ (dirKLPredRetAll S h prior score s)ᶜ) ≤
      dirKLMsRandBound S h μ := by
  have gd := dirKLPred_guards G hlo hhi
  have hh : 0≤h := (S.sched.hF_pos.trans_le hlo).le
  have h3 := S.three_h_le_log_two hlo hhi
  have hd := dirKLPred_retAll_compl_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu
  have hm := dirKL_klEvent_measure_le (prior:=prior) (P:=schedParams S h) s h score hscore hh h3
    (klSched S h).c0 (klSched S h).C0 (klSched S h).rate (klSched S h).D (klSched S h).L (klSched S h).δ
    (S.prec_pos h) gd.hkl.hc0 gd.hkl.hD gd.hkl.hrate gd.hkl.hK0' gd.hkl.hL gd.hkl.hLD gd.hkl.hδ gd.hkl.hB μ
  have hms := (measure_mono (inter_subset_right :
      dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score (.eulerCov (Fin.last (schedParams S h).J)) ∩
      dirKLPrimitiveMedianBad prior (schedParams S h) s h score (klSched S h) ⊆
      dirKLPrimitiveMedianBad prior (schedParams S h) s h score (klSched S h))).trans hm
  have hdraw := dirKLPrimitiveDrawsBad_measure_le prior (schedParams S h) (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) s h score (kSide S dirKLPredTheta)
    (knSched S h (dirKLPredTheta/90)) (knSched S h (dirKLPredTheta/90)) gd.hGs gd.hGf gd.hGn gd.hGv hscore μ
  have heq : (∑ σ, dirKLPrimitiveSlotBudget (schedParams S h) (kSide S dirKLPredTheta)
      (knSched S h (dirKLPredTheta/90)) (knSched S h (dirKLPredTheta/90)) σ) =
      (∑ σ, dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ) +
      dirKLNodeBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta/90)) +
      dirKLValBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta/90)) := by
    have hp : ∀ σ : DirApproxV3KLSlot (schedParams S h),
        dirKLPrimitiveSlotBudget (schedParams S h) (kSide S dirKLPredTheta)
          (knSched S h (dirKLPredTheta/90)) (knSched S h (dirKLPredTheta/90)) σ =
        dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ +
        (match σ with | .node _ _ _ => ENNReal.ofReal (knSched S h (dirKLPredTheta/90)).κp ^ (-(knSched S h (dirKLPredTheta/90)).p) | _ => 0) +
        (match σ with | .validation _ _ => ENNReal.ofReal (knSched S h (dirKLPredTheta/90)).κp ^ (-(knSched S h (dirKLPredTheta/90)).p) | _ => 0) := by
      intro σ
      cases σ <;> simp [dirKLPrimitiveSlotBudget]
    simp only [hp, Finset.sum_add_distrib, dirKLNodeBudgetSum, dirKLValBudgetSum]
    congr 2
    · apply Finset.sum_congr rfl
      intro σ hσ
      cases σ <;> rfl
    · funext σ
      cases σ <;> rfl
  rw [heq] at hdraw
  have hmain := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hdraw hms)) hd)
  have hsub : dirKLSourceRandomization S h prior score s ∪ (dirKLPredRetAll S h prior score s)ᶜ ⊆
      (dirKLPrimitiveDrawsBad prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
        s h score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta/90)) (knSched S h (dirKLPredTheta/90))
        S.sched.common.J_pos ∪
       (dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score
          (.eulerCov (Fin.last (schedParams S h).J)) ∩
        dirKLPrimitiveMedianBad prior (schedParams S h) s h score (klSched S h))) ∪
        (dirKLPredRetAll S h prior score s)ᶜ := by
    intro q hq
    rcases hq with (hd | hd) | hd
    · exact Or.inl hd
    · exact Or.inr (dirKLSourceDensityBad_subset S h prior score s hd)
    · exact Or.inr hd
  refine (measure_mono hsub).trans (hmain.trans ?_)
  unfold dirKLMsRandBound
  apply le_trans (le_of_eq ?_) (le_self_add : _ ≤ _ + μ univ *
    ((∑ σ, dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ) +
      ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))))
  ring

variable (c_rep : ℝ) (hrep : 0<c_rep) (hc : c_rep≤dirKLRepConst)
include hrep hc

/-- Local frozen-source exception bound for every finite restricted starting
measure. Population-premise restrictions are imposed before drawing Gaussian
arrays; all score failures refer to physically executed calls or full replicas. -/
theorem dirKLSource_exception_le_rep (umax εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax)
    (hs : s≤-Real.log S.data.delta/2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) S.data.delta prior.support≤S.data.dstar) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLSourceException S h prior score s c_rep) ≤
      ENNReal.ofReal (Real.exp (-S.L1)) + dirKLLitScoreBoundRep S h εsc c_rep + dirKLMsRandBound S h μ := by
  have ha := S.prec_pos h
  have hA := dirKLGood_startLoc_failure_le prior (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta)
    (klSched S h) μ hmu (δ:=S.data.delta) (dstar:=S.data.dstar) (p:=S.L1) S.data.delta_pos hs hd S.L1_pos.le rfl rfl
  have hFF := dirKLLit_firstFailure_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu
  have hRep := dirKLLit_replica_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu c_rep hrep hc umax εsc hass hu
  have hE := dirKLSourceEnvelope_measure_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu
  have hU := dirKLSource_subset_union G hlo hhi prior score s hc (dirKLPredRetAll S h prior score s)
  let FF : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
    ⋃ e : DirApproxV3KLEval (schedParams S h),
      dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) (dirKLPredRetAll S h prior score s) e ∩
      {q | dirApproxV3KLEvalThreshold (schedParams S h)
          (DirApproxV3KLThresholds.uniform (S.X.cCov * Real.sqrt (S.prec h) * S.tol h)) e <
        ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖}
  let T7 : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
    dirKLLitReplicaAddr S h prior score s c_rep ∩
      dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) (.eulerCov (Fin.last (schedParams S h).J)) ∩ dirKLPredRetAll S h prior score s

  have hsub : dirKLSourceException S h prior score s c_rep ⊆
      ((dirKLMsStartFail S h prior score s ∪ FF) ∪ T7) ∪
        (dirKLSourceRandomization S h prior score s ∪ (dirKLPredRetAll S h prior score s)ᶜ) := by
    intro q hq
    have key (hf : q ∈ dirKLLitAddrFail S h prior score s (S.X.cCov*Real.sqrt (S.prec h)*S.tol h) ∪
        dirKLLitReplicaAddr S h prior score s c_rep) :
        q ∈ ((dirKLMsStartFail S h prior score s ∪ FF) ∪ T7) ∪
        (dirKLSourceRandomization S h prior score s ∪ (dirKLPredRetAll S h prior score s)ᶜ) := by
      rcases hU hf with (((h1 | h1) | h1) | h1) | h1
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl (Or.inl (Or.inr h1))
      · by_cases hr : q ∈ dirKLPredRetAll S h prior score s
        · exact Or.inl (Or.inr ⟨h1,hr⟩)
        · exact Or.inr (Or.inr hr)
    rcases hq with ((h1 | h1) | h1) | h1
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inr (Or.inl h1)
    · rw [dirKLLitRawFail_eq_iUnion ha] at h1
      exact key (Or.inl h1)
    · rw [dirKLLitReplicaFail_eq_addr] at h1
      exact key (Or.inr h1)
  have hsum := (measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hA hFF)) hRep)) hE))
  refine hsum.trans (le_of_eq ?_)
  unfold dirKLLitScoreBoundRep
  ring
omit hrep hc

/-- The absolute-replica specialization of the literal source bound. -/
theorem dirKLSource_exception_le (umax εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax)
    (hs : s≤-Real.log S.data.delta/2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) S.data.delta prior.support≤S.data.dstar) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLSourceException S h prior score s dirKLRepConst) ≤
      ENNReal.ofReal (Real.exp (-S.L1)) + dirKLLitScoreBound S h εsc + dirKLMsRandBound S h μ :=
  dirKLSource_exception_le_rep G hlo hhi hκ hκmix prior hprior score hscore s μ hmu
    dirKLRepConst dirKLRepConst_pos le_rfl umax εsc hass hu hs hd
end Probability
end SqrtDiffusion.Algorithm.DirectApprox
