import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPrimitiveImplications
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLitIncl

/-! # Frozen-source exceptional events at actually executed predictor draws -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u
section Definitions
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
local notation "P" => schedParams S h
local notation "hJ" => schedParams_two_le_J S h
local notation "hNv" => schedParams_Nval_pos S h
local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- Gaussian likelihood deviations of actually reached query draws, including
both signs of each antithetic probe. The shared-array retention is tested only
once all its physically evaluated arrays exist. Unused draws do not contribute. -/
def dirKLSourceDensityBad : Set Ω :=
  (⋃ e : DirApproxV3KLEval P, dirApproxV3KLReach P hJ s h score e.1 ∩
    {q | e.1 ≠ .cache ∧ ¬DirKLRetOwn prior P hJ hNv s h score
      (dirKLExactMap prior P hJ hNv s h S.A.cRho le_rfl e) S.L1 1 e q}) ∪
  (dirApproxV3KLReach P hJ s h score (.eulerCov (Fin.last (schedParams S h).J)) ∩
    (dirKLPredRetKL S h prior score s)ᶜ)

/-- Frozen-source randomization: actual Gaussian likelihood deviations,
Gaussian tilt/concentration deviations, and the population-conditioned exact
median deviation. No field-error or false-decision condition appears here. -/
def dirKLSourceRandomization : Set Ω :=
  dirKLPrimitiveDrawsBad prior P hJ hNv s h score (kSide S dirKLPredTheta)
    (knSched S h (dirKLPredTheta/90)) (knSched S h (dirKLPredTheta/90)) S.sched.common.J_pos ∪
  (dirApproxV3KLReach P hJ s h score (.eulerCov (Fin.last (schedParams S h).J)) ∩
    dirKLPrimitiveMedianBad prior P s h score (klSched S h)) ∪
  dirKLSourceDensityBad S h prior score s

/-- Actual frozen-source exception. Raw errors use every physical predictor
call, cache included; individual replicas use complete physically executed arrays.
The corrector's internal evaluations are excluded. -/
def dirKLSourceException (c_rep : ℝ) : Set Ω :=
  dirKLMsStartFail S h prior score s ∪ dirKLSourceRandomization S h prior score s ∪
    dirKLLitRawFail S h prior score s ∪ dirKLLitReplicaFail S h prior score s c_rep

/-- The old all-potential retention failure is a useful probability envelope,
not the definition of the actual source randomization event. -/
theorem dirKLSourceDensityBad_subset : dirKLSourceDensityBad S h prior score s ⊆
    (dirKLPredRetAll S h prior score s)ᶜ := by
  intro q hq hret
  rcases hq with ho | hk
  · obtain ⟨e,hr,he,hn⟩ := mem_iUnion.mp ho
    exact hn (hret.2 e he)
  · exact hk.2 hret.1

theorem dirKLSourceRandomization_not_mem_of_not_exception {c_rep : ℝ} {q : Ω}
    (hq : q ∉ dirKLSourceException S h prior score s c_rep) :
    q ∉ dirKLSourceRandomization S h prior score s := fun h' => hq (Or.inl (Or.inl (Or.inr h')))

theorem dirKLSourceException_start {c_rep : ℝ} {q : Ω}
    (hq : q ∉ dirKLSourceException S h prior score s c_rep) :
    PosteriorExpMoment prior s q.1 (1/32) (16*S.d1) := by
  by_contra hn
  exact hq (Or.inl (Or.inl (Or.inl hn)))
end Definitions

section Measurability
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
include hscore hprior

theorem dirKLSourceDensityBad_measurable : MeasurableSet (dirKLSourceDensityBad S h prior score s) := by
  have hT := measurable_dirKLExactMap prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
    s h (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) S.A.cRho le_rfl
  refine (MeasurableSet.iUnion fun e => ?_).union
    ((dirApproxV3KL_measurableSet_reach score hscore (schedParams S h) (schedParams_two_le_J S h) s h _).inter
      (measurableSet_dirKLPredRetKL S h prior score hscore s hprior).compl)
  refine (dirApproxV3KL_measurableSet_reach score hscore (schedParams S h) (schedParams_two_le_J S h) s h e.1).inter ?_
  by_cases he : e.1 = .cache
  · have eq : {q | e.1 ≠ .cache ∧ ¬DirKLRetOwn prior (schedParams S h) (schedParams_two_le_J S h)
        (schedParams_Nval_pos S h) s h score
        (dirKLExactMap prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h S.A.cRho le_rfl e)
        S.L1 1 e q} = ∅ := by ext q; simp [he]
    rw [eq]; exact MeasurableSet.empty
  · exact (MeasurableSet.const _).inter
      (MeasurableSlots.measurableSet_retOwn prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
        s h score hscore _ (hT e) S.L1 1 e he).compl

theorem dirKLSourceRandomization_measurable : MeasurableSet (dirKLSourceRandomization S h prior score s) :=
  ((dirKLPrimitiveDrawsBad_measurable prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
    s h score _ _ _ hscore S.sched.common.J_pos).union
    ((dirApproxV3KL_measurableSet_reach score hscore (schedParams S h) (schedParams_two_le_J S h) s h _).inter
      (dirKL_measurableSet_klEvent s h score hscore _ _ _ _ _ _))).union
    (dirKLSourceDensityBad_measurable S h prior score hscore s hprior)

theorem dirKLSourceException_measurable (hh : 0≤h) (c_rep : ℝ) :
    MeasurableSet (dirKLSourceException S h prior score s c_rep) :=
  (((measurableSet_dirKLMsStartFail S h prior score hscore s).union
    (dirKLSourceRandomization_measurable S h prior score hscore s hprior)).union
    (measurableSet_dirKLLitRawFail S h prior score hscore s)).union
    (measurableSet_dirKLLitReplicaFail S h prior score hscore s hh c_rep)
end Measurability
section Probability
variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF≤h) (hhi : h≤S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (hκ : S.X.κ≤1/64) (hκmix : S.X.κmix≤1)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ≤Channel.outputLaw prior s)

include G hlo hhi hκ hκmix hprior hscore hmu

/-- The direct randomization bound: each primitive draw and the jointly exposed
exact-median event is integrated before imposing reach. The old all-potential
density event is used only to bound a larger measurable envelope. -/
theorem dirKLSourceRandomization_measure_le (umax εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLSourceRandomization S h prior score s) ≤
      dirKLMsRandBound S h μ := by
  have gd := dirKLPred_guards G hlo hhi
  have hh : 0≤h := (S.sched.hF_pos.trans_le hlo).le
  have h3 := S.three_h_le_log_two hlo hhi
  have hd : (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLSourceDensityBad S h prior score s) ≤
      dirKLPredRandBound S h μ :=
    (measure_mono (dirKLSourceDensityBad_subset S h prior score s)).trans
      (dirKLPred_retAll_compl_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu)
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
  change (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLSourceRandomization S h prior score s) ≤ _ at hmain
  refine hmain.trans ?_
  unfold dirKLMsRandBound
  apply le_trans (le_of_eq ?_) (le_self_add : _ ≤ _ + μ univ *
    ((∑ σ, dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ) +
      ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))))
  ring
end Probability

section SourceTransport
variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF≤h) (hhi : h≤S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
local notation "Ωc" => EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι
include G hlo hhi

/-- Actual primitive randomization replaces the unnecessary old flag union in
first-score-failure transport. All population premises are derived before the
current draw from the genuine retained prefix. -/
theorem dirKLSource_retained_of_rawGoodBefore {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst)
    {σ : DirApproxV3KLSlot (schedParams S h)} {q : Ωc}
    (hr : q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ)
    (hstart : q ∉ dirKLMsStartFail S h prior score s)
    (hrand : q ∉ dirKLSourceRandomization S h prior score s)
    (hraw : ∀ τ < σ, ∀ e : DirApproxV3KLEval (schedParams S h), e.1 = τ →
      q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ →
      ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
        (dirApproxV3KLEvalTime (schedParams S h).a
          (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
        (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ ≤
        S.X.cCov * Real.sqrt (S.prec h) * S.tol h)
    (hrep : (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ →
      q ∉ dirKLLitReplicaAddr S h prior score s c_rep) :
    q ∈ dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) σ ∩
      dirKLGoodLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta)
        (klSched S h) σ ∩
      dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) σ := by
  have h0 : 1 / 10 ^ 6 ≤ dirKLPredTheta := by unfold dirKLPredTheta; norm_num
  have h1 : dirKLPredTheta ≤ 1 / 330 := by unfold dirKLPredTheta; norm_num
  have Gd := dirKLPred_guards G hlo hhi
  have ha : 0 < (schedParams S h).a := S.prec_pos h
  have I := incl_sched G hlo hhi h0 h1 prior s score
  have weak (u : DirApproxV3KLSlot (schedParams S h))
      (hr : q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score u)
      (hf : q ∈ dirKLFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score (S.Ec h)
        (dirKLSide prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (S.Ec h)) u) :
      q ∈ dirKLSourceRandomization S h prior score s :=
    Or.inl (Or.inl (mem_iUnion.mpr ⟨u,hr,dirKLPrimitive_momFlag_subset prior (schedParams S h)
      (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score (kSide S dirKLPredTheta)
      (knSched S h (dirKLPredTheta/90)) (knSched S h (dirKLPredTheta/90)) (S.Ec h)
      Gd.hGs Gd.hGf (S.sched.hF_pos.trans_le hlo).le (S.three_h_le_log_two hlo hhi) u hf⟩))
  have strong (u : DirApproxV3KLSlot (schedParams S h))
      (hr : q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score u)
      (hf : q ∈ dirKLAsmFlag prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
        s h score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta/90)) (knSched S h (dirKLPredTheta/90))
        (S.Ec h) (klSched S h) u) : q ∈ dirKLSourceRandomization S h prior score s :=
    Or.inl (dirKLPrimitive_asmFlag_subset prior (schedParams S h) (schedParams_two_le_J S h)
      (schedParams_Nval_pos S h) s h score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta/90))
      (knSched S h (dirKLPredTheta/90)) (S.Ec h) Gd.hGs Gd.hGf (S.sched.hF_pos.trans_le hlo).le
      (S.three_h_le_log_two hlo hhi) (klSched S h) Gd.hkl.hκ Gd.hkl.hK0 Gd.hkl.h3κ
      (by have := schedParams_two_le_J S h; omega) u ⟨hr,hf⟩)
  have hthr : ∀ e : DirApproxV3KLEval (schedParams S h),
      S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ dirApproxV3KLEvalThreshold (schedParams S h)
        (dirKLAsmThresholds (schedParams S h) (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
          (knSched S h (dirKLPredTheta / 90)) (S.Ec h)) e := by
    intro e
    exact dirApproxV3KLEvalThreshold_ge (schedParams S h)
      (dirKLAsmThresholds (schedParams S h) (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
        (knSched S h (dirKLPredTheta / 90)) (S.Ec h))
      (θmin := S.X.cCov * Real.sqrt (S.prec h) * S.tol h) Gd.hEc le_rfl le_rfl le_rfl e
  have locAnc : ∀ u : DirApproxV3KLSlot (schedParams S h),
      q ∈ dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) u →
      q ∈ dirKLGoodLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta)
        (klSched S h) u ∧
      q ∈ dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) u := by
    intro u hRu
    cases u with
    | cache => exact ⟨mem_univ _, mem_univ _⟩
    | startCov =>
      have hst : q ∈ dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score
          (kSide S dirKLPredTheta) (klSched S h) .startCov := by
        simpa [dirKLMsStartFail] using hstart
      exact ⟨hst, I.startAnc q hRu⟩
    | eulerCov l => exact I.euler l q hRu
    | node kk i j => exact ⟨mem_univ _, I.node kk i j q hRu⟩
    | auxCov kk pt => exact I.aux kk pt q hRu
    | validation i j => exact ⟨mem_univ _, I.val i j q hRu⟩
  have key : ∀ σ' : DirApproxV3KLSlot (schedParams S h),
      q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ' →
      (∀ τ < σ', ∀ e : DirApproxV3KLEval (schedParams S h), e.1 = τ →
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ →
        ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ ≤
          S.X.cCov * Real.sqrt (S.prec h) * S.tol h) →
      ((.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ' →
        q ∉ dirKLLitReplicaAddr S h prior score s c_rep) →
      q ∈ dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) σ' := by
    intro σ'
    induction σ' using WellFoundedLT.induction with
    | _ σ' ih =>
      intro hr' hraw' hrep'
      refine ⟨hr', fun u hu => ?_⟩
      have hru : q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score u :=
        dirApproxV3KLReach_mono u σ' hu hr'
      have hRu := ih u hu hru (fun τ hτ => hraw' τ (hτ.trans hu)) (fun hl => hrep' (hl.trans hu))
      obtain ⟨hGL, hAn⟩ := locAnc u hRu
      have hS : q ∈ dirKLAsmScore prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
          score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90))
          (S.Ec h) (klSched S h) u := by
        refine dirKLAsmScore_of_evalBounds prior (schedParams S h) (schedParams_two_le_J S h)
          (schedParams_Nval_pos S h) s h score _ _ _ _ _ ha u q (fun e he => ?_) (fun hl => ?_)
        · exact (hraw' u hu e he hru).trans (hthr e)
        · have hlt : (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ' := by
            rw [← hl]; exact hu
          exact dirKLLit_median_le_of_not_replicaAddr hc (hrep' hlt) (hl ▸ hru)
      have hLoc : q ∈ dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score
          (kSide S dirKLPredTheta) (klSched S h) u := by
        cases u with
        | eulerCov l =>
          by_cases hl : l = Fin.last (schedParams S h).J
          · subst hl
            refine ⟨hGL, fun _ => ?_⟩
            by_cases hconc : q ∈ dirKLConclSet prior (schedParams S h) (schedParams_two_le_J S h) s h score (S.Ec h)
                (.eulerCov (Fin.last (schedParams S h).J))
            · exact I.last q hRu hconc
            · exfalso
              apply hrand
              have hside : q ∈ dirKLSide prior (schedParams S h) (schedParams_two_le_J S h) s h score
                  (kSide S dirKLPredTheta) (S.Ec h) (.eulerCov (Fin.last (schedParams S h).J)) := ⟨hGL, hAn, hS.1⟩
              exact weak _ hru ⟨⟨hr' _ hu,hside⟩,hconc⟩
          · exact ⟨hGL, fun h' => absurd h' hl⟩
        | cache => exact hGL
        | startCov => exact hGL
        | node _ _ _ => exact hGL
        | auxCov _ _ => exact hGL
        | validation _ _ => exact hGL
      have hSide : q ∈ dirKLAsmSide prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
          score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90))
          (S.Ec h) (klSched S h) u := ⟨⟨hLoc, hAn⟩, hS⟩
      refine ⟨hSide, fun hb => hrand ?_⟩
      exact strong u hru ⟨hSide,hb⟩
  have hRet := key σ hr hraw hrep
  exact ⟨⟨hRet, (locAnc σ hRet).1⟩, (locAnc σ hRet).2⟩

/-- Source-score failures are transported using actual primitive deviations;
`RetAll` is only an arbitrary analytic restriction for the subsequent bound. -/
theorem dirKLSource_subset_union {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) (RetAll : Set Ωc) :
    dirKLLitAddrFail S h prior score s (S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ∪
        dirKLLitReplicaAddr S h prior score s c_rep ⊆
      dirKLMsStartFail S h prior score s ∪ dirKLSourceRandomization S h prior score s ∪ RetAllᶜ ∪
      (⋃ e : DirApproxV3KLEval (schedParams S h),
        dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) RetAll e ∩
        {q | dirApproxV3KLEvalThreshold (schedParams S h)
            (DirApproxV3KLThresholds.uniform (S.X.cCov * Real.sqrt (S.prec h) * S.tol h)) e <
          ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
            (dirApproxV3KLEvalTime (schedParams S h).a
              (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
            (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖}) ∪
      (dirKLLitReplicaAddr S h prior score s c_rep ∩
        dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) (.eulerCov (Fin.last (schedParams S h).J))) := by
  intro q hq
  by_cases hs0 : q ∈ dirKLMsStartFail S h prior score s
  · exact Or.inl (Or.inl (Or.inl (Or.inl hs0)))
  by_cases hd0 : q ∈ dirKLSourceRandomization S h prior score s
  · exact Or.inl (Or.inl (Or.inl (Or.inr hd0)))
  by_cases hR0 : q ∈ RetAll
  swap
  · exact Or.inl (Or.inl (Or.inr hR0))
  set θ := S.X.cCov * Real.sqrt (S.prec h) * S.tol h with hθdef
  -- the last Euler slot, retained, from a replica failure and no raw failure before it
  have hrepCase : q ∈ dirKLLitReplicaAddr S h prior score s c_rep →
      (∀ τ < (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)),
        ∀ e : DirApproxV3KLEval (schedParams S h), e.1 = τ →
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ →
        ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ ≤
          θ) →
      q ∈ dirKLLitReplicaAddr S h prior score s c_rep ∩
        dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) (.eulerCov (Fin.last (schedParams S h).J)) := by
    intro hrep hraw
    exact ⟨hrep, (dirKLSource_retained_of_rawGoodBefore G hlo hhi prior score s hc hrep.1 hs0 hd0 hraw
      (fun hl => absurd hl (lt_irrefl _))).1.1⟩
  by_cases hF : q ∈ dirKLLitAddrFail S h prior score s θ
  · -- a minimal slot with a failing reached evaluation
    have hne : {τ : DirApproxV3KLSlot (schedParams S h) | ∃ e : DirApproxV3KLEval (schedParams S h), e.1 = τ ∧
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ ∧
        θ < ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖}.Nonempty := by
      obtain ⟨e, he, hlt⟩ := (mem_dirKLLitAddrFail_iff θ q).1 hF
      exact ⟨e.1, e, rfl, he, hlt⟩
    obtain ⟨σ0, ⟨e0, he0, hr0, hlt0⟩, hmin⟩ := (Set.toFinite _).exists_minimal hne
    have hrawMin : ∀ τ < σ0, ∀ e : DirApproxV3KLEval (schedParams S h), e.1 = τ →
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ →
        ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ ≤
          θ := by
      intro τ hτ e he hre
      by_contra hn
      exact absurd (hmin ⟨e, he, hre, not_le.1 hn⟩ hτ.le) (not_le.2 hτ)
    by_cases hcase : (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ0 ∧
        q ∈ dirKLLitReplicaAddr S h prior score s c_rep
    · exact Or.inr (hrepCase hcase.2 (fun τ hτ => hrawMin τ (hτ.trans hcase.1)))
    · have hrep : (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ0 →
          q ∉ dirKLLitReplicaAddr S h prior score s c_rep := fun hl hm => hcase ⟨hl, hm⟩
      obtain ⟨⟨hRet, hGL⟩, hAn⟩ := dirKLSource_retained_of_rawGoodBefore G hlo hhi prior score s hc hr0 hs0 hd0
        hrawMin hrep
      refine Or.inl (Or.inr (mem_iUnion.mpr ⟨e0, ⟨⟨⟨?_, ?_⟩, ?_⟩, hR0⟩, ?_⟩))
      · rw [he0]; exact hRet
      · rw [he0]; exact hGL
      · rw [he0]; exact hAn
      · rw [dirApproxV3KLEvalThreshold_uniform]; exact hlt0
  · -- no raw failure: the replica failure of the last Euler slot
    have hrep : q ∈ dirKLLitReplicaAddr S h prior score s c_rep := by
      rcases hq with hq | hq
      · exact absurd hq hF
      · exact hq
    refine Or.inr (hrepCase hrep ?_)
    intro τ _ e he hre
    by_contra hn
    exact hF ((mem_dirKLLitAddrFail_iff θ q).2 ⟨e, he ▸ hre, not_le.1 hn⟩)

end SourceTransport

section SourceGood
variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF≤h) (hhi : h≤S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
local notation "P" => schedParams S h
local notation "hJ" => schedParams_two_le_J S h
local notation "hNv" => schedParams_Nval_pos S h
local notation "k" => kSide S dirKLPredTheta
local notation "kn" => knSched S h (dirKLPredTheta/90)
local notation "kl" => klSched S h
local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι
include G hlo hhi

/-- The actual raw and per-replica bounds imply every internal slot score
condition when that slot is reached. No unused shared-node draw is consumed. -/
theorem dirKLSource_score_of_not_exception {c_rep : ℝ} (hc : c_rep≤dirKLRepConst) {q : Ω}
    (hq : q ∉ dirKLSourceException S h prior score s c_rep) (σ : DirApproxV3KLSlot (schedParams S h))
    (hr : q ∈ dirApproxV3KLReach P hJ s h score σ) :
    q ∈ dirKLAsmScore prior P hJ hNv s h score k kn kn (S.Ec h) kl σ := by
  have gd := dirKLPred_guards G hlo hhi
  refine dirKLAsmScore_of_evalBounds prior P hJ hNv s h score k kn kn (S.Ec h) kl (S.prec_pos h) σ q
    (fun e he => ?_) (fun hl => ?_)
  · have hb : ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
        (dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime P hJ hNv s h) e)
        (dirKLAsmEvalQuery P hJ hNv s h score e q)‖ ≤ S.X.cCov*Real.sqrt (S.prec h)*S.tol h := by
      by_contra hn
      apply hq
      refine Or.inl (Or.inr ?_)
      rw [dirKLLitRawFail_eq_iUnion (S.prec_pos h)]
      exact mem_iUnion.mpr ⟨e,he ▸ hr,not_le.mp hn⟩
    exact hb.trans (dirApproxV3KLEvalThreshold_ge P (dirKLAsmThresholds P k kn kn (S.Ec h))
      gd.hEc le_rfl le_rfl le_rfl e)
  · exact dirKLLit_median_le_of_not_replicaFail hc (fun hp => hq (Or.inr hp)) (hl ▸ hr)

/-- Internal first-failure lemma. The only extra premise is the last Euler
population conclusion, to be DERIVED from accepted tests or exact-comparison
moments in the public consumers below. -/
theorem dirKLSource_good_of_conclusion {c_rep : ℝ} (hc : c_rep≤dirKLRepConst) {q : Ω}
    (hq : q ∉ dirKLSourceException S h prior score s c_rep)
    (hconc : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kn (S.Ec h) kl
        (.eulerCov (Fin.last (schedParams S h).J)) →
      q ∈ dirKLConclSet prior P hJ s h score (S.Ec h) (.eulerCov (Fin.last (schedParams S h).J))) :
    q ∈ dirKLPredGood S h prior score s := by
  have gd := dirKLPred_guards G hlo hhi
  have h0 : 1/10^6 ≤ dirKLPredTheta := by norm_num [dirKLPredTheta]
  have h1 : dirKLPredTheta ≤ 1/330 := by norm_num [dirKLPredTheta]
  have I := incl_sched G hlo hhi h0 h1 prior s score
  by_contra hn
  obtain ⟨σ,hret,hbad⟩ := asm_not_good (fun u t hut => dirApproxV3KLReach_mono u t hut) hn
  have hLA : q ∈ dirKLGoodLoc prior P hJ s h score k kl σ ∧ q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kn σ := by
    cases σ with
    | cache => exact ⟨mem_univ _,mem_univ _⟩
    | startCov => exact ⟨dirKLSourceException_start S h prior score s hq,I.startAnc q hret⟩
    | eulerCov l => exact I.euler l q hret
    | auxCov kk p => exact I.aux kk p q hret
    | node kk i j => exact ⟨mem_univ _,I.node kk i j q hret⟩
    | validation i j => exact ⟨mem_univ _,I.val i j q hret⟩
  have hL : q ∈ dirKLAsmLoc prior P hJ s h score k kl σ := by
    cases σ with
    | eulerCov l =>
      refine ⟨hLA.1,fun hl => ?_⟩
      subst hl
      exact I.last q hret (hconc hret)
    | cache => exact hLA.1
    | startCov => exact hLA.1
    | node kk i j => exact hLA.1
    | auxCov kk p => exact hLA.1
    | validation i j => exact hLA.1
  have hS := dirKLSource_score_of_not_exception G hlo hhi prior score s hc hq σ hret.1
  have hs : q ∈ dirKLAsmSide prior P hJ hNv s h score k kn kn (S.Ec h) kl σ := ⟨⟨hL,hLA.2⟩,hS⟩
  have hb := hbad.resolve_left (fun hh => hh hs)
  have hp := dirKLPrimitive_asmFlag_subset prior P hJ hNv s h score k kn kn (S.Ec h) gd.hGs gd.hGf
    (S.sched.hF_pos.trans_le hlo).le (S.three_h_le_log_two hlo hhi) kl gd.hkl.hκ gd.hkl.hK0 gd.hkl.h3κ
    (by have := schedParams_two_le_J S h; omega) σ ⟨hret.1,hs,hb⟩
  exact hq (Or.inl (Or.inl (Or.inr (Or.inl hp))))

/-- Source-faithful accepted-history soundness supplier: accepted moment tests
supply the last Euler population conclusion; only actual primitive bad draws
are excluded. This does not infer absence of the historical broad flag event. -/
theorem dirKLSource_good_of_accepted {c_rep : ℝ} (hc : c_rep≤dirKLRepConst) {q : Ω}
    (hq : q ∉ dirKLSourceException S h prior score s c_rep)
    (hacc : q ∈ dirKLAcc P hJ s h score) : q ∈ dirKLPredGood S h prior score s := by
  have gd := dirKLPred_guards G hlo hhi
  have h0 : 1/10^6 ≤ dirKLPredTheta := by norm_num [dirKLPredTheta]
  have h1 : dirKLPredTheta ≤ 1/330 := by norm_num [dirKLPredTheta]
  have I := incl_sched G hlo hhi h0 h1 prior s score
  refine dirKLSource_good_of_conclusion G hlo hhi prior score s hc hq ?_
  intro hr
  have hla := I.euler (Fin.last (schedParams S h).J) q hr
  have hs := dirKLSource_score_of_not_exception G hlo hhi prior score s hc hq _ hr.1
  by_contra hn
  have hf : q ∈ dirKLFlag prior P hJ s h score (S.Ec h) (dirKLSide prior P hJ s h score k (S.Ec h))
      (.eulerCov (Fin.last (schedParams S h).J)) := ⟨⟨hacc _,hla.1,hla.2,hs.1⟩,hn⟩
  have hp := dirKLPrimitive_momFlag_subset prior P hJ hNv s h score k kn kn (S.Ec h) gd.hGs gd.hGf
    (S.sched.hF_pos.trans_le hlo).le (S.three_h_le_log_two hlo hhi) _ hf
  exact hq (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨_,hr.1,hp⟩))))))
end SourceGood
end SqrtDiffusion.Algorithm.DirectApprox
