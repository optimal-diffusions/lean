import SqrtDiffusion.CurrentUpper.RetainedSurvival
import SqrtDiffusion.CurrentUpper.GoodPrefixMeasure

/-! The auxiliary mass discarded by good-prefix comparison equals the
probability of the single Borel bad-history event, for any starting law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

theorem retainedSurvival_mass (mu : Measure X) [IsProbabilityMeasure mu]
    (D : Kernel X U) [IsMarkovKernel D] (K : Kernel (X×U) X) [IsMarkovKernel K]
    {good : Set (X×U)} (hg : MeasurableSet good) (pad : U×X) (n : ℕ) :
    (∫ h,goodDecisionValue (retainedDecision D) (retainedCompletion K)
      (retainedGoodDecision_measurable hg) n UnitTest.one h ∂mu.map (retainedStart pad))=
      ((mu.map (retainedStart pad)).bind
        ((decisionKernel (retainedDecision D) (retainedCompletion K))^n : Kernel (RetainedHistory X U) (RetainedHistory X U))).real
          {h | RetainedAllGood good h} := by
  let startLaw:=mu.map (retainedStart pad)
  let T:=(decisionKernel (retainedDecision D) (retainedCompletion K))^n
  let f:=retainedGoodTest hg
  let g:=goodDecisionValue (retainedDecision D) (retainedCompletion K) (retainedGoodDecision_measurable hg) n UnitTest.one
  let fval:=decisionValue (retainedDecision D) (retainedCompletion K) n f
  have : IsProbabilityMeasure startLaw:=
    (Measure.isProbabilityMeasure_map_iff (measurable_retainedStart pad).aemeasurable).mpr inferInstance
  have hrow (h : RetainedHistory X U) : (T h).real {h | RetainedAllGood good h}=fval h:=by
    have H:=integral_decisionKernel_pow (retainedDecision D) (retainedCompletion K) n f h
    simpa only [T,fval,f,retainedGoodTest,UnitTest.value,integral_indicator (retainedAllGood_measurable hg),setIntegral_const,smul_eq_mul,mul_one] using H
  change (∫ h,g h ∂startLaw)=(startLaw.bind T).real {h | RetainedAllGood good h}
  rw [measureReal_comp startLaw T _ (retainedAllGood_measurable hg)]
  simp_rw [hrow]
  rw [integral_map (measurable_retainedStart pad).aemeasurable g.measurable.aestronglyMeasurable,
    integral_map (measurable_retainedStart pad).aemeasurable fval.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall fun x => by
    have H:=retainedSurvival_value D K hg n (retainedStart pad x) (retainedStart_consistent pad x)
    rw [indicator_of_mem (retainedAllGood_start good pad x)] at H
    exact H.symm

theorem retainedBad_mass (mu : Measure X) [IsProbabilityMeasure mu]
    (D : Kernel X U) [IsMarkovKernel D] (K : Kernel (X×U) X) [IsMarkovKernel K]
    {good : Set (X×U)} (hg : MeasurableSet good) (pad : U×X) (n : ℕ) :
    1-(∫ h,goodDecisionValue (retainedDecision D) (retainedCompletion K)
      (retainedGoodDecision_measurable hg) n UnitTest.one h ∂mu.map (retainedStart pad))=
      ((mu.map (retainedStart pad)).bind
        ((decisionKernel (retainedDecision D) (retainedCompletion K))^n : Kernel (RetainedHistory X U) (RetainedHistory X U))).real
          {h | ¬RetainedAllGood good h} := by
  have : IsProbabilityMeasure (mu.map (retainedStart pad)):=
    (Measure.isProbabilityMeasure_map_iff (measurable_retainedStart pad).aemeasurable).mpr inferInstance
  rw [retainedSurvival_mass mu D K hg pad n]
  exact (probReal_compl_eq_one_sub (retainedAllGood_measurable hg)).symm

end SqrtDiffusion.CurrentUpper
