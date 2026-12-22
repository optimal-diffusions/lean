import SqrtDiffusion.CurrentUpper.RetainedHistory

/-! Retaining full decisions and endpoints preserves the current state law
at every finite horizon. Dropping recorded data is a measurable projection. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
variable (D : Kernel X U) [IsMarkovKernel D]
variable (K : Kernel (X×U) X) [IsMarkovKernel K]

def retainedTest (f : UnitTest X) : UnitTest (RetainedHistory X U):=
  ⟨fun h => f (retainedCurrent h),f.measurable.comp measurable_retainedCurrent,
    fun _ => f.nonneg _,fun _ => f.le_one _⟩

theorem retainedDecisionStep_test (f : UnitTest X) (h : RetainedHistory X U) :
    decisionStep (retainedDecision D) (retainedCompletion K) (retainedTest f) h=
      decisionStep D K f (retainedCurrent h) := by
  change (∫ u,∫ y,f (retainedCurrent y) ∂retainedCompletion K (h,u) ∂D (retainedCurrent h))=_
  apply integral_congr_ae
  exact .of_forall fun u => by
    change (∫ y,f (retainedCurrent y) ∂retainedCompletion K (h,u))=(∫ y,f y ∂K (retainedCurrent h,u))
    have he:=congrArg (fun k : Kernel (RetainedHistory X U × U) X => k (h,u)) (retainedCompletion_current K)
    rw [Kernel.map_apply _ measurable_retainedCurrent] at he
    rw [←integral_map measurable_retainedCurrent.aemeasurable f.measurable.aestronglyMeasurable,he]
    rfl

theorem retainedDecisionValue_test (n : ℕ) (f : UnitTest X) (h : RetainedHistory X U) :
    decisionValue (retainedDecision D) (retainedCompletion K) n (retainedTest f) h=
      decisionValue D K n f (retainedCurrent h) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change (∫ u,∫ y,decisionValue (retainedDecision D) (retainedCompletion K) n (retainedTest f) y
      ∂retainedCompletion K (h,u) ∂retainedDecision D h)=_
    simp_rw [ih]
    exact retainedDecisionStep_test D K (decisionValue D K n f) h

theorem retainedDecisionKernel_pow_current (n : ℕ) (h : RetainedHistory X U) :
    ((decisionKernel (retainedDecision D) (retainedCompletion K) ^ n) h).map retainedCurrent=
      (decisionKernel D K ^ n) (retainedCurrent h) := by
  apply Measure.ext
  intro e he
  let f : UnitTest X:=⟨e.indicator (fun _ => (1:ℝ)),measurable_const.indicator he,
    fun y => by by_cases hy : y∈e <;> simp [hy],fun y => by by_cases hy : y∈e <;> simp [hy]⟩
  have H:=retainedDecisionValue_test D K n f h
  rw [←integral_decisionKernel_pow (retainedDecision D) (retainedCompletion K) n (retainedTest f) h,
    ←integral_decisionKernel_pow D K n f (retainedCurrent h)] at H
  change (∫ y,f (retainedCurrent y) ∂(decisionKernel (retainedDecision D) (retainedCompletion K)^n) h)=_ at H
  rw [←integral_map measurable_retainedCurrent.aemeasurable f.measurable.aestronglyMeasurable] at H
  have Hr : (((decisionKernel (retainedDecision D) (retainedCompletion K)^n) h).map retainedCurrent).real e=
      ((decisionKernel D K^n) (retainedCurrent h)).real e:=by
    simpa only [f,UnitTest.value,integral_indicator he,setIntegral_const,smul_eq_mul,mul_one] using H
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    ((congrArg ENNReal.ofReal Hr).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))

end SqrtDiffusion.CurrentUpper
