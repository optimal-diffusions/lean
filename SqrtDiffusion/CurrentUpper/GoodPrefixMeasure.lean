import SqrtDiffusion.CurrentUpper.GoodPrefixKernel

/-! The sharp good-prefix comparison also holds for an arbitrary common
starting law. Only the auxiliary surviving mass is subtracted. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {H L : Type*} [MeasurableSpace H] [MeasurableSpace L]

theorem goodPrefixMeasure_tv (mu : Measure H) [IsProbabilityMeasure mu]
    (D : Kernel H L) [IsMarkovKernel D] (A S : Kernel (H×L) H) [IsMarkovKernel A] [IsMarkovKernel S]
    {good : Set (H×L)} (hg : MeasurableSet good) (n : ℕ)
    {epsilon : ℝ} (he : 0≤epsilon) (hTV : ∀ v∈good,totalVariationDistance (A v) (S v)≤epsilon) :
    totalVariationDistance (mu.bind (((decisionKernel D A)^n : Kernel H H))) (mu.bind (((decisionKernel D S)^n : Kernel H H)))≤
      (n:ℝ)*epsilon+(1-∫ h,goodDecisionValue D A hg n UnitTest.one h ∂mu) := by
  apply totalVariationDistance_le_of_forall
  intro e hE
  let f : UnitTest H:=⟨e.indicator (fun _ => (1:ℝ)),measurable_const.indicator hE,
    fun y => by by_cases hy : y∈e <;> simp [hy],fun y => by by_cases hy : y∈e <;> simp [hy]⟩
  have hrow (K : Kernel (H×L) H) [IsMarkovKernel K] (h : H) :
      ((((decisionKernel D K)^n : Kernel H H)) h).real e=decisionValue D K n f h:=by
    have hv:=integral_decisionKernel_pow D K n f h
    simpa only [f,UnitTest.value,integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one] using hv
  have hA : (mu.bind (((decisionKernel D A)^n : Kernel H H))).real e=∫ h,decisionValue D A n f h ∂mu:=by
    rw [measureReal_comp mu (((decisionKernel D A)^n : Kernel H H)) e hE]
    simp_rw [hrow]
  have hS : (mu.bind (((decisionKernel D S)^n : Kernel H H))).real e=∫ h,decisionValue D S n f h ∂mu:=by
    rw [measureReal_comp mu (((decisionKernel D S)^n : Kernel H H)) e hE]
    simp_rw [hrow]
  let ga:=decisionValue D A n f
  let gs:=decisionValue D S n f
  let survive:=goodDecisionValue D A hg n UnitTest.one
  have hiA:=ga.integrable mu
  have hiS:=gs.integrable mu
  have hiGood:=survive.integrable mu
  rw [hA,hS,←integral_sub hiA hiS]
  calc
    _≤∫ h,|ga h-gs h| ∂mu:=abs_integral_le_integral_abs
    _≤∫ h,(n:ℝ)*epsilon+(1-survive h) ∂mu:=by
      apply integral_mono (hiA.sub hiS).abs ((integrable_const ((n:ℝ)*epsilon)).add ((integrable_const 1).sub hiGood))
      intro h
      exact abs_decisionValue_sub_le D A S hg n f h he hTV
    _=(n:ℝ)*epsilon+(1-∫ h,survive h ∂mu):=by
      have hiOne : Integrable (fun h : H => 1-survive h) mu:=(integrable_const 1).sub hiGood
      rw [integral_add (integrable_const ((n:ℝ)*epsilon)) hiOne,integral_sub (integrable_const 1) hiGood]
      simp

end SqrtDiffusion.CurrentUpper
