import SqrtDiffusion.Legacy.Probability.TotalVariationContraction
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! A good-prefix comparison keeps only the auxiliary branch before the
first bad decision. Nonnegative sampler tests remain unmodified. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {H L : Type*} [MeasurableSpace H] [MeasurableSpace L]

structure UnitTest (H : Type*) [MeasurableSpace H] where
  value : H → ℝ
  measurable : Measurable value
  nonneg : ∀ h,0≤value h
  le_one : ∀ h,value h≤1

namespace UnitTest
instance : CoeFun (UnitTest H) (fun _ => H → ℝ):=⟨UnitTest.value⟩

theorem integrable (f : UnitTest H) (μ : Measure H) [IsFiniteMeasure μ] : Integrable f μ:=
  Integrable.of_bound f.measurable.aestronglyMeasurable 1 (.of_forall fun h => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (f.nonneg h)] using f.le_one h)

theorem integral_nonneg (f : UnitTest H) (μ : Measure H) : 0≤∫ h,f h ∂μ:=
  MeasureTheory.integral_nonneg f.nonneg

theorem integral_le_one (f : UnitTest H) (μ : Measure H) [IsProbabilityMeasure μ] :
    (∫ h,f h ∂μ)≤1:=by
  calc
    _≤∫ _ : H,(1:ℝ) ∂μ:=integral_mono (f.integrable μ) (integrable_const _) f.le_one
    _=1:=by simp

def one : UnitTest H:=⟨fun _ => 1,measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
def complement (f : UnitTest H) : UnitTest H:=
  ⟨fun h => 1-f h,measurable_const.sub f.measurable,fun h => sub_nonneg.mpr (f.le_one h),
    fun h => by linarith only [f.nonneg h]⟩
end UnitTest

def decisionStepValue (D : Kernel H L) (K : Kernel (H×L) H) (f : UnitTest H) (h : H) : ℝ:=
  ∫ l,∫ y,f y ∂K (h,l) ∂D h

def goodDecisionStepValue (D : Kernel H L) (K : Kernel (H×L) H)
    (good : Set (H×L)) (f : UnitTest H) (h : H) : ℝ:=
  ∫ l,good.indicator (fun v => ∫ y,f y ∂K v) (h,l) ∂D h

theorem measurable_decisionStepValue (D : Kernel H L) [IsSFiniteKernel D] (K : Kernel (H×L) H) [IsSFiniteKernel K] (f : UnitTest H) :
    Measurable (decisionStepValue D K f):=by
  exact (f.measurable.stronglyMeasurable.integral_kernel.integral_kernel_prod_right').measurable

theorem measurable_goodDecisionStepValue (D : Kernel H L) [IsSFiniteKernel D] (K : Kernel (H×L) H) [IsSFiniteKernel K]
    {good : Set (H×L)} (hg : MeasurableSet good) (f : UnitTest H) :
    Measurable (goodDecisionStepValue D K good f):=by
  exact ((f.measurable.stronglyMeasurable.integral_kernel.indicator hg).integral_kernel_prod_right').measurable

def decisionStep (D : Kernel H L) [IsMarkovKernel D] (K : Kernel (H×L) H) [IsMarkovKernel K]
    (f : UnitTest H) : UnitTest H where
  value:=decisionStepValue D K f
  measurable:=measurable_decisionStepValue D K f
  nonneg h:=MeasureTheory.integral_nonneg fun l => f.integral_nonneg (K (h,l))
  le_one h:=by
    let F : UnitTest L:=⟨fun l => ∫ y,f y ∂K (h,l),
      (f.measurable.stronglyMeasurable.integral_kernel.measurable.comp measurable_prodMk_left),
      fun l => f.integral_nonneg _,fun l => f.integral_le_one _⟩
    exact F.integral_le_one (D h)

def goodDecisionStep (D : Kernel H L) [IsMarkovKernel D] (K : Kernel (H×L) H) [IsMarkovKernel K]
    {good : Set (H×L)} (hg : MeasurableSet good) (f : UnitTest H) : UnitTest H where
  value:=goodDecisionStepValue D K good f
  measurable:=measurable_goodDecisionStepValue D K hg f
  nonneg h:=by
    change 0≤∫ l,good.indicator (fun v => ∫ y,f y ∂K v) (h,l) ∂D h
    apply MeasureTheory.integral_nonneg
    intro l
    change (0:ℝ)≤good.indicator (fun v => ∫ y,f y ∂K v) (h,l)
    by_cases hv : (h,l)∈good
    · simpa only [indicator_of_mem hv] using f.integral_nonneg (K (h,l))
    · simp only [indicator_of_notMem hv]; exact le_rfl
  le_one h:=by
    let F : UnitTest L:=⟨fun l => good.indicator (fun v => ∫ y,f y ∂K v) (h,l),
      ((f.measurable.stronglyMeasurable.integral_kernel.measurable.indicator hg).comp measurable_prodMk_left),
      fun l => by
        by_cases hv : (h,l)∈good
        · simpa only [indicator_of_mem hv] using f.integral_nonneg (K (h,l))
        · simp only [indicator_of_notMem hv]; exact le_rfl,
      fun l => by
        by_cases hv : (h,l)∈good
        · simpa only [indicator_of_mem hv] using f.integral_le_one (K (h,l))
        · simp only [indicator_of_notMem hv]; exact zero_le_one⟩
    exact F.integral_le_one (D h)

/-- Only the auxiliary future is killed. No condition is placed on the
sampler's future after the first bad decision. -/
theorem goodDecisionStep_le (D : Kernel H L) [IsMarkovKernel D]
    (A S : Kernel (H×L) H) [IsMarkovKernel A] [IsMarkovKernel S]
    {good : Set (H×L)} (hg : MeasurableSet good) (fA fS : UnitTest H)
    {C epsilon : ℝ} (hC : 0≤C) (he : 0≤epsilon)
    (hf : ∀ y,fA y≤fS y+C)
    (hTV : ∀ v∈good,totalVariationDistance (A v) (S v)≤epsilon) (h : H) :
    goodDecisionStep D A hg fA h≤decisionStep D S fS h+C+epsilon := by
  have hmA : Measurable (fun l : L => good.indicator (fun v => ∫ y,fA y ∂A v) (h,l)):=
    ((fA.measurable.stronglyMeasurable.integral_kernel.measurable.indicator hg).comp measurable_prodMk_left)
  have hmS : Measurable (fun l : L => ∫ y,fS y ∂S (h,l)):=
    fS.measurable.stronglyMeasurable.integral_kernel.measurable.comp measurable_prodMk_left
  have hiA : Integrable (fun l : L => good.indicator (fun v => ∫ y,fA y ∂A v) (h,l)) (D h):=
    Integrable.of_bound hmA.aestronglyMeasurable 1 (.of_forall fun l => by
      by_cases hv : (h,l)∈good
      · rw [indicator_of_mem hv,Real.norm_eq_abs,abs_of_nonneg (fA.integral_nonneg _)]
        exact fA.integral_le_one _
      · simp only [indicator_of_notMem hv,norm_zero]; exact zero_le_one)
  have hiS : Integrable (fun l : L => ∫ y,fS y ∂S (h,l)) (D h):=
    Integrable.of_bound hmS.aestronglyMeasurable 1 (.of_forall fun l => by
      rw [Real.norm_eq_abs,abs_of_nonneg (fS.integral_nonneg _)]; exact fS.integral_le_one _)
  change (∫ l,good.indicator (fun v => ∫ y,fA y ∂A v) (h,l) ∂D h)≤_ at *
  calc
    _≤∫ l,(∫ y,fS y ∂S (h,l))+C+epsilon ∂D h:=by
      apply integral_mono hiA ((hiS.add (integrable_const C)).add (integrable_const epsilon))
      intro l
      change good.indicator (fun v => ∫ y,fA y ∂A v) (h,l)≤(∫ y,fS y ∂S (h,l))+C+epsilon
      by_cases hv : (h,l)∈good
      · rw [indicator_of_mem hv]
        have hmono : (∫ y,fA y ∂A (h,l))≤(∫ y,fS y ∂A (h,l))+C:=by
          calc
            _≤∫ y,fS y+C ∂A (h,l):=integral_mono (fA.integrable _) ((fS.integrable _).add (integrable_const C)) hf
            _=_:=by rw [integral_add (fS.integrable _) (integrable_const C)]; simp
        have hdist:=abs_integral_sub_le_totalVariationDistance (A (h,l)) (S (h,l)) fS
          fS.measurable fS.nonneg fS.le_one
        have hlocal:=hTV (h,l) hv
        linarith only [hmono,(le_abs_self ((∫ y,fS y ∂A (h,l))-(∫ y,fS y ∂S (h,l)))).trans hdist,hlocal]
      · rw [indicator_of_notMem hv]
        exact add_nonneg (add_nonneg (fS.integral_nonneg _) hC) he
    _=decisionStep D S fS h+C+epsilon:=by
      have hiSC : Integrable (fun l : L => (∫ y,fS y ∂S (h,l))+C) (D h):=hiS.add (integrable_const C)
      rw [integral_add hiSC (integrable_const epsilon),integral_add hiS (integrable_const C)]
      simp [decisionStep,decisionStepValue]

end SqrtDiffusion.CurrentUpper
