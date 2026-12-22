import SqrtDiffusion.CurrentUpper.GoodPrefixComparison
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Probability-kernel realization of the sharp good-prefix comparison.
The state may retain a full finite padded history and all decision data. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {H L : Type*} [MeasurableSpace H] [MeasurableSpace L]
variable (D : Kernel H L) [IsMarkovKernel D]
variable (K : Kernel (H×L) H) [IsMarkovKernel K]

def decisionKernel : Kernel H H:=(D ⊗ₖ K).map Prod.snd
instance : IsMarkovKernel (decisionKernel D K):=Kernel.IsMarkovKernel.map _ measurable_snd

instance decisionKernel_pow_isMarkov (n : ℕ) : IsMarkovKernel (decisionKernel D K ^ n):=by
  induction n with
  | zero => change IsMarkovKernel Kernel.id; infer_instance
  | succ n ih =>
    rw [pow_succ]
    change IsMarkovKernel ((decisionKernel D K ^ n) ∘ₖ decisionKernel D K)
    infer_instance

theorem integral_decisionKernel (f : UnitTest H) (h : H) :
    (∫ y,f y ∂decisionKernel D K h)=decisionStep D K f h := by
  rw [decisionKernel,Kernel.map_apply _ measurable_snd]
  rw [integral_map measurable_snd.aemeasurable f.measurable.aestronglyMeasurable]
  let F : UnitTest (L×H):=⟨fun v => f v.2,f.measurable.comp measurable_snd,
    fun v => f.nonneg v.2,fun v => f.le_one v.2⟩
  exact ProbabilityTheory.integral_compProd (F.integrable ((D ⊗ₖ K) h))

theorem integral_decisionKernel_pow (n : ℕ) (f : UnitTest H) (h : H) :
    (∫ y,f y ∂(decisionKernel D K ^ n) h)=decisionValue D K n f h := by
  induction n generalizing f h with
  | zero =>
    change (∫ y,f y ∂Measure.dirac h)=f h
    exact integral_dirac' f h f.measurable.stronglyMeasurable
  | succ n ih =>
    rw [pow_succ]
    change (∫ y,f y ∂((decisionKernel D K ^ n) ∘ₖ decisionKernel D K) h)=_
    rw [ProbabilityTheory.Kernel.integral_comp (f.integrable _)]
    simp_rw [ih]
    exact integral_decisionKernel D K (decisionValue D K n f) h

/-- TV between the full history-state laws, not just one terminal readout.
The auxiliary discarded mass is exactly one minus its surviving mass. -/
theorem decisionKernel_pow_tv (A S : Kernel (H×L) H) [IsMarkovKernel A] [IsMarkovKernel S]
    {good : Set (H×L)} (hg : MeasurableSet good) (n : ℕ) (h : H)
    {epsilon : ℝ} (he : 0≤epsilon)
    (hTV : ∀ v∈good,totalVariationDistance (A v) (S v)≤epsilon) :
    totalVariationDistance ((decisionKernel D A ^ n) h) ((decisionKernel D S ^ n) h)≤
      (n:ℝ)*epsilon+(1-goodDecisionValue D A hg n UnitTest.one h) := by
  apply totalVariationDistance_le_of_forall
  intro e hemeas
  let f : UnitTest H:=⟨e.indicator (fun _ => (1:ℝ)),measurable_const.indicator hemeas,
    fun y => by by_cases hy : y∈e <;> simp [hy],
    fun y => by by_cases hy : y∈e <;> simp [hy]⟩
  have hcmp:=abs_decisionValue_sub_le D A S hg n f h he hTV
  rw [←integral_decisionKernel_pow D A n f h,←integral_decisionKernel_pow D S n f h] at hcmp
  simpa only [f,UnitTest.value,integral_indicator hemeas,setIntegral_const,smul_eq_mul,mul_one] using hcmp

end SqrtDiffusion.CurrentUpper
