import SqrtDiffusion.CurrentUpper.ClippingConsequences

/-! Exact-score equality is required only on the original time panel. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Corrector.November

theorem weakSolution_congr_panel {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {h eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
    {F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {μ : Measure Ω} {B Z : Ω → VectorPath 0 h ι}
    {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hsol : IsWeakAdditiveSolution hh eta x f F μ B Z)
    (he : ∀ t : Icc (0:ℝ) h,∀ y,f t y=g t y) :
    IsWeakAdditiveSolution hh eta x g F μ B Z := by
  refine ⟨hsol.brownian,hsol.measurable,hsol.adapted,?_,?_⟩
  · filter_upwards [hsol.drift_integrable] with w hi
    apply hi.congr
    intro u hu
    rw [uIoc_of_le hh] at hu
    exact he ⟨u,hu.1.le,hu.2⟩ _
  · filter_upwards [hsol.equation] with w hw
    intro t
    rw [hw t]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    exact he ⟨u,hu.1,hu.2.trans t.property.2⟩ _

theorem clipping_exact_panel_pathLaw {ι Ω Ξ : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {h eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
    {F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {G : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ξ)}
    {P : Measure Ω} {Q : Measure Ξ}
    {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}
    (heta : 0<eta) (R : ℝ) (b g learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => b p.1 p.2))
    (hg : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => g p.1 p.2))
    (hLocal : IsLocallyBoundedDrift h (driftPlus b g))
    (hB : IsWeakAdditiveSolution hh eta x (clippingPerturbedDrift R b g learned) F P B X)
    (hTrue : IsWeakAdditiveSolution hh eta x (driftPlus b g) G Q C Y)
    (hExact : ∀ t : Icc (0:ℝ) h,∀ y,learned t y=g t y) : P.map X=Q.map Y := by
  have he (t : Icc (0:ℝ) h) (y : EuclideanSpace ℝ ι) :
      clippingPerturbedDrift R b g learned t y=driftPlus b g t y := by
    unfold clippingPerturbedDrift clippingExtraDrift clipField driftPlus
    rw [hExact t y,sub_self,add_zero]
  exact (weakSolution_congr_panel hB he).uniqueness_in_law_relativeBorel heta (hb.add hg) hLocal hTrue

end SqrtDiffusion.CurrentUpper
