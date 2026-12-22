import SqrtDiffusion.CurrentUpper.ClippingAlgebra

/-! Exact scores give the same actual reverse path law, by uniqueness for
the original equation rather than an assumed stopped-law equality. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Corrector.November

theorem clipping_exact_pathLaw {ι Ω Ξ : Type*} [Fintype ι]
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
    (hExact : learned=g) : P.map X=Q.map Y := by
  subst learned
  have he : clippingPerturbedDrift R b g g=driftPlus b g := by
    funext t y
    unfold clippingPerturbedDrift clippingExtraDrift driftPlus
    simp only [sub_self,add_zero]
  rw [he] at hB
  exact hB.uniqueness_in_law_relativeBorel heta (hb.add hg) hLocal hTrue

end SqrtDiffusion.CurrentUpper
