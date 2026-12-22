import SqrtDiffusion.CurrentUpper.ClippingExactPanel
import SqrtDiffusion.Algorithm.NovemberGridActualReverseComparison

/-! Genuine weak witnesses for both source clipping laws. The witnesses are
endpoint tilts of the existing Gaussian reference and exact reverse solution. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Corrector.November SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

theorem bounded_perturbation_weak_exists {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {h eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
    {F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {μ : Measure Ω} {B Z : Ω → VectorPath 0 h ι}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (heta : 0<eta) (hZ : IsWeakAdditiveSolution hh eta x b F μ B Z)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hf : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (R : ℝ) (hR : 0≤R) (hb : ∀ t : Icc (0:ℝ) h,∀ y,‖f t y‖≤R) :
    ∃ ν : Measure Ω,∃ C : Ω → VectorPath 0 h ι,
      IsWeakAdditiveSolution hh eta x (driftPlus b f) F ν C Z :=
  ⟨_,_,weakSolution_of_clipped_tilt heta hZ f hf R hR hb⟩

theorem ClippingControl.exists_clipped {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {h eta R p : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
    {b g learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {μ : Measure Ω} {B Z : Ω → VectorPath 0 h ι}
    (A : ClippingControl (eta:=eta) hh x R p b g learned F μ B Z) :
    ∃ ν : Measure Ω,∃ C : Ω → VectorPath 0 h ι,
      IsWeakAdditiveSolution hh eta x (driftPlus b (clipField R learned)) F ν C Z :=
  bounded_perturbation_weak_exists A.etaPos A.referenceWeak (clipField R learned)
    (measurable_radialClip measurable_const A.learnedBorel) R A.radiusPos.le
    (fun _ _ => norm_radialClip_le A.radiusPos.le _)

theorem reverse_clipping_perturbed_exists {ι : Type*} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {D eta s h R : ℝ} (hD : 0≤D)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0<eta) (hh : 0≤h) (hR : 0≤R) (x : EuclideanSpace ℝ ι)
    (force : ℝ → EuclideanSpace ℝ ι)
    (learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hg : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ ι =>
      scoreResidual eta force (fun u y => Channel.posteriorMean prior (s+u) y) q.1 q.2))
    (hl : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ ι => learned q.1 q.2)) :
    let b:=fun t y => force t-eta • y
    let g:=scoreResidual eta force (fun u y => Channel.posteriorMean prior (s+u) y)
    ∃ ν : Measure (Unit × VectorPath s (s+h) ι),
      ∃ C : Unit × VectorPath s (s+h) ι → VectorPath 0 h ι,
      IsWeakAdditiveSolution hh eta x (clippingPerturbedDrift R b g learned)
        (localExactFiltration s h hh) ν C (localExactState prior hD hmom heta.le hh x) := by
  intro b g
  have htrue:=localExactState_isWeak (s:=s) prior hD hmom heta.le hh x
  rw [← exactGuide_cancel prior s eta force] at htrue
  obtain ⟨ν,C,hC⟩:=bounded_perturbation_weak_exists heta htrue (clippingExtraDrift R g learned)
    ((measurable_radialClip measurable_const hl).sub (measurable_radialClip measurable_const hg))
    (2*R) (by positivity) (fun t y => clippingExtraDrift_bound hR g learned t y)
  exact ⟨ν,C,hC⟩

end SqrtDiffusion.CurrentUpper
