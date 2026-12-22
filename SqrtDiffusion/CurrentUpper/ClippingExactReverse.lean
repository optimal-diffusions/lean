import SqrtDiffusion.CurrentUpper.ClippingExistence

/-! Exact-score identification with the actual conditional reverse kernel.
Agreement is required only on the original sampling panel. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Corrector.November SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

theorem reverse_clipping_exact_pathLaw {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {D eta s h R : ℝ} (hD : 0≤D)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0<eta) (hh : 0≤h) (x : EuclideanSpace ℝ ι)
    (force : ℝ → EuclideanSpace ℝ ι)
    (hf : Measurable (fun t : Icc (0:ℝ) h => force t))
    (learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {μ : Measure Ω} {B Z : Ω → VectorPath 0 h ι}
    (hB : IsWeakAdditiveSolution hh eta x
      (clippingPerturbedDrift R (fun t y => force t-eta • y)
        (scoreResidual eta force (fun u y => Channel.posteriorMean prior (s+u) y)) learned) F μ B Z)
    (hExact : ∀ t : Icc (0:ℝ) h,∀ y,
      learned t y=scoreResidual eta force (fun u y => Channel.posteriorMean prior (s+u) y) t y) :
    μ.map Z=localExactScoreLaw (s:=s) prior hD hmom heta.le hh x := by
  let b:=fun t y => force t-eta • y
  let g:=scoreResidual eta force (fun u y => Channel.posteriorMean prior (s+u) y)
  have hb : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ ι => b q.1 q.2):=
    (hf.comp measurable_fst).sub (measurable_snd.const_smul eta)
  have hpost : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ ι =>
      Channel.posteriorMean prior (s+q.1) q.2):=
    (Channel.measurable_posteriorMean prior).comp
      ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)
  have hg : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ ι => g q.1 q.2):=
    (hpost.const_smul (1+eta)).sub (hf.comp measurable_fst)
  have hp:=localExactState_isWeak (s:=s) prior hD hmom heta.le hh x
  have hl:=localExactDrift_locallyBounded prior hmom s eta h
  rw [← exactGuide_cancel prior s eta force] at hp hl
  exact (clipping_exact_panel_pathLaw heta R b g learned hb hg hl hB hp hExact).trans
    (localExactState_law (s:=s) prior hD hmom heta.le hh x)

end SqrtDiffusion.CurrentUpper
