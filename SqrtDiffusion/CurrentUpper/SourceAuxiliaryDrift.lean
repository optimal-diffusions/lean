import SqrtDiffusion.CurrentUpper.ClippingExistence
import Mathlib.Analysis.Normed.Group.Bounded

/-! The source auxiliary field is the original reverse drift plus the bounded
difference of two clipped residuals. Its physical-ball bound is uniform in
all retained predictor data and does not depend on the starting point. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Corrector.November SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {L : Type*} [MeasurableSpace L] {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceAuxiliaryDrift (prior : Measure X) [IsProbabilityMeasure prior] (s eta R : ℝ)
    (force : L → ℝ → X) (score : ℝ → X → X) (l : L) (u : ℝ) (y : X) : X:=
  reverseDrift prior eta (s+u) y+
    clippingExtraDrift R (scoreResidual eta (force l) (fun t z => Channel.posteriorMean prior (s+t) z))
      (scoreResidual eta (force l) (fun t z => SqrtDiffusion.Oracle.normalizedField score (s+t) z)) u y

omit [MeasurableSpace L] in
theorem sourceAuxiliaryDrift_eq (prior : Measure X) [IsProbabilityMeasure prior] (s eta R : ℝ)
    (force : L → ℝ → X) (score : ℝ → X → X) (l : L) :
    sourceAuxiliaryDrift prior s eta R force score l=
      clippingPerturbedDrift R (fun u y => force l u-eta • y)
        (scoreResidual eta (force l) (fun u y => Channel.posteriorMean prior (s+u) y))
        (scoreResidual eta (force l) (fun u y => SqrtDiffusion.Oracle.normalizedField score (s+u) y)) := by
  have he:=exactGuide_cancel prior s eta (force l)
  funext u y
  have hv:=congrFun (congrFun he u) y
  unfold sourceAuxiliaryDrift clippingPerturbedDrift
  rw [←hv]
  rfl

theorem measurable_sourceAuxiliaryDrift (prior : Measure X) [IsProbabilityMeasure prior]
    {D : ℝ} (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (s eta R h : ℝ) (force : L → ℝ → X)
    (hf : Measurable (fun p : L×Icc (0:ℝ) h => force p.1 p.2))
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun p : (L×Icc (0:ℝ) h)×X => sourceAuxiliaryDrift prior s eta R force score p.1.1 p.1.2 p.2) := by
  have ht : Measurable (fun p : (L×Icc (0:ℝ) h)×X => s+(p.1.2:ℝ)):=
    measurable_const.add (measurable_subtype_coe.comp measurable_fst.snd)
  have hp:= (Channel.measurable_posteriorMean prior).comp (ht.prodMk measurable_snd)
  have hc:= (SqrtDiffusion.Oracle.measurable_normalizedField hs).comp (ht.prodMk measurable_snd)
  have hF : Measurable (fun p : (L×Icc (0:ℝ) h)×X => force p.1.1 p.1.2):=hf.comp measurable_fst
  have hbase:=((continuous_reverseDrift_joint prior (memLp_prior_of_nn_moment prior hm) eta).measurable).comp
    (ht.prodMk measurable_snd)
  exact hbase.add ((measurable_radialClip measurable_const ((hc.const_smul (1+eta)).sub hF)).sub
    (measurable_radialClip measurable_const ((hp.const_smul (1+eta)).sub hF)))

omit [MeasurableSpace L] in
theorem sourceAuxiliaryDrift_uniform_balls (prior : Measure X) [IsProbabilityMeasure prior]
    {D : ℝ} (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (s eta R h : ℝ) (hR : 0≤R) (force : L → ℝ → X) (score : ℝ → X → X) :
    ∀ radius : ℝ,0<radius → ∃ beta : ℝ,0≤beta ∧
      ∀ l (t : Icc (0:ℝ) h) y,‖y‖≤radius → ‖sourceAuxiliaryDrift prior s eta R force score l t y‖≤beta := by
  intro radius _
  have hc : Continuous (fun p : ℝ×X => reverseDrift prior eta (s+p.1) p.2):=
    (continuous_reverseDrift_joint prior (memLp_prior_of_nn_moment prior hm) eta).comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd)
  obtain ⟨B,hB⟩:=(isCompact_Icc.prod (isCompact_closedBall (0:X) radius)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0+2*R,by positivity,?_⟩
  intro l t y hy
  have hb : ‖reverseDrift prior eta (s+t) y‖≤B:=hB (t,y) ⟨t.property,by simpa only [Metric.mem_closedBall,dist_zero_right] using hy⟩
  exact (norm_add_le _ _).trans (add_le_add (hb.trans (le_max_left _ _)) (clippingExtraDrift_bound hR _ _ t y))

theorem sourceAuxiliaryDrift_weak_exists (prior : Measure X) [IsProbabilityMeasure prior]
    {D s eta R h : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0<eta) (hh : 0≤h) (hR : 0≤R) (force : L → ℝ → X)
    (hf : Measurable (fun p : L×Icc (0:ℝ) h => force p.1 p.2))
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (start : L → X) (l : L) :
    ∃ ν : Measure (Unit×VectorPath s (s+h) (Fin d)),
      ∃ B : Unit×VectorPath s (s+h) (Fin d) → VectorPath 0 h (Fin d),
        IsWeakAdditiveSolution hh eta (start l) (sourceAuxiliaryDrift prior s eta R force score l)
          (localExactFiltration s h hh) ν B (localExactState prior hD hm heta.le hh (start l)) := by
  have hF : Measurable (fun t : Icc (0:ℝ) h => force l t):=hf.comp measurable_prodMk_left
  have ht : Measurable (fun p : Icc (0:ℝ) h×X => s+(p.1:ℝ)):=
    measurable_const.add (measurable_subtype_coe.comp measurable_fst)
  have hp:= (Channel.measurable_posteriorMean prior).comp (ht.prodMk measurable_snd)
  have hc:= (SqrtDiffusion.Oracle.measurable_normalizedField hs).comp (ht.prodMk measurable_snd)
  rw [sourceAuxiliaryDrift_eq]
  exact reverse_clipping_perturbed_exists prior hD hm heta hh hR (start l) (force l) _
    ((hp.const_smul (1+eta)).sub (hF.comp measurable_fst))
    ((hc.const_smul (1+eta)).sub (hF.comp measurable_fst))

end SqrtDiffusion.CurrentUpper
