import SqrtDiffusion.CurrentUpper.CorrectorOutputCongruence
import SqrtDiffusion.CurrentUpper.CorrectorDepth
import SqrtDiffusion.CurrentUpper.ClippingControl
import SqrtDiffusion.CurrentUpper.ParametrixCorrector

/-! One local step combines the sharp actual clipping comparison with the
actual n-call physical score program, using only source-time mean values. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Corrector.November SqrtDiffusion.Simulation.OneCoin
open scoped ENNReal

set_option maxHeartbeats 1800000 in
theorem corrector_local_step {d : ℕ} {Ω ΩC ΩP : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩC] [MeasurableSpace ΩP]
    {h eta R p C s : ℝ} (hh : 0≤h) (hC : 0≤C) (x : E d)
    (force : ℝ → E d) (hf : Measurable force)
    (hFb : ∀ t∈Icc (0:ℝ) h,‖force t‖≤C)
    (g : ℝ → E d → E d) (score : ℝ → E d → E d)
    (hs : Measurable (Function.uncurry score))
    {F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {μ : Measure Ω} {B Z : Ω → VectorPath 0 h (Fin d)}
    (A : ClippingControl (eta:=eta) hh x R p (fun t y => force t-eta • y) g
      (scoreResidual eta force (fun u y => SqrtDiffusion.Oracle.normalizedField score (s+u) y)) F μ B Z)
    {FC : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩC)}
    {FP : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩP)}
    {μC : Measure ΩC} {μP : Measure ΩP}
    {BC ZC : ΩC → VectorPath 0 h (Fin d)} {BP ZP : ΩP → VectorPath 0 h (Fin d)}
    (hClip : IsWeakAdditiveSolution hh eta x
      (driftPlus (fun t y => force t-eta • y) (correctorClippedField s eta R force score)) FC μC BC ZC)
    (hPerturb : IsWeakAdditiveSolution hh eta x
      (clippingPerturbedDrift R (fun t y => force t-eta • y) g
        (scoreResidual eta force (fun u y => SqrtDiffusion.Oracle.normalizedField score (s+u) y))) FP μP BP ZP)
    (n : ℕ) (hn : 1≤n) (hbudget : R^2*h/eta*((n:ℝ)+1)≤1/128)
    (htail : (1/2:ℝ)^(n+1)≤(2:ℝ)^(-p))
    (gamma : ℝ → E d) (hgamma : Measurable gamma)
    (hmean : EqOn (parametrixSourceGuide eta h x force) gamma (Icc (0:ℝ) h)) :
    SqrtDiffusion.totalVariationDistance (parametrixWeakEndpoint hPerturb : Measure (E d))
      (correctorScoreProbability d n s eta R h hh gamma hgamma force hf score hs : Measure (E d))≤(2:ℝ)^(1-p) := by
  let gamma0:=parametrixSourceGuide eta h x force
  have hg0 : Measurable gamma0:=(continuous_parametrixSourceGuide hh A.etaPos.le hC x force
    (hf.comp measurable_subtype_coe) hFb).measurable
  have hfield : Measurable (fun q : Icc (0:ℝ) h × E d => correctorClippedField s eta R force score q.1 q.2):=
    measurable_radialClip measurable_const A.learnedBorel
  have hfieldBound (t : Icc (0:ℝ) h) (y : E d) : ‖correctorClippedField s eta R force score t y‖≤R:=
    norm_radialClip_le A.radiusPos.le _
  have hCraw : IsWeakAdditiveSolution hh eta x
      (fun t y => force t-eta • y+correctorClippedField s eta R force score t y) FC μC BC ZC:=hClip
  have hparam:=parametrix_corrector hh A.etaPos hC A.radiusPos.le x force
    (hf.comp measurable_subtype_coe) hFb _ hfield hfieldBound hCraw n hn hbudget
  have hout : (correctorScoreProbability d n s eta R h hh gamma hgamma force hf score hs : Measure (E d))=
      (parametrixProgramProbability d n eta eta h hh gamma0 hg0
        (correctorClippedField s eta R force score) hfield : Measure (E d)) :=
    (correctorScoreProbability_congr_interval d n s eta R h hh gamma gamma0 hgamma hg0
      (fun t ht => (hmean ht).symm) force hf score hs).trans
        (correctorScoreProbability_eq d n s eta R h hh gamma0 hg0 force hf score hs hfield)
  have hparam' : SqrtDiffusion.totalVariationDistance (parametrixWeakEndpoint hClip : Measure (E d))
      (correctorScoreProbability d n s eta R h hh gamma hgamma force hf score hs : Measure (E d))≤(1/2:ℝ)^(n+1) := by
    change SqrtDiffusion.totalVariationDistance (parametrixWeakEndpoint hClip : Measure (E d))
      (parametrixProgramProbability d n eta eta h hh gamma0 hg0
        (correctorClippedField s eta R force score) hfield : Measure (E d))≤(1/2:ℝ)^(n+1) at hparam
    simpa only [← hout] using hparam
  let : IsProbabilityMeasure μC:=hClip.brownian.probability
  let : IsProbabilityMeasure μP:=hPerturb.brownian.probability
  let : IsProbabilityMeasure (μC.map ZC):=(Measure.isProbabilityMeasure_map_iff hClip.measurable.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μP.map ZP):=(Measure.isProbabilityMeasure_map_iff hPerturb.measurable.aemeasurable).mpr inferInstance
  let t : Icc (0:ℝ) h:=⟨h,hh,le_rfl⟩
  let ev : VectorPath 0 h (Fin d) → E d:=fun w => w t
  have hev : Measurable ev:=ContinuousMap.measurable_eval t
  have heC : (μC.map ZC).map ev=(parametrixWeakEndpoint hClip : Measure (E d)):=by
    rw [Measure.map_map hev hClip.measurable]
    rfl
  have heP : (μP.map ZP).map ev=(parametrixWeakEndpoint hPerturb : Measure (E d)):=by
    rw [Measure.map_map hev hPerturb.measurable]
    rfl
  have hpath : SqrtDiffusion.totalVariationDistance (μP.map ZP) (μC.map ZC)≤(2:ℝ)^(-p):=
    (SqrtDiffusion.totalVariationDistance_comm _ _).trans_le (A.sharp hClip hPerturb).2
  have hproj:=SqrtDiffusion.totalVariationDistance_map_le (μP.map ZP) (μC.map ZC) ev hev
  have hEnd : SqrtDiffusion.totalVariationDistance (parametrixWeakEndpoint hPerturb : Measure (E d))
      (parametrixWeakEndpoint hClip : Measure (E d))≤(2:ℝ)^(-p) := by
    simpa only [heC,heP] using hproj.trans hpath
  refine (SqrtDiffusion.totalVariationDistance_triangle _ (parametrixWeakEndpoint hClip : Measure (E d)) _).trans ?_
  calc
    _≤(2:ℝ)^(-p)+(2:ℝ)^(-p):=add_le_add hEnd (hparam'.trans htail)
    _=(2:ℝ)^(1-p) := by
      rw [show 1-p=1+(-p) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
      ring

end SqrtDiffusion.CurrentUpper
