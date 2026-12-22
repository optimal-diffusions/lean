import SqrtDiffusion.CurrentUpper.SourceAuxiliaryEnergy
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Exact reverse-to-auxiliary KL on arbitrary original weak spaces. The
bound is in the original exact-path score energy, without predictor gates. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Corrector.November SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
variable {L ΩF ΩB : Type*} [MeasurableSpace L] [MeasurableSpace ΩF] [MeasurableSpace ΩB]
variable {d : ℕ} {h eta : ℝ} {hh : 0≤h}
local notation "X" => EuclideanSpace ℝ (Fin d)
variable {FF : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩF)}
variable {FB : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩB)}
variable {muF : Measure ΩF} {muB : Measure ΩB}
variable {BF ZF : ΩF → VectorPath 0 h (Fin d)} {BB ZB : ΩB → VectorPath 0 h (Fin d)}

set_option maxHeartbeats 800000 in
theorem sourceAuxiliary_path_KL (prior : Measure X) [IsProbabilityMeasure prior]
    {D R : ℝ} (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0<eta) (hR : 0≤R) (s : ℝ) (force : L → ℝ → X)
    (hf : Measurable (fun p : L×Icc (0:ℝ) h => force p.1 p.2))
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (l : L) (x : X)
    (hF : IsWeakAdditiveSolution hh eta x (fun t y => reverseDrift prior eta (s+t) y) FF muF BF ZF)
    (hB : IsWeakAdditiveSolution hh eta x (sourceAuxiliaryDrift prior s eta R force score l) FB muB BB ZB) :
    klDiv (muF.map ZF) (muB.map ZB)≤
      ENNReal.ofReal (1/(4*eta))*ENNReal.ofReal ((1+eta)^2)*
        ∫⁻ w,pathDriftEnergy (fun t y => SqrtDiffusion.Oracle.normalizedField score (s+t) y)
          (fun t y => Channel.posteriorMean prior (s+t) y) w ∂muF.map ZF:=by
  have hpair : Measurable (fun p : Icc (0:ℝ) h×X => (s+(p.1:ℝ),p.2)):=
    (measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
  have hraw:=(continuous_reverseDrift_joint prior (memLp_prior_of_nn_moment prior hm) eta).measurable.comp hpair
  have hfm : Measurable (fun p : Icc (0:ℝ) h×X => reverseDrift prior eta (s+p.1) p.2):=hraw
  have hinc : Measurable (fun p : Icc (0:ℝ) h×X => ((l,p.1),p.2)):=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hbm:= (measurable_sourceAuxiliaryDrift prior hm s eta R h force hf score hs).comp hinc
  have hbase:=localExactDrift_locallyBounded prior hm s eta h
  have hbLocal : IsLocallyBoundedDrift h (sourceAuxiliaryDrift prior s eta R force score l):=
    locallyBounded_add_bounded hbase
      (clippingExtraDrift R
        (scoreResidual eta (force l) (fun t z => Channel.posteriorMean prior (s+t) z))
        (scoreResidual eta (force l) (fun t z => SqrtDiffusion.Oracle.normalizedField score (s+t) z)))
      (2*R) (by positivity) (fun t y => clippingExtraDrift_bound hR _ _ t y)
  have H:=drift_comparison_weak_solutions_relativeBorel heta hfm hbm hbase hbLocal hF hB
  calc
    _≤ENNReal.ofReal (1/(4*eta))*(∫⁻ w,
        ENNReal.ofReal ((1+eta)^2)*pathDriftEnergy
          (fun t y => SqrtDiffusion.Oracle.normalizedField score (s+t) y)
          (fun t y => Channel.posteriorMean prior (s+t) y) w ∂muF.map ZF):=
      H.trans (mul_le_mul' le_rfl (lintegral_mono (sourceAuxiliaryDrift_energy_le prior heta.le hR s force score l)))
    _=_:=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]

theorem sourceAuxiliary_endpoint_KL (prior : Measure X) [IsProbabilityMeasure prior]
    {D R : ℝ} (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0<eta) (hR : 0≤R) (s : ℝ) (force : L → ℝ → X)
    (hf : Measurable (fun p : L×Icc (0:ℝ) h => force p.1 p.2))
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (l : L) (x : X)
    (hF : IsWeakAdditiveSolution hh eta x (fun t y => reverseDrift prior eta (s+t) y) FF muF BF ZF)
    (hB : IsWeakAdditiveSolution hh eta x (sourceAuxiliaryDrift prior s eta R force score l) FB muB BB ZB) :
    klDiv (muF.map (fun w => ZF w ⟨h,hh,le_rfl⟩)) (muB.map (fun w => ZB w ⟨h,hh,le_rfl⟩))≤
      ENNReal.ofReal (1/(4*eta))*ENNReal.ofReal ((1+eta)^2)*
        ∫⁻ w,pathDriftEnergy (fun t y => SqrtDiffusion.Oracle.normalizedField score (s+t) y)
          (fun t y => Channel.posteriorMean prior (s+t) y) w ∂muF.map ZF:=by
  have : IsProbabilityMeasure muF:=hF.brownian.probability
  have : IsProbabilityMeasure muB:=hB.brownian.probability
  have H:=klDiv_map_le (muF.map ZF) (muB.map ZB) (ContinuousMap.measurable_eval ⟨h,hh,le_rfl⟩)
  rw [Measure.map_map (ContinuousMap.measurable_eval _) hF.measurable,
    Measure.map_map (ContinuousMap.measurable_eval _) hB.measurable] at H
  exact H.trans (sourceAuxiliary_path_KL prior hm heta hR s force hf score hs l x hF hB)

end SqrtDiffusion.CurrentUpper
