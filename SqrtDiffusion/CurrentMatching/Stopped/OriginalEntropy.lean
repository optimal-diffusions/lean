import SqrtDiffusion.CurrentMatching.Stopped.CanonicalEntropy
import SqrtDiffusion.CurrentMatching.Stopped.PhysicalEnergyMeasurable
import SqrtDiffusion.CurrentMatching.Stopped.CapBounds

/-! Literal stopped entropy for original weak additive diffusions on
arbitrary filtered spaces. Spatial exit and energy are in physical units. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {h eta R : ℝ} {x : EuclideanSpace ℝ ι}
variable {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
variable {Q : Measure Ω} {P : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

set_option maxHeartbeats 2000000 in
theorem weak_frozen_entropy_pos (hh : 0<h) (heta : 0<eta) (hR : 0<R)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hsolF : IsWeakAdditiveSolution hh.le eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh.le eta x g G P C Y) :
    klDiv ((Q.map X).map (physicalFreeze hh.le R)) ((P.map Y).map (physicalFreeze hh.le R))=
      ENNReal.ofReal ((1/(4*eta))*∫ w,physicalStoppedEnergy hh.le R f g w ∂Q.map X) := by
  let Qc:=Q.map (fun omega => ((),normalizedWeakSolutionPath eta x X omega))
  let Pc:=P.map (fun omega => ((),normalizedWeakSolutionPath eta x Y omega))
  let ThetaF:=canonicalDriftCoefficient (h:=h) eta x f
  let ThetaG:=canonicalDriftCoefficient (h:=h) eta x g
  let rawTau:=physicalExit (H:=Unit) hh.le eta x R
  let T:=clippedTime hh.le rawTau
  let tau:=finiteTau T
  have hRaw:=isStoppingTime_physicalExit (H:=Unit) hh.le eta x hR
  have hTau : IsStoppingTime (brownianHistoryFiltration hh.le) tau:=isStoppingTime_clippedTime hh.le rawTau hRaw
  have hThetaF:=isProgressive_canonicalDriftCoefficient hh.le eta x f hfm
  have hThetaG:=isProgressive_canonicalDriftCoefficient hh.le eta x g hgm
  let hiF:=integrable_canonicalDriftCoefficient hh.le eta x f hfm hf
  let hiG:=integrable_canonicalDriftCoefficient hh.le eta x g hgm hg
  have hBF:=hsolF.canonical_filteredBrownian hh.le eta heta x f hfm hf
  have hBG:=hsolG.canonical_filteredBrownian hh.le eta heta x g hgm hg
  let : IsProbabilityMeasure Qc:=hBF.probability
  let : IsProbabilityMeasure Pc:=hBG.probability
  obtain ⟨K₁,hK₁,hbRawF⟩:=physical_stop_drift_bound hh.le x hf hR (eta:=eta)
  obtain ⟨K₂,hK₂,hbRawG⟩:=physical_stop_drift_bound hh.le x hg hR (eta:=eta)
  have hbF:=norm_stopCoeff_clipped_le hh.le rawTau ThetaF hK₁ hbRawF
  have hbG:=norm_stopCoeff_clipped_le hh.le rawTau ThetaG hK₂ hbRawG
  have hKL:=canonical_frozen_entropy hh T hTau ThetaF ThetaG hThetaF hThetaG hiF hiG
    hK₁ hK₂ hbF hbG Qc Pc hBF hBG
  let e:=physicalPathEquiv (a:=0) (b:=h) eta heta x
  have hMap (M : Measure (Unit × VectorPath 0 h ι)) :
      (M.map (freeze hh.le tau)).map e=(M.map e).map (physicalFreeze hh.le R) := by
    rw [Measure.map_map e.measurable (measurable_freeze hh.le tau hTau),
      Measure.map_map (measurable_physicalFreeze hh.le hR) e.measurable]
    congr 1
  have hQmap : Qc.map e=Q.map X := by
    rw [Measure.map_map e.measurable (measurable_const.prodMk hsolF.measurable_normalizedPath)]
    congr 1
    funext omega
    exact canonicalStatePath_normalized eta heta x X omega
  have hPmap : Pc.map e=P.map Y := by
    rw [Measure.map_map e.measurable (measurable_const.prodMk hsolG.measurable_normalizedPath)]
    congr 1
    funext omega
    exact canonicalStatePath_normalized eta heta x Y omega
  have hEphys:=measurable_physicalStoppedEnergy hh.le heta x hR f g hfm hgm
  have hEnergy : (∫ omega,stoppedEnergy (τ:=tau) ThetaF ThetaG omega ∂Qc)=
      (1/(2*eta))*∫ w,physicalStoppedEnergy hh.le R f g w ∂Q.map X := by
    calc
      _=∫ omega,(1/(2*eta))*physicalStoppedEnergy hh.le R f g (e omega) ∂Qc := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (stoppedEnergy_physical_scale hh.le heta x R f g)
      _=(1/(2*eta))*∫ omega,physicalStoppedEnergy hh.le R f g (e omega) ∂Qc := integral_const_mul _ _
      _=_ := by rw [← integral_map e.measurable.aemeasurable hEphys.aestronglyMeasurable,hQmap]
  calc
    _=klDiv (Qc.map (freeze hh.le tau)) (Pc.map (freeze hh.le tau)) := by
      have H:=klDiv_map_measurableEquiv (Qc.map (freeze hh.le tau)) (Pc.map (freeze hh.le tau)) e
      rw [hMap,hMap,hQmap,hPmap] at H
      exact H
    _=ENNReal.ofReal (1/2*∫ omega,stoppedEnergy (τ:=tau) ThetaF ThetaG omega ∂Qc) := hKL
    _=_ := by rw [hEnergy]; congr 1; field_simp; ring

end SqrtDiffusion.CurrentMatching.Stopped
