import SqrtDiffusion.CurrentMatching.Stopped.OriginalEntropy
import SqrtDiffusion.CurrentMatching.Stopped.Boundary
import SqrtDiffusion.Diffusion.RelativeBorelWeakDrift

/-! The full finite-interval source equality needs only relative Borel
measurability. The original physical weak solutions are retained exactly. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {h eta R : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
variable {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
variable {Q : Measure Ω} {P : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

theorem weak_frozen_entropy (heta : 0<eta) (hR : 0<R)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x g G P C Y) :
    klDiv ((Q.map X).map (physicalFreeze hh R)) ((P.map Y).map (physicalFreeze hh R))=
      ENNReal.ofReal ((1/(4*eta))*∫ w,physicalStoppedEnergy hh R f g w ∂Q.map X) := by
  by_cases hpos : 0<h
  · exact weak_frozen_entropy_pos hpos heta hR hfm hgm hf hg hsolF hsolG
  · have hZero : h=0:=by linarith
    subst h
    let : IsProbabilityMeasure Q:=hsolF.brownian.probability
    let : IsProbabilityMeasure P:=hsolG.brownian.probability
    have hQ : Q.map X=Measure.dirac (ContinuousMap.const (Icc (0:ℝ) 0) x) := by
      have hAE : X=ᵐ[Q] (fun _ => ContinuousMap.const (Icc (0:ℝ) 0) x) := by
        filter_upwards [hsolF.initial] with omega hInit
        apply ContinuousMap.ext
        intro t
        have ht : t=(⟨0,le_rfl,hh⟩ : Icc (0:ℝ) 0) := by
          apply Subtype.ext
          linarith [t.property.1,t.property.2]
        simpa only [ht,ContinuousMap.const_apply] using hInit
      rw [Measure.map_congr hAE,Measure.map_const,measure_univ,one_smul]
    have hP : P.map Y=Measure.dirac (ContinuousMap.const (Icc (0:ℝ) 0) x) := by
      have hAE : Y=ᵐ[P] (fun _ => ContinuousMap.const (Icc (0:ℝ) 0) x) := by
        filter_upwards [hsolG.initial] with omega hInit
        apply ContinuousMap.ext
        intro t
        have ht : t=(⟨0,le_rfl,hh⟩ : Icc (0:ℝ) 0) := by
          apply Subtype.ext
          linarith [t.property.1,t.property.2]
        simpa only [ht,ContinuousMap.const_apply] using hInit
      rw [Measure.map_congr hAE,Measure.map_const,measure_univ,one_smul]
    rw [hQ,hP]
    have hEnergy : physicalStoppedEnergy hh R f g=(fun _ : VectorPath 0 0 ι => (0:ℝ)) :=
      funext fun w => physicalStoppedEnergy_singleton w f g
    rw [hEnergy,integral_zero,mul_zero,ENNReal.ofReal_zero]
    exact klDiv_self _

theorem physicalStoppedEnergy_intervalDriftExtension (hh : 0≤h) (R : ℝ)
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w : VectorPath 0 h ι) :
    physicalStoppedEnergy hh R (intervalDriftExtension (h:=h) f) (intervalDriftExtension (h:=h) g) w=
      physicalStoppedEnergy hh R f g w := by
  unfold physicalStoppedEnergy
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (physicalStopTime hh R w).property.1] at hu
  have hu' : u∈Icc (0:ℝ) h:=⟨hu.1,hu.2.trans (physicalStopTime hh R w).property.2⟩
  change ‖intervalDriftExtension (h:=h) f u (forcingExtension hh w u)-intervalDriftExtension (h:=h) g u (forcingExtension hh w u)‖^2=
    ‖f u (forcingExtension hh w u)-g u (forcingExtension hh w u)‖^2
  rw [intervalDriftExtension_of_mem f ⟨u,hu'⟩,intervalDriftExtension_of_mem g ⟨u,hu'⟩]

theorem weak_frozen_entropy_relativeBorel (heta : 0<eta) (hR : 0<R)
    (hfm : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hgm : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => g p.1 p.2))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x g G P C Y) :
    klDiv ((Q.map X).map (physicalFreeze hh R)) ((P.map Y).map (physicalFreeze hh R))=
      ENNReal.ofReal ((1/(4*eta))*∫ w,physicalStoppedEnergy hh R f g w ∂Q.map X) := by
  have H:=weak_frozen_entropy heta hR (measurable_intervalDriftExtension f hfm)
    (measurable_intervalDriftExtension g hgm) hf.with_intervalDriftExtension hg.with_intervalDriftExtension
    hsolF.with_intervalDriftExtension hsolG.with_intervalDriftExtension
  simpa only [physicalStoppedEnergy_intervalDriftExtension] using H

end SqrtDiffusion.CurrentMatching.Stopped
