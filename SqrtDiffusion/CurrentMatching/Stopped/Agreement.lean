import SqrtDiffusion.CurrentMatching.Stopped.SourceEntropy

/-! Equal drifts strictly inside the physical ball give equal actual
frozen laws. The exit graph contributes no time energy. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {h R : ℝ}

theorem physicalStoppedEnergy_zero_of_agree (hh : 0≤h) (hR : 0<R)
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hAgree : ∀ t : Icc (0:ℝ) h,∀ y : EuclideanSpace ℝ ι,‖y‖<R → f t y=g t y)
    (w : VectorPath 0 h ι) : physicalStoppedEnergy hh R f g w=0 := by
  let T:=physicalStopTime hh R w
  have hTau : (T : WithTop (Icc 0 h))≤canonicalSpatialExit hh R ((),w) := by
    change (clippedTime hh (canonicalSpatialExit hh R) ((),w) : WithTop (Icc 0 h))≤_
    rw [clippedTime_coe]
    exact min_le_left _ _
  unfold physicalStoppedEnergy
  calc
    _ = ∫ _u in 0..T.val,(0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne T.val] with u hNe hu
      rw [uIoc_of_le T.property.1] at hu
      have huT : u<T.val:=lt_of_le_of_ne hu.2 hNe
      have hu' : u∈Icc (0:ℝ) h:=⟨hu.1.le,hu.2.trans T.property.2⟩
      have hBefore : ((⟨u,hu'⟩ : Icc 0 h) : WithTop (Icc 0 h))<canonicalSpatialExit hh R ((),w) :=
        (WithTop.coe_lt_coe.mpr (show (⟨u,hu'⟩ : Icc 0 h)<T from huT)).trans_le hTau
      have hInside : ‖w ⟨u,hu'⟩‖<R:=canonicalSpatialExit_before hh hR ⟨u,hu'⟩ ((),w) hBefore
      change ‖f u (forcingExtension hh w u)-g u (forcingExtension hh w u)‖^2=0
      rw [forcingExtension_of_mem hh w hu',hAgree ⟨u,hu'⟩ _ hInside,sub_self,norm_zero]
      norm_num
    _ = 0 := by simp

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
variable {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
variable {Q : Measure Ω} {P : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

theorem weak_frozen_laws_eq_of_agree (heta : 0<eta) (hR : 0<R)
    (hfm : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hgm : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => g p.1 p.2))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hAgree : ∀ t : Icc (0:ℝ) h,∀ y : EuclideanSpace ℝ ι,‖y‖<R → f t y=g t y)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x g G P C Y) :
    (Q.map X).map (physicalFreeze hh R)=(P.map Y).map (physicalFreeze hh R) := by
  let : IsProbabilityMeasure Q:=hsolF.brownian.probability
  let : IsProbabilityMeasure P:=hsolG.brownian.probability
  let : IsProbabilityMeasure (Q.map X):=(Measure.isProbabilityMeasure_map_iff hsolF.measurable.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (P.map Y):=(Measure.isProbabilityMeasure_map_iff hsolG.measurable.aemeasurable).2 inferInstance
  have H:=weak_frozen_entropy_relativeBorel heta hR hfm hgm hf hg hsolF hsolG
  simp only [physicalStoppedEnergy_zero_of_agree hh hR f g hAgree,integral_zero,mul_zero,ENNReal.ofReal_zero] at H
  exact klDiv_eq_zero_iff.1 H

end SqrtDiffusion.CurrentMatching.Stopped
