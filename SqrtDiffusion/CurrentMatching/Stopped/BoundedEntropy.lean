import SqrtDiffusion.CurrentMatching.Stopped.RecoveryLaw
import SqrtDiffusion.CurrentMatching.Stopped.DriftFreeze
import SqrtDiffusion.CurrentMatching.Stopped.EntropyRecovery
import SqrtDiffusion.Algorithm.V3CorrectorTwoTilt

/-! Stopping loses no relative entropy between bounded progressive
coefficients that vanish after the same finite canonical stopping time.
The common continuation law is proved from Brownian independence. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian ProgressiveAverage
variable {ι : Type*} [Fintype ι] {a b K₁ K₂ : ℝ}

set_option maxHeartbeats 1200000 in
theorem bounded_frozen_entropy (hab : a<b)
    (T : Unit × VectorPath a b ι → Icc a b)
    (hT : IsStoppingTime (brownianHistoryFiltration hab.le) (finiteTau T))
    (Theta₁ Theta₂ : Icc a b → Unit × VectorPath a b ι → EuclideanSpace ℝ ι)
    (h₁ : IsProgressive (brownianHistoryFiltration hab.le) Theta₁)
    (h₂ : IsProgressive (brownianHistoryFiltration hab.le) Theta₂)
    (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hb₁ : ∀ t omega,‖Theta₁ t omega‖≤K₁) (hb₂ : ∀ t omega,‖Theta₂ t omega‖≤K₂)
    (hAfter₁ : ∀ t omega,T omega≤t → Theta₁ t omega=0)
    (hAfter₂ : ∀ t omega,T omega≤t → Theta₂ t omega=0) :
    let Q₁:=brownianEndpointTiltedMeasure hab.le (Measure.dirac ()) Theta₁ h₁ hK₁ hb₁ 1
    let Q₂:=brownianEndpointTiltedMeasure hab.le (Measure.dirac ()) Theta₂ h₂ hK₂ hb₂ 1
    klDiv (Q₁.map (freeze hab.le (finiteTau T))) (Q₂.map (freeze hab.le (finiteTau T)))=
      ENNReal.ofReal (1/2*∫ omega,
        brownianFieldEnergy (intervalZero (fun t omega => Theta₁ t omega-Theta₂ t omega)) omega ∂Q₁) := by
  intro Q₁ Q₂
  let B₁:=brownianCompensatedPath hab.le Theta₁ h₁ hK₁ hb₁ 1
  let B₂:=brownianCompensatedPath hab.le Theta₂ h₂ hK₂ hb₂ 1
  have hB₁:=isFilteredBrownianPath_compensated hab.le (Measure.dirac ()) Theta₁ h₁ hK₁ hb₁ 1
  have hB₂:=isFilteredBrownianPath_compensated hab.le (Measure.dirac ()) Theta₂ h₂ hK₂ hb₂ 1
  let : IsProbabilityMeasure Q₁:=hB₁.probability
  let : IsProbabilityMeasure Q₂:=hB₂.probability
  have hRec₁:=continuationKernel_recovers hab T hT Q₁ B₁ hB₁
    (Filter.Eventually.of_forall (reconstruct_freeze_compensated hab.le T Theta₁ h₁ hK₁ hb₁ hAfter₁ hT))
  have hRec₂:=continuationKernel_recovers hab T hT Q₂ B₂ hB₂
    (Filter.Eventually.of_forall (reconstruct_freeze_compensated hab.le T Theta₂ h₂ hK₂ hb₂ hAfter₂ hT))
  rw [klDiv_map_eq_of_common_recovery Q₁ Q₂ (freeze hab.le (finiteTau T))
    (measurable_freeze hab.le (finiteTau T) hT) (continuationKernel hab.le (finiteTau T) hT) hRec₁ hRec₂]
  exact (brownianEndpointTiltedMeasure_two_tilt_kl hab.le (Measure.dirac ()) Theta₁ Theta₂ h₁ h₂ hK₁ hK₂ hb₁ hb₂).2

end SqrtDiffusion.CurrentMatching.Stopped
