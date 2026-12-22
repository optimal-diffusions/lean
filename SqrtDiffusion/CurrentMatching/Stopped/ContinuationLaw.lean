import SqrtDiffusion.CurrentMatching.Stopped.Prefix

/-! The original weak law and its bounded same-noise continuation have
the same actual frozen-path law; equality is derived from prefix locality. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
variable {ι : Type*} [Fintype ι] {a b K : ℝ}
variable (hab : a≤b)
variable (Theta : Icc a b → Unit × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hi : ∀ omega,Integrable (fun u => intervalZero Theta u omega) volume)
variable (tau : Unit × VectorPath a b ι → WithTop (Icc a b))
variable (htau : IsStoppingTime (brownianHistoryFiltration hab) tau)
variable (hK : 0≤K) (hb : ∀ t omega,‖stopCoeff tau Theta t omega‖≤K)

theorem freeze_canonicalStoppedContinuation (omega : Unit × VectorPath a b ι) :
    freeze hab tau (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega)=
      freeze hab tau omega :=
  (freeze_congr_of_prefix hab tau htau omega _
    (canonicalStoppedContinuation_prefix hab Theta hTheta hi tau htau hK hb omega)).symm

theorem frozen_weakLaw_eq_stoppedTilt
    (Q : Measure (Unit × VectorPath a b ι))
    (hB : IsFilteredBrownianPath hab (brownianHistoryFiltration hab) Q
      (fun omega => omega.2-progressiveDriftPath Theta hi omega)) :
    Q.map (freeze hab tau)=
      (brownianEndpointTiltedMeasure hab (Measure.dirac ()) (stopCoeff tau Theta)
        (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb 1).map (freeze hab tau) := by
  rw [← canonicalStoppedContinuation_law hab Theta hTheta hi tau htau hK hb Q hB,
    Measure.map_map (measurable_freeze hab tau htau)
      (measurable_canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb)]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun omega => (freeze_canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega).symm

end SqrtDiffusion.CurrentMatching.Stopped
