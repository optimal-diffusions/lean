import SqrtDiffusion.CurrentMatching.Stopped.BoundedEntropy
import SqrtDiffusion.CurrentMatching.Stopped.ContinuationLaw
import SqrtDiffusion.CurrentMatching.Stopped.StoppedEnergy

/-! Exact entropy of the actual frozen original weak laws, for locally
bounded coefficients before one common finite stop. No original-law
agreement or finite unstopped energy is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
variable {ι : Type*} [Fintype ι] {a b K₁ K₂ : ℝ}

set_option maxHeartbeats 1600000 in
theorem canonical_frozen_entropy (hab : a<b)
    (T : Unit × VectorPath a b ι → Icc a b)
    (hT : IsStoppingTime (brownianHistoryFiltration hab.le) (finiteTau T))
    (Theta₁ Theta₂ : Icc a b → Unit × VectorPath a b ι → EuclideanSpace ℝ ι)
    (h₁ : IsProgressive (brownianHistoryFiltration hab.le) Theta₁)
    (h₂ : IsProgressive (brownianHistoryFiltration hab.le) Theta₂)
    (hi₁ : ∀ omega,Integrable (fun u => intervalZero Theta₁ u omega) volume)
    (hi₂ : ∀ omega,Integrable (fun u => intervalZero Theta₂ u omega) volume)
    (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hb₁ : ∀ t omega,‖stopCoeff (finiteTau T) Theta₁ t omega‖≤K₁)
    (hb₂ : ∀ t omega,‖stopCoeff (finiteTau T) Theta₂ t omega‖≤K₂)
    (Q₁ Q₂ : Measure (Unit × VectorPath a b ι))
    (hB₁ : IsFilteredBrownianPath hab.le (brownianHistoryFiltration hab.le) Q₁
      (fun omega => omega.2-progressiveDriftPath Theta₁ hi₁ omega))
    (hB₂ : IsFilteredBrownianPath hab.le (brownianHistoryFiltration hab.le) Q₂
      (fun omega => omega.2-progressiveDriftPath Theta₂ hi₂ omega)) :
    klDiv (Q₁.map (freeze hab.le (finiteTau T))) (Q₂.map (freeze hab.le (finiteTau T)))=
      ENNReal.ofReal (1/2*∫ omega,stoppedEnergy (τ:=finiteTau T) Theta₁ Theta₂ omega ∂Q₁) := by
  classical
  let psi₁:=stopCoeff (finiteTau T) Theta₁
  let psi₂:=stopCoeff (finiteTau T) Theta₂
  let hpsi₁:=isProgressive_stopCoeff _ (finiteTau T) hT Theta₁ h₁
  let hpsi₂:=isProgressive_stopCoeff _ (finiteTau T) hT Theta₂ h₂
  let P₁:=brownianEndpointTiltedMeasure hab.le (Measure.dirac ()) psi₁ hpsi₁ hK₁ hb₁ 1
  let P₂:=brownianEndpointTiltedMeasure hab.le (Measure.dirac ()) psi₂ hpsi₂ hK₂ hb₂ 1
  have hLaw₁ : Q₁.map (freeze hab.le (finiteTau T))=P₁.map (freeze hab.le (finiteTau T)) :=
    frozen_weakLaw_eq_stoppedTilt hab.le Theta₁ h₁ hi₁ (finiteTau T) hT hK₁ hb₁ Q₁ hB₁
  have hLaw₂ : Q₂.map (freeze hab.le (finiteTau T))=P₂.map (freeze hab.le (finiteTau T)) :=
    frozen_weakLaw_eq_stoppedTilt hab.le Theta₂ h₂ hi₂ (finiteTau T) hT hK₂ hb₂ Q₂ hB₂
  have hEnergy : (∫ omega,stoppedEnergy (τ:=finiteTau T) Theta₁ Theta₂ omega ∂P₁)=
      ∫ omega,stoppedEnergy (τ:=finiteTau T) Theta₁ Theta₂ omega ∂Q₁ :=
    integral_stoppedEnergy_freeze_law hab.le (finiteTau T) hT Theta₁ Theta₂ h₁ h₂ P₁ Q₁ hLaw₁.symm
  have hKL:=bounded_frozen_entropy hab T hT psi₁ psi₂ hpsi₁ hpsi₂ hK₁ hK₂ hb₁ hb₂
    (fun t omega ht => by simp only [psi₁,stopCoeff,WithTop.coe_le_coe.mpr ht,ite_true])
    (fun t omega ht => by simp only [psi₂,stopCoeff,WithTop.coe_le_coe.mpr ht,ite_true])
  change klDiv (Q₁.map (freeze hab.le (finiteTau T))) (Q₂.map (freeze hab.le (finiteTau T)))=_
  rw [hLaw₁,hLaw₂]
  have hKL' : klDiv (P₁.map (freeze hab.le (finiteTau T))) (P₂.map (freeze hab.le (finiteTau T)))=
      ENNReal.ofReal (1/2*∫ omega,stoppedEnergy (τ:=finiteTau T) Theta₁ Theta₂ omega ∂P₁) := hKL
  rw [hKL',hEnergy]

end SqrtDiffusion.CurrentMatching.Stopped
