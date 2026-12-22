import SqrtDiffusion.CurrentMatching.Stopped.Prefix

/-! The actual stopped ordinary energy factors through freezing.
Its measurability is obtained from the source progressive coefficients. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

theorem stoppedEnergy_freeze (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau)
    (Theta₁ Theta₂ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (h₁ : IsProgressive (brownianHistoryFiltration hab) Theta₁)
    (h₂ : IsProgressive (brownianHistoryFiltration hab) Theta₂)
    (omega : H × VectorPath a b ι) :
    stoppedEnergy (τ:=tau) Theta₁ Theta₂ (freeze hab tau omega)=stoppedEnergy (τ:=tau) Theta₁ Theta₂ omega := by
  unfold stoppedEnergy brownianFieldEnergy
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    by_cases hu : u∈Icc a b
    · simp only [intervalZero,hu,dite_true,stoppedCoefficient_freeze hab tau htau Theta₁ h₁,
        stoppedCoefficient_freeze hab tau htau Theta₂ h₂]
    · simp only [intervalZero,hu,dite_false]

theorem integral_stoppedEnergy_freeze_law (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau)
    (Theta₁ Theta₂ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (h₁ : IsProgressive (brownianHistoryFiltration hab) Theta₁)
    (h₂ : IsProgressive (brownianHistoryFiltration hab) Theta₂)
    (Q R : Measure (H × VectorPath a b ι))
    (hLaw : Q.map (freeze hab tau)=R.map (freeze hab tau)) :
    (∫ omega,stoppedEnergy (τ:=tau) Theta₁ Theta₂ omega ∂Q)=
      ∫ omega,stoppedEnergy (τ:=tau) Theta₁ Theta₂ omega ∂R := by
  have hE : Measurable (stoppedEnergy (τ:=tau) Theta₁ Theta₂) :=
    (measurable_stoppedEnergy hab htau h₁ h₂).mono htau.measurableSpace_le le_rfl
  have hFreeze:=measurable_freeze hab tau htau
  calc
    _=∫ omega,stoppedEnergy (τ:=tau) Theta₁ Theta₂ omega ∂Q.map (freeze hab tau) := by
      rw [integral_map hFreeze.aemeasurable hE.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun omega => (stoppedEnergy_freeze hab tau htau Theta₁ Theta₂ h₁ h₂ omega).symm)
    _=∫ omega,stoppedEnergy (τ:=tau) Theta₁ Theta₂ omega ∂R.map (freeze hab tau) := by rw [hLaw]
    _=_ := by
      rw [integral_map hFreeze.aemeasurable hE.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun omega => stoppedEnergy_freeze hab tau htau Theta₁ Theta₂ h₁ h₂ omega)

end SqrtDiffusion.CurrentMatching.Stopped
