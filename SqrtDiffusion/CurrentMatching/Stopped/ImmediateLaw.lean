import SqrtDiffusion.CurrentMatching.Stopped.Boundary

/-! Boundary or exterior starts give an actual Dirac frozen law and zero
stopped energy, directly from the original weak initial condition. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {h eta R : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
variable {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}

theorem weak_frozen_law_immediate (hR : 0<R) (hOutside : R≤‖x‖)
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    (Q.map X).map (physicalFreeze hh R)=Measure.dirac (ContinuousMap.const (Icc 0 h) x) := by
  let : IsProbabilityMeasure Q:=hsol.brownian.probability
  rw [Measure.map_map (measurable_physicalFreeze hh hR) hsol.measurable]
  have hAE : (physicalFreeze hh R ∘ X)=ᵐ[Q] (fun _ => ContinuousMap.const (Icc 0 h) x) := by
    filter_upwards [hsol.initial] with omega hInit
    change physicalFreeze hh R (X omega)=_
    rw [physicalFreeze_immediate hh hR (X omega) (by rw [hInit]; exact hOutside),hInit]
  rw [Measure.map_congr hAE,Measure.map_const,measure_univ,one_smul]

theorem weak_stopped_energy_immediate (hR : 0<R) (hOutside : R≤‖x‖)
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X)
    (f₁ f₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    (∫ w,physicalStoppedEnergy hh R f₁ f₂ w ∂Q.map X)=0 := by
  have hInitial : ∀ᵐ w ∂Q.map X,w ⟨0,le_rfl,hh⟩=x := by
    apply (ae_map_iff hsol.measurable.aemeasurable
      ((isClosed_eq (continuous_eval_const _) continuous_const).measurableSet)).2
    exact hsol.initial
  have hAE : physicalStoppedEnergy hh R f₁ f₂=ᵐ[Q.map X] (fun _ => (0:ℝ)) := by
    filter_upwards [hInitial] with w hw
    exact physicalStoppedEnergy_immediate hh hR w (by rw [hw]; exact hOutside) f₁ f₂
  rw [integral_congr_ae hAE,integral_zero]

end SqrtDiffusion.CurrentMatching.Stopped
