import DiffusionLower.Revision20261203.PreprocessingSinePhysicalRate

/-! Physical conditional TV is measurable and integrable for every
actual program and fresh-seed law. These facts do not require any
external measurability hypothesis on the stored state. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 450000

namespace SineExperiment
variable {r k N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]
variable (E : SineExperiment r k N Ω S)

def physicalTargetKernel (δ : ℝ) : Kernel (SineHistory r k N Ω) (Euc (r+1)) :=
  ⟨fun p => smoothed (E.prior p.2) δ,
    (measurable_of_countable (fun b : SineBooks r k => smoothed (E.prior b) δ)).comp measurable_snd⟩

theorem physicalTargetKernel_markov (δ : ℝ) (hh : 0<E.mask) :
    IsMarkovKernel (E.physicalTargetKernel δ) := by
  refine ⟨fun p => ?_⟩
  let _ : IsProbabilityMeasure (E.prior p.2) := physicalSinePrior_probability hh _ _
  exact isProbabilityMeasure_smoothed (E.prior p.2) δ

def physicalOutputKernel (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] : Kernel (SineHistory r k N Ω) (Euc (r+1)) :=
  ⟨E.physicalQ A F fresh, by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hG := measurable_measure_prodMk_left (ν:=fresh) ((E.outputPhysical_measurable A F) hs)
    have he (p : SineHistory r k N Ω) :
        E.physicalQ A F fresh p s=fresh (Prod.mk p ⁻¹' (E.outputPhysical A F ⁻¹' s)) :=
      Measure.map_apply ((E.outputPhysical_measurable A F).comp measurable_prodMk_left) hs
    simp_rw [he]
    exact hG⟩

instance physicalOutputKernel_markov (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] : IsMarkovKernel (E.physicalOutputKernel A F fresh) :=
  ⟨E.physicalQ_probability A F fresh⟩

theorem physicalTV_integrable (hh : 0<E.mask) (δ : ℝ) (A : SinePhysicalOffline r N Ω S)
    (F : SinePhysicalFresh r N S Λ) (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (ν : Measure (SineHistory r k N Ω)) [IsFiniteMeasure ν] :
    Integrable (E.physicalTV hh δ A F fresh) ν := by
  let _ := E.physicalTargetKernel_markov δ hh
  exact integrable_conditional_TV_kernel ν (E.physicalTargetKernel δ) (E.physicalOutputKernel A F fresh)

end SineExperiment
end
end DiffusionLower.Revision20261203
