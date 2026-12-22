import DiffusionLower.Revision20261203.PreprocessingProductFamilyAverage

/-! Observe only the real book/data/seed pushforward of an enlarged
history. Its extra latent records are not given to the sampler. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {d N : ℕ} {B H Ω Λ S : Type*} [MeasurableSpace B] [MeasurableSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem productFamily_average_over_latent_history
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (η : Measure H) [IsProbabilityMeasure η]
    (observe : H → ProductFamilyHistory d N B Ω) (hObs : Measurable observe)
    (μ : Measure B) [IsProbabilityMeasure μ] (K : Kernel B (PairData d N × Ω)) [IsMarkovKernel K]
    (hMap : η.map observe=μ ⊗ₘ K)
    (prior : Kernel B (Euc d)) [IsMarkovKernel prior]
    (oracle : B → ProductPositiveQuery d → Euc d)
    (hOracle : Measurable (fun x : B × ProductPositiveQuery d => oracle x.1 x.2))
    (P q : ℝ≥0∞) (α : ℝ) :
    let ν := μ ⊗ₘ K
    let offCost := productFamilyOffCost A oracle
    let onCost := productFamilyFreshCost A F oracle
    let tv := productFamilyTV A F oracle hOracle prior fresh
    (∫⁻ x, offCost x ∂ν)≤P →
    (∫⁻ x, onCost x ∂ν.prod fresh)≤q →
    (∫ x, tv x ∂ν)≤α →
    (∫⁻ x, offCost (observe x) ∂η)≤P ∧
      (∫⁻ x, onCost (observe x.1,x.2) ∂η.prod fresh)≤q ∧
      Integrable (tv ∘ observe) η ∧ (∫ x, tv (observe x) ∂η)≤α := by
  intro ν offCost onCost tv hOff hOn hLoss
  let M := Prod.map observe (id : Λ → Λ)
  have hm : Measurable M := hObs.prodMap measurable_id
  have hLaw : (η.prod fresh).map M=ν.prod fresh := by
    unfold M
    rw [← Measure.map_prod_map _ _ hObs measurable_id,Measure.map_id,hMap]
  have hO : Measurable offCost := productFamilyOffCost_measurable A oracle hOracle
  have hI : Measurable onCost := productFamilyFreshCost_measurable A F oracle hOracle
  have hTV : Integrable tv ν := productFamilyTV_integrable A F oracle hOracle prior fresh ν
  have hTVm : AEStronglyMeasurable tv (η.map observe) := hMap.symm ▸ hTV.aestronglyMeasurable
  refine ⟨?_,?_,(integrable_map_measure hTVm hObs.aemeasurable).1 (hMap.symm ▸ hTV),?_⟩
  · rw [← lintegral_map hO hObs,hMap]
    exact hOff
  · change (∫⁻ x, onCost (M x) ∂η.prod fresh)≤q
    rw [← lintegral_map hI hm,hLaw]
    exact hOn
  · rw [← integral_map hObs.aemeasurable hTVm,hMap]
    exact hLoss

end
end DiffusionLower.Revision20261203
