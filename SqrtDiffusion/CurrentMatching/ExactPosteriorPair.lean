import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Deterministic-estimator small-ball bounds also control two independent
posterior draws. Randomization is joint in the public transcript and is
integrated only after applying the bound to each deterministic seed slice. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactPosteriorPair
variable {H U W : Type*} [MeasurableSpace H] [MeasurableSpace U] [MeasurableSpace W]

theorem randomized_estimator_small_ball (μ : Measure (H × U)) [SFinite μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (D : Set (U × U)) (hD : MeasurableSet D) (a : H × W → U) (ha : Measurable a) {η : ℝ≥0∞}
    (hbound : ∀ b : H → U, Measurable b → μ {p | (p.2,b p.1) ∈ D} ≤ η) :
    (μ.prod ν) {p | (p.1.2,a (p.1.1,p.2)) ∈ D} ≤ η := by
  have hs : MeasurableSet {p : (H × U) × W | (p.1.2,a (p.1.1,p.2)) ∈ D} :=
    hD.preimage ((measurable_snd.comp measurable_fst).prodMk
      (ha.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  rw [Measure.prod_apply_symm hs]
  calc
    _ ≤ ∫⁻ _ : W, η ∂ν := by
      apply lintegral_mono
      intro w
      exact hbound (fun h => a (h,w)) (ha.comp measurable_prodMk_right)
    _ = _ := by simp

theorem represented_posterior_pair_small_ball (ρ : Measure H) [SFinite ρ]
    (κ : Kernel H U) [IsMarkovKernel κ] (ν : Measure W) [IsProbabilityMeasure ν]
    (F : H × W → U) (hF : Measurable F)
    (hrep : ∀ h, ν.map (fun w => F (h,w)) = κ h)
    (D : Set (U × U)) (hD : MeasurableSet D) {η : ℝ≥0∞}
    (hbound : ∀ b : H → U, Measurable b → (ρ.compProd κ) {p | (p.2,b p.1) ∈ D} ≤ η) :
    (ρ.compProd (κ ×ₖ κ)) {p | p.2 ∈ D} ≤ η := by
  have hrandom := randomized_estimator_small_ball (ρ.compProd κ) ν D hD F hF hbound
  have hs : MeasurableSet {p : (H × U) × W | (p.1.2,F (p.1.1,p.2)) ∈ D} :=
    hD.preimage ((measurable_snd.comp measurable_fst).prodMk
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hg : Measurable (fun p : H × U => ν {w | (p.2,F (p.1,w)) ∈ D}) :=
    measurable_measure_prodMk_left hs
  have he : (ρ.compProd (κ ×ₖ κ)) {p | p.2 ∈ D} =
      ((ρ.compProd κ).prod ν) {p | (p.1.2,F (p.1.1,p.2)) ∈ D} := by
    have hpair : MeasurableSet {p : H × (U × U) | p.2 ∈ D} := hD.preimage measurable_snd
    rw [Measure.compProd_apply hpair,Measure.prod_apply hs]
    change (∫⁻ h, ((κ ×ₖ κ) h) D ∂ρ) =
      ∫⁻ p : H × U, ν {w | (p.2,F (p.1,w)) ∈ D} ∂ρ.compProd κ
    rw [Measure.lintegral_compProd hg]
    apply lintegral_congr
    intro h
    rw [Kernel.prod_apply,Measure.prod_apply hD]
    apply lintegral_congr
    intro u
    have hFh : Measurable (fun w => F (h,w)) := hF.comp measurable_prodMk_left
    have hDu : MeasurableSet (Prod.mk u ⁻¹' D) := measurable_prodMk_left hD
    rw [← hrep h,Measure.map_apply hFh hDu]
    rfl
  exact he ▸ hrandom

theorem posterior_pair_small_ball [Nonempty U] [StandardBorelSpace U]
    (ρ : Measure H) [SFinite ρ] (κ : Kernel H U) [IsMarkovKernel κ]
    (D : Set (U × U)) (hD : MeasurableSet D) {η : ℝ≥0∞}
    (hbound : ∀ b : H → U, Measurable b → (ρ.compProd κ) {p | (p.2,b p.1) ∈ D} ≤ η) :
    (ρ.compProd (κ ×ₖ κ)) {p | p.2 ∈ D} ≤ η := by
  obtain ⟨F,hF,hrep⟩ := κ.exists_measurable_map_eq_unitInterval
  exact represented_posterior_pair_small_ball ρ κ (volume : Measure unitInterval)
    (Function.uncurry F) hF hrep D hD hbound

end SqrtDiffusion.CurrentMatching.ExactPosteriorPair
