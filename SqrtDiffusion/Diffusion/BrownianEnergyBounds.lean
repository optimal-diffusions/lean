import SqrtDiffusion.Diffusion.BrownianFiniteRefinement

/-! # Genuine bounded-field energy on the original labelled Brownian experiment -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "Ω" => H × VectorPath a b ι
local notation "E" => EuclideanSpace ℝ ι

/-- Actual time-integrated squared coefficient norm. -/
def brownianFieldEnergy (Theta : ℝ → Ω → E) (ω : Ω) : ℝ :=
  ∫ u in Icc a b, ‖Theta u ω‖ ^ 2

/-- Every time section has genuine square integrability. -/
theorem integrableOn_brownianField_norm_sq
    (Theta : ℝ → Ω → E)
    (hTheta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω‖ ≤ K)
    (ω : Ω) :
    IntegrableOn (fun u => ‖Theta u ω‖ ^ 2) (Icc a b) := by
  apply Integrable.of_mem_Icc 0 (K ^ 2)
    (((hTheta.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aemeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact ⟨sq_nonneg _, (sq_le_sq₀ (norm_nonneg _) hK).2 (hbound u hu ω)⟩


/-- Joint square integrability on the same time-first spacetime measure. -/
theorem integrable_brownianField_norm_sq
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : ℝ → Ω → E)
    (hTheta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω‖ ≤ K) :
    Integrable (fun z : ℝ × Ω => ‖Theta z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) := by
  have hsupport : ∀ᵐ z : ℝ × Ω ∂((volume.restrict (Icc a b)).prod
      (μ.prod (vectorPathLaw hab ι))), z.1 ∈ Icc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).2
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact Filter.Eventually.of_forall (fun _ => hu)
  apply Integrable.of_mem_Icc 0 (K ^ 2) ((hTheta.norm.pow_const 2).aemeasurable)
  filter_upwards [hsupport] with z hz
  exact ⟨sq_nonneg _, (sq_le_sq₀ (norm_nonneg _) hK).2 (hbound z.1 hz z.2)⟩


/-- Actual time-integrated energy is genuinely integrable in the original law. -/
theorem integrable_brownianFieldEnergy
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : ℝ → Ω → E)
    (hTheta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω‖ ≤ K) :
    Integrable (brownianFieldEnergy Theta) (μ.prod (vectorPathLaw hab ι)) := by
  exact (integrable_brownianField_norm_sq hab μ Theta hTheta K hK hbound).integral_prod_right


/-- Pointwise, hence also almost-sure, energy bounds. -/
theorem brownianFieldEnergy_bounds
    (hab : a ≤ b)
    (Theta : ℝ → Ω → E)
    (hTheta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω‖ ≤ K)
    (ω : Ω) :
    0 ≤ brownianFieldEnergy Theta ω ∧
      brownianFieldEnergy Theta ω ≤ K ^ 2 * (b - a) := by
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  have hi := integrableOn_brownianField_norm_sq Theta hTheta K hK hbound ω
  have hle : (∫ u in Icc a b, ‖Theta u ω‖ ^ 2) ≤ ∫ _u in Icc a b, K ^ 2 := by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (sq_le_sq₀ (norm_nonneg _) hK).2 (hbound u hu ω)
  calc
    brownianFieldEnergy Theta ω ≤ ∫ _u in Icc a b, K ^ 2 := hle
    _ = K ^ 2 * (b - a) := by
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
        Real.volume_real_Icc_of_le hab, mul_comm]

end SqrtDiffusion.Diffusion
