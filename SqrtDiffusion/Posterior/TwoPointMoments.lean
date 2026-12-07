import SqrtDiffusion.Posterior.TwoPointAssembly
import SqrtDiffusion.Posterior.InterpolationCovariance

/-! # Actual-law weighted moments for two-point interpolation -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Genuine integrability is transported through the actual positive density law. -/
theorem integrable_positiveDensityLaw_iff_weighted
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : Ω → ℝ) (V : Ω → F) (hψmeas : Measurable ψ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ ψ x) :
    Integrable V (positiveDensityLaw μ ψ) ↔ Integrable (fun x => ψ x • V x) μ := by
  unfold positiveDensityLaw
  rw [integrable_withDensity_iff_integrable_smul' hψmeas.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  exact integrable_congr (by
    filter_upwards [hpos] with x hx
    rw [ENNReal.toReal_ofReal hx])

variable {ι : Type*} [Fintype ι]

/-- Every coordinate second moment around a fixed reference is actually integrable. -/
theorem integrable_density_reference_coordinate_product
    (P : Measure Ω) [IsProbabilityMeasure P] (ψ : Ω → ℝ)
    (hP : P = positiveDensityLaw μ ψ) (hψmeas : Measurable ψ)
    (hpos : ∀ x, 0 ≤ ψ x) (Y : Ω → EuclideanSpace ℝ ι) (hY : MemLp Y 2 P)
    (m₀ : EuclideanSpace ℝ ι) (i j : ι) :
    Integrable (fun x => ψ x * ((Y x i - m₀ i) * (Y x j - m₀ j))) μ := by
  have hV : MemLp (fun x => Y x - m₀) 2 P := hY.sub (memLp_const m₀)
  have h := integrable_real_coordinate_products _ hV i j
  rw [hP] at h
  exact (integrable_positiveDensityLaw_iff_weighted ψ _ hψmeas
    (Filter.Eventually.of_forall hpos)).1 h

/-- The actual reference-centered weighted moment is covariance plus its rank-one mean shift. -/
theorem density_reference_secondMoment_eq_covariance_add_mean
    (P : Measure Ω) [IsProbabilityMeasure P] (ψ : Ω → ℝ)
    (hP : P = positiveDensityLaw μ ψ) (hψmeas : Measurable ψ)
    (hpos : ∀ x, 0 ≤ ψ x) (hψ : Integrable ψ μ) (hmass : ∫ x, ψ x ∂μ = 1)
    (Y : Ω → EuclideanSpace ℝ ι) (hYmeas : Measurable Y) (hY : MemLp Y 2 P)
    (m₀ : EuclideanSpace ℝ ι) :
    realWeightedSecondMoment μ ψ (fun x => Y x - m₀) = fun i j =>
      realCenteredSecondMoment P Y i j +
        ((∫ x, Y x ∂P) - m₀) i * ((∫ x, Y x ∂P) - m₀) j := by
  have h := realWeightedSecondMoment_reference_eq_centered_add_rank_one ψ Y m₀ hψmeas
    (Filter.Eventually.of_forall hpos) hψ hmass
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hYmeas)
    (integrable_density_reference_coordinate_product P ψ hP hψmeas hpos Y hY m₀)
  have hlaw : positiveWeightMeasure μ ψ = P := hP.symm
  rw [hlaw, realCoordinateMean_eq_integral Y (hY.integrable (by norm_num))] at h
  exact h

/-- Exact Frobenius control of the actual reference moment, without reference-measure moments. -/
theorem sqrt_density_reference_secondMoment_le_covariance_add_mean_sq
    (P : Measure Ω) [IsProbabilityMeasure P] (ψ : Ω → ℝ)
    (hP : P = positiveDensityLaw μ ψ) (hψmeas : Measurable ψ)
    (hpos : ∀ x, 0 ≤ ψ x) (hψ : Integrable ψ μ) (hmass : ∫ x, ψ x ∂μ = 1)
    (Y : Ω → EuclideanSpace ℝ ι) (hYmeas : Measurable Y) (hY : MemLp Y 2 P)
    (m₀ : EuclideanSpace ℝ ι) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ ψ (fun x => Y x - m₀))) ≤
      Real.sqrt (frobeniusSq (realCenteredSecondMoment P Y)) + ‖(∫ x, Y x ∂P) - m₀‖ ^ 2 := by
  have h := sqrt_weighted_secondMoment_reference_le ψ Y m₀ hψmeas
    (Filter.Eventually.of_forall hpos) hψ hmass
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hYmeas)
    (integrable_density_reference_coordinate_product P ψ hP hψmeas hpos Y hY m₀)
  have hlaw : positiveWeightMeasure μ ψ = P := hP.symm
  rw [hlaw, realCoordinateMean_eq_integral Y (hY.integrable (by norm_num))] at h
  exact h

end SqrtDiffusion.Posterior
