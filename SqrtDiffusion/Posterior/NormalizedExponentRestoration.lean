import SqrtDiffusion.Posterior.HullInterpolation
import SqrtDiffusion.Posterior.WeightedCovarianceControl

/-! # Exact restoration of a raw exponential through an already normalized factor
Raw integrability and nonzero partition are proved before transferring normalized moments.
-/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Track the nonzero natural partition and every normalization factor explicitly. -/
theorem normalizedDensity_restoration_factors (A B H₀ : Ω → ℂ)
    (hae : H₀ =ᵐ[μ] normalizedDensity μ A) (h1 : (∫ x, H₀ x ∂μ)=1) :
    partition μ A≠0 ∧
    (fun x => A x*B x) =ᵐ[μ] (fun x => partition μ A*(H₀ x*B x)) ∧
    partition μ (fun x => A x*B x)=partition μ A*partition μ (fun x => H₀ x*B x) ∧
    normalizedDensity μ (fun x => H₀ x*B x) =ᵐ[μ] normalizedDensity μ (fun x => A x*B x) := by
  have hPA : partition μ A≠0 := by
    intro hz
    rw [integral_congr_ae hae] at h1
    simp only [normalizedDensity,hz,div_zero,integral_zero] at h1
    exact zero_ne_one h1
  have hf : (fun x => A x*B x) =ᵐ[μ] (fun x => partition μ A*(H₀ x*B x)) := by
    filter_upwards [hae] with x hx
    rw [hx,normalizedDensity]
    field_simp
  have hp := (partition_congr_ae μ hf).trans (partition_const_mul μ _ _)
  have hn := normalizedDensity_congr_ae μ hf
  rw [normalizedDensity_const_mul μ hPA] at hn
  exact ⟨hPA,hf,hp,hn.symm⟩

/-- Genuine restored integrability and partition control imply genuine raw control. -/
theorem integrable_rawWeight_restoration (A B H₀ : Ω → ℂ)
    (hae : H₀ =ᵐ[μ] normalizedDensity μ A) (h1 : (∫ x, H₀ x ∂μ)=1)
    (hint : Integrable (fun x => H₀ x*B x) μ)
    (hne : partition μ (fun x => H₀ x*B x)≠0) :
    Integrable (fun x => A x*B x) μ ∧ partition μ (fun x => A x*B x)≠0 := by
  have hf := normalizedDensity_restoration_factors μ A B H₀ hae h1
  refine ⟨(hint.const_mul (partition μ A)).congr hf.2.1.symm,?_⟩
  rw [hf.2.2.1]
  exact mul_ne_zero hf.1 hne

variable {ι : Type*} [Fintype ι]

/-- Genuine moment certificates transfer across density equality, with target measurability explicit. -/
theorem WeightedCovarianceControl.congr_ae {H G : Ω → ℂ} {Y : Ω → EuclideanSpace ℝ ι}
    {M C : ℝ} (h : WeightedCovarianceControl μ H Y M C)
    (hG : Measurable G) (hae : H =ᵐ[μ] G) : WeightedCovarianceControl μ G Y M C := by
  have hn : (fun x => ‖H x‖) =ᵐ[μ] (fun x => ‖G x‖) := hae.fun_comp norm
  have hmean := complexWeightedMean_congr_ae hae Y
  refine ⟨hG,h.integrable.congr hae,?_,h.abs_integrable.congr hn,?_,?_,?_,?_,?_,?_⟩
  · rw [←integral_congr_ae hae];exact h.normalized
  · rw [←integral_congr_ae hn];exact h.abs_mass
  · intro i
    exact (h.first i).congr (hae.mul (Filter.EventuallyEq.rfl))
  · intro i j
    exact (h.second i j).congr (hae.mul (Filter.EventuallyEq.rfl))
  · intro i j
    apply (h.centered i j).congr
    filter_upwards [hae] with x hx
    rw [hx,hmean]
  · intro i j
    exact (h.abs_second i j).congr (hn.mul (Filter.EventuallyEq.rfl))
  · rw [←complexCenteredSecondMoment_congr_ae hae Y]
    exact h.covariance

end SqrtDiffusion.Posterior
