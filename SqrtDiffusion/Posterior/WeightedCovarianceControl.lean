import SqrtDiffusion.Posterior.ShiftedWeightedMoments

/-! # A genuine normalized complex covariance certificate

Every coordinate integral is accompanied by its integrability proof.
-/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Mass, moments and covariance of a complex density, with explicit absolute mass. -/
structure WeightedCovarianceControl (μ : Measure Ω) (H : Ω → ℂ)
    (Y : Ω → EuclideanSpace ℝ ι) (M C : ℝ) : Prop where
  measurable : Measurable H
  integrable : Integrable H μ
  normalized : (∫ x, H x ∂μ)=1
  abs_integrable : Integrable (fun x => ‖H x‖) μ
  abs_mass : (∫ x, ‖H x‖ ∂μ)≤M
  first : ∀ i, Integrable (fun x => H x * (Y x i : ℂ)) μ
  second : ∀ i j, Integrable (fun x => H x * (Y x i * Y x j : ℝ)) μ
  centered : ∀ i j, Integrable (fun x => H x *
    ((Y x i : ℂ)-complexWeightedMean μ H Y i) *
    ((Y x j : ℂ)-complexWeightedMean μ H Y j)) μ
  abs_second : ∀ i j, Integrable (fun x => ‖H x‖ * (Y x i * Y x j)) μ
  covariance : complexFrobeniusNorm (complexCenteredSecondMoment μ H Y)≤C

/-- Translate a genuine absolute-moment supplier without changing its covariance bound. -/
theorem weightedCovarianceControl_add_const {μ : Measure Ω} (H : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) {M C : ℝ}
    (hH : Measurable H) (hU : Measurable U)
    (hHabs : Integrable (fun x => ‖H x‖) μ) (hnorm : (∫ x, H x ∂μ)=1)
    (hmass : (∫ x, ‖H x‖ ∂μ)≤M)
    (hsecond : ∀ i j, Integrable (fun x => ‖H x‖ * (U x i * U x j)) μ)
    (hcov : complexFrobeniusNorm (complexCenteredSecondMoment μ H U)≤C)
    (m : EuclideanSpace ℝ ι) :
    WeightedCovarianceControl μ H (fun x => U x + m) M C := by
  obtain ⟨hfirst,hsecond',hcentered,habssecond⟩ :=
    complex_weighted_moments_add_const H U hH hU hHabs hsecond m
  refine ⟨hH,(integrable_norm_iff hH.aestronglyMeasurable).mp hHabs,hnorm,hHabs,
    hmass,hfirst,hsecond',hcentered,habssecond,?_⟩
  rw [complexCenteredSecondMoment_add_const_of_abs_moments H U hH hU hHabs hsecond hnorm m]
  exact hcov

end SqrtDiffusion.Posterior
