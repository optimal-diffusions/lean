import SqrtDiffusion.Diffusion.BrownianEndpointItoMean

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K L : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (theta eta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
variable (heta : IsProgressive (brownianHistoryFiltration hab) eta)
variable (hK : 0 ≤ K) (hL : 0 ≤ L)
variable (hbound : ∀ t ω, ‖theta t ω‖ ≤ K) (hboundEta : ∀ t ω, ‖eta t ω‖ ≤ L)

theorem brownianEndpointIto_inner_eq_field_inner :
    inner ℝ (brownianEndpointIto hab μ theta htheta hK hbound)
      (brownianEndpointIto hab μ eta heta hL hboundEta) =
    inner ℝ (brownianProgressiveFieldLp hab μ theta htheta hK hbound)
      (brownianProgressiveFieldLp hab μ eta heta hL hboundEta) := by
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ← dist_eq_norm, brownianEndpointIto_dist_eq_field_dist,
    brownianEndpointIto_norm_eq_field_norm]

/-- Covariance uses the vector inner product; distinct coordinates need not have zero covariance. -/
theorem brownianEndpointIto_cross_covariance :
    (∫ ω, (brownianEndpointIto hab μ theta htheta hK hbound) ω *
      (brownianEndpointIto hab μ eta heta hL hboundEta) ω
      ∂μ.prod (vectorPathLaw hab ι)) =
    ∫ p : ℝ × (H × VectorPath a b ι),
      inner ℝ (intervalZero theta p.1 p.2) (intervalZero eta p.1 p.2)
      ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) := by
  have hi := brownianEndpointIto_inner_eq_field_inner hab μ theta eta htheta heta
    hK hL hbound hboundEta
  rw [L2.inner_def, L2.inner_def] at hi
  calc
    _ = ∫ ω, inner ℝ ((brownianEndpointIto hab μ theta htheta hK hbound) ω)
        ((brownianEndpointIto hab μ eta heta hL hboundEta) ω)
        ∂μ.prod (vectorPathLaw hab ι) := by simp only [RCLike.inner_apply, conj_trivial]; congr 1; funext x; ring
    _ = _ := hi.trans (integral_congr_ae (by
      filter_upwards [(memLp_brownianProgressiveField_two hab μ theta htheta hK hbound).coeFn_toLp,
        (memLp_brownianProgressiveField_two hab μ eta heta hL hboundEta).coeFn_toLp] with p hp hq
      exact congrArg₂ (inner ℝ) hp hq))

end SqrtDiffusion.Diffusion
