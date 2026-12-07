import SqrtDiffusion.Diffusion.BrownianEndpointIto

/-! # Approximation, bound and a.e. representative independence of terminal Ito -/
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

theorem brownianEndpointIto_dist_eq_field_dist :
    dist (brownianEndpointIto hab μ theta htheta hK hbound)
      (brownianEndpointIto hab μ eta heta hL hboundEta) =
    dist (brownianProgressiveFieldLp hab μ theta htheta hK hbound)
      (brownianProgressiveFieldLp hab μ eta heta hL hboundEta) := by
  obtain ⟨D,hD⟩ := exists_brownianFiniteArray_tendsto hab μ theta htheta hK hbound
  obtain ⟨F,hF⟩ := exists_brownianFiniteArray_tendsto hab μ eta heta hL hboundEta
  have hI := tendsto_brownianEndpointIto_of_fields hab μ theta htheta hK hbound D hD
  have hJ := tendsto_brownianEndpointIto_of_fields hab μ eta heta hL hboundEta F hF
  apply tendsto_nhds_unique (hI.dist hJ)
  simpa only [brownianFiniteEndpoint_dist_eq_field_dist] using hD.dist hF

theorem brownianEndpointIto_difference_isometry :
    ‖brownianEndpointIto hab μ theta htheta hK hbound -
      brownianEndpointIto hab μ eta heta hL hboundEta‖ ^ 2 =
      ∫ p : ℝ × (H × VectorPath a b ι),
        ‖intervalZero theta p.1 p.2 - intervalZero eta p.1 p.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) := by
  rw [← dist_eq_norm, brownianEndpointIto_dist_eq_field_dist]
  exact brownian_dist_sq_toLp _
    (memLp_brownianProgressiveField_two hab μ theta htheta hK hbound)
    (memLp_brownianProgressiveField_two hab μ eta heta hL hboundEta)

/-- Equality is in the scalar L2 space, hence is a.e. equality of representatives,
not a pointwise equality on every raw history. Bounds may be unrelated. -/
theorem brownianEndpointIto_ae_congr
    (heq : (fun p : ℝ × (H × VectorPath a b ι) => intervalZero theta p.1 p.2)
      =ᵐ[(volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))]
      (fun p => intervalZero eta p.1 p.2)) :
    brownianEndpointIto hab μ theta htheta hK hbound =
      brownianEndpointIto hab μ eta heta hL hboundEta := by
  have hf : brownianProgressiveFieldLp hab μ theta htheta hK hbound =
      brownianProgressiveFieldLp hab μ eta heta hL hboundEta :=
    MemLp.toLp_congr _ _ heq
  apply dist_eq_zero.mp
  rw [brownianEndpointIto_dist_eq_field_dist, hf, dist_self]

theorem brownianEndpointIto_independent_of_bound
    (hbound' : ∀ t ω, ‖theta t ω‖ ≤ L) :
    brownianEndpointIto hab μ theta htheta hK hbound =
      brownianEndpointIto hab μ theta htheta hL hbound' :=
  brownianEndpointIto_ae_congr hab μ theta theta htheta htheta hK hL hbound hbound'
    (Filter.EventuallyEq.refl _ _)

end SqrtDiffusion.Diffusion
