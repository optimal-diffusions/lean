import SqrtDiffusion.Diffusion.BrownianEndpointItoIsometry

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology

/-- Integration of a real L2 class is inner product with the constant-one class. -/
theorem brownian_integral_eq_inner_one {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : Lp ℝ 2 ν) :
    (∫ x, f x ∂ν) = inner ℝ f ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_const (1 : ℝ) (μ := ν) (p := 2)).coeFn_toLp] with x hx
  simp

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]

theorem integral_brownianFiniteEndpoint
    (D : BrownianFiniteArray (H := H) (ι := ι) hab) :
    (∫ ω, (D.endpointLp μ) ω ∂μ.prod (vectorPathLaw hab ι)) = 0 := by
  calc
    _ = ∫ ω, brownianPredictableSum D.times D.coeff (Fin.last D.N) ω
        ∂μ.prod (vectorPathLaw hab ι) := integral_congr_ae
      (memLp_brownianPredictableSum_two hab μ D.times D.coeff D.measurable_coeff
        D.bound D.bound_nonneg D.norm_coeff_le (Fin.last D.N)).coeFn_toLp
    _ = 0 := integral_brownianPredictableSum hab μ D.times D.monotone_times D.coeff
      D.measurable_coeff D.bound D.bound_nonneg D.norm_coeff_le (Fin.last D.N)

theorem integral_brownianEndpointIto
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖theta t ω‖ ≤ K) :
    (∫ ω, (brownianEndpointIto hab μ theta htheta hK hbound) ω
      ∂μ.prod (vectorPathLaw hab ι)) = 0 := by
  obtain ⟨D,hD⟩ := exists_brownianFiniteArray_tendsto hab μ theta htheta hK hbound
  have hI := tendsto_brownianEndpointIto_of_fields hab μ theta htheta hK hbound D hD
  rw [brownian_integral_eq_inner_one]
  apply tendsto_nhds_unique (hI.inner tendsto_const_nhds)
  simpa only [← brownian_integral_eq_inner_one, integral_brownianFiniteEndpoint]
    using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))

end SqrtDiffusion.Diffusion
