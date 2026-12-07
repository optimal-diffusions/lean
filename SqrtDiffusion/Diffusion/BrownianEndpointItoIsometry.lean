import SqrtDiffusion.Diffusion.BrownianEndpointItoUniqueness

/-! # Zero endpoint and exact terminal energy norm -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]

def brownianEmptyArray : BrownianFiniteArray (H := H) (ι := ι) hab where
  N := 0
  times := fun _ => ⟨a, le_rfl, hab⟩
  monotone_times := fun _ _ _ => le_rfl
  coeff := fun j => Fin.elim0 j
  measurable_coeff := fun j => Fin.elim0 j
  bound := 0
  bound_nonneg := le_rfl
  norm_coeff_le := fun j => Fin.elim0 j

@[simp] theorem brownianEmptyArray_fieldLp :
    (brownianEmptyArray (H := H) (ι := ι) hab).fieldLp μ = 0 := by
  apply Lp.ext
  have hf := (memLp_brownianPredictableField_two hab μ
    (brownianEmptyArray (H := H) (ι := ι) hab).times (brownianEmptyArray (H := H) (ι := ι) hab).monotone_times
    (brownianEmptyArray (H := H) (ι := ι) hab).coeff (brownianEmptyArray (H := H) (ι := ι) hab).measurable_coeff
    0 le_rfl (brownianEmptyArray (H := H) (ι := ι) hab).norm_coeff_le).coeFn_toLp
  filter_upwards [hf, Lp.coeFn_zero (E := EuclideanSpace ℝ ι)
    (p := 2) (μ := (volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι)))] with x hx hzero
  change ((brownianEmptyArray (H := H) (ι := ι) hab).fieldLp μ) x = _ at hx
  rw [hx, hzero]
  simp [brownianEmptyArray, brownianPredictableField]
  exact Finset.sum_eq_zero (fun j _ => Fin.elim0 j)

@[simp] theorem brownianEmptyArray_endpointLp :
    (brownianEmptyArray (H := H) (ι := ι) hab).endpointLp μ = 0 := by
  apply Lp.ext
  have hf := (memLp_brownianPredictableSum_two hab μ
    (brownianEmptyArray (H := H) (ι := ι) hab).times (brownianEmptyArray (H := H) (ι := ι) hab).coeff
    (brownianEmptyArray (H := H) (ι := ι) hab).measurable_coeff 0 le_rfl
    (brownianEmptyArray (H := H) (ι := ι) hab).norm_coeff_le (Fin.last 0)).coeFn_toLp
  filter_upwards [hf, Lp.coeFn_zero (E := ℝ) (p := 2)
    (μ := μ.prod (vectorPathLaw hab ι))] with x hx hzero
  change ((brownianEmptyArray (H := H) (ι := ι) hab).endpointLp μ) x = _ at hx
  rw [hx, hzero]
  simp [brownianEmptyArray, brownianPredictableSum, brownianScalarPrefix]
  exact Finset.sum_empty

theorem brownianFiniteEndpoint_norm_eq_field_norm
    (D : BrownianFiniteArray (H := H) (ι := ι) hab) :
    ‖D.endpointLp μ‖ = ‖D.fieldLp μ‖ := by
  simpa using brownianFiniteEndpoint_dist_eq_field_dist hab μ D (brownianEmptyArray (H := H) (ι := ι) hab)

variable (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖theta t ω‖ ≤ K)

theorem brownianEndpointIto_norm_eq_field_norm :
    ‖brownianEndpointIto hab μ theta htheta hK hbound‖ =
      ‖brownianProgressiveFieldLp hab μ theta htheta hK hbound‖ := by
  obtain ⟨D,hD⟩ := exists_brownianFiniteArray_tendsto hab μ theta htheta hK hbound
  have hI := tendsto_brownianEndpointIto_of_fields hab μ theta htheta hK hbound D hD
  apply tendsto_nhds_unique hI.norm
  simpa only [brownianFiniteEndpoint_norm_eq_field_norm] using hD.norm

theorem brownianEndpointIto_isometry :
    ‖brownianEndpointIto hab μ theta htheta hK hbound‖ ^ 2 =
      ∫ p : ℝ × (H × VectorPath a b ι), ‖intervalZero theta p.1 p.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) := by
  rw [brownianEndpointIto_norm_eq_field_norm]
  exact brownian_norm_sq_toLp _
    (memLp_brownianProgressiveField_two hab μ theta htheta hK hbound)

theorem brownianEndpointIto_eq_zero_of_field_ae_zero
    (hz : (fun p : ℝ × (H × VectorPath a b ι) => intervalZero theta p.1 p.2)
      =ᵐ[(volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))] 0) :
    brownianEndpointIto hab μ theta htheta hK hbound = 0 := by
  apply norm_eq_zero.mp
  rw [brownianEndpointIto_norm_eq_field_norm]
  have hf : brownianProgressiveFieldLp hab μ theta htheta hK hbound = 0 := by
    have hzero : MemLp (0 : (ℝ × (H × VectorPath a b ι)) → EuclideanSpace ℝ ι) 2
        ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) := MemLp.zero
    exact (MemLp.toLp_congr
      (memLp_brownianProgressiveField_two hab μ theta htheta hK hbound) hzero hz).trans
      (MemLp.toLp_zero hzero)
  rw [hf, norm_zero]

/-- A singleton time interval has zero energy, without imposing theta(a)=0. -/
theorem brownianEndpointIto_eq_zero_of_eq (heq : a = b) :
    brownianEndpointIto hab μ theta htheta hK hbound = 0 := by
  apply brownianEndpointIto_eq_zero_of_field_ae_zero
  subst b
  simp
  exact Filter.eventually_bot

end SqrtDiffusion.Diffusion
