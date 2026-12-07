import SqrtDiffusion.Posterior.ComplexBilinearTrace

/-! # Dimension-free scalar second-minus-mean-square trace

The generic expression is algebraic and does not assume integral H = 1.
Its identification as a normalized covariance belongs to the actual consumer,
which must prove normalization as well as every scalar moment's integrability.
-/
noncomputable section
namespace SqrtDiffusion.Posterior
open MeasureTheory
open scoped BigOperators
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
variable (H : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
variable (hH : Measurable H) (hU : Measurable U)
variable (hHabs : Integrable (fun y => ‖H y‖) μ)
variable (hU2 : Integrable (fun y => ‖H y‖*‖U y‖^2) μ)
include hH hU hHabs hU2

omit hHabs in
theorem integrable_abs_weighted_coordinate_product (i j : ι) :
    Integrable (fun y => ‖H y‖*(U y i*U y j)) μ := by
  apply hU2.mono' (by fun_prop)
  filter_upwards [] with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _),abs_mul]
  have hi : |U y i|≤‖U y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (U y) i
  have hj : |U y j|≤‖U y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (U y) j
  simpa only [pow_two] using mul_le_mul_of_nonneg_left
    (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (norm_nonneg (H y))

/-- Every coordinate mean is a genuine finite scalar integral. -/
theorem integrable_complex_weighted_coordinate (i : ι) :
    Integrable (fun y => H y*(U y i:ℂ)) μ :=
  integrable_complex_weighted_first_of_second H U hH
    (fun i => (EuclideanSpace.proj i).continuous.measurable.comp hU) hHabs
    (integrable_abs_weighted_coordinate_product H U hH hU hU2) i

theorem complexWeightedMean_sq_le_mass_mul_second :
    (∑ i,‖complexWeightedMean μ H U i‖^2)≤
      (∫ y,‖H y‖ ∂μ)*(∫ y,‖H y‖*‖U y‖^2 ∂μ) := by
  have hsecond := integrable_abs_weighted_coordinate_product H U hH hU hU2
  have hcoord (i : ι) : ‖complexWeightedMean μ H U i‖^2≤
      (∫ y,‖H y‖ ∂μ)*(∫ y,‖H y‖*(U y i)^2 ∂μ) := by
    have hd : Integrable (fun y => ‖H y‖*|U y i|^2) μ := by simpa only [← pow_two,sq_abs] using hsecond i i
    have hf := integrable_weighted_first_of_second (fun y => ‖H y‖) (fun y => |U y i|)
      hH.norm (by fun_prop) hHabs hd (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    have hcs := sq_integral_weighted_le (fun y => ‖H y‖) (fun y => |U y i|)
      hHabs hf hd (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    have hn := norm_integral_le_integral_norm (μ := μ) (fun y => H y*(U y i:ℂ))
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hn
    have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
    exact hp.trans (by simpa only [sq_abs,complexWeightedMean] using hcs)
  apply (Finset.sum_le_sum (fun i _ => hcoord i)).trans_eq
  rw [← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum _ (fun i _ => by simpa only [pow_two] using hsecond i i)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    change (∑ i,‖H y‖*(U y i)^2)=‖H y‖*‖U y‖^2
    rw [← Finset.mul_sum,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs])

def complexScalarCovarianceTrace : ℂ :=
  ∑ i,(complexSecondMoment μ H U i i-(complexWeightedMean μ H U i)^2)

omit hHabs in
theorem integrable_complex_weighted_norm_sq :
    Integrable (fun y => H y*(‖U y‖^2:ℝ)) μ := by
  apply hU2.mono' (by fun_prop)
  filter_upwards [] with y
  simp

omit hHabs in
theorem complexScalarCovarianceTrace_eq_integral :
    complexScalarCovarianceTrace (μ := μ) H U=
      (∫ y,H y*(‖U y‖^2:ℝ) ∂μ)-∑ i,(complexWeightedMean μ H U i)^2 := by
  have hsecond := integrable_abs_weighted_coordinate_product H U hH hU hU2
  have hC (i : ι) := integrable_complex_coordinate_product_of_abs H U i i hH
    (fun i => (EuclideanSpace.proj i).continuous.measurable.comp hU) (hsecond i i)
  unfold complexScalarCovarianceTrace
  rw [Finset.sum_sub_distrib]
  congr 1
  unfold complexSecondMoment
  rw [← integral_finsetSum _ (fun i _ => hC i)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    change (∑ i,H y*((U y i*U y i:ℝ):ℂ))=H y*(‖U y‖^2:ℝ)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_two])

theorem norm_complexScalarCovarianceTrace_le :
    ‖complexScalarCovarianceTrace (μ := μ) H U‖≤
      (1+(∫ y,‖H y‖ ∂μ))*(∫ y,‖H y‖*‖U y‖^2 ∂μ) := by
  rw [complexScalarCovarianceTrace_eq_integral H U hH hU hU2]
  have hi : ‖∫ y,H y*(‖U y‖^2:ℝ) ∂μ‖≤∫ y,‖H y‖*‖U y‖^2 ∂μ := by
    have he (y : Ω) : ‖H y*(‖U y‖^2:ℝ)‖=‖H y‖*‖U y‖^2 := by
      rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply (norm_integral_le_integral_norm _).trans_eq
    exact integral_congr_ae (Filter.Eventually.of_forall he)
  have hm : ‖∑ i,(complexWeightedMean μ H U i)^2‖≤∑ i,‖complexWeightedMean μ H U i‖^2 := by
    apply (norm_sum_le _ _).trans_eq
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.norm_pow _ 2
  calc
    _ ≤ ‖∫ y,H y*(‖U y‖^2:ℝ) ∂μ‖+‖∑ i,(complexWeightedMean μ H U i)^2‖ := norm_sub_le _ _
    _ ≤ (∫ y,‖H y‖*‖U y‖^2 ∂μ)+∑ i,‖complexWeightedMean μ H U i‖^2 := add_le_add hi hm
    _ ≤ (∫ y,‖H y‖*‖U y‖^2 ∂μ)+(∫ y,‖H y‖ ∂μ)*(∫ y,‖H y‖*‖U y‖^2 ∂μ) :=
      add_le_add_right (complexWeightedMean_sq_le_mass_mul_second H U hH hU hHabs hU2) _
    _ = _ := by ring

end SqrtDiffusion.Posterior
