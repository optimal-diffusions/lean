import SqrtDiffusion.Posterior.GaussianUnboundedPartition

/-! Genuine second-moment data and algebra for unbounded Gaussian normalization. -/
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The actual covariance matrix action is the Bochner integral of its rank-one
actions under a genuine second moment, without bounded support. -/
theorem gaussianMatrixSecondMoment_unbounded_apply_eq_integral
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hU2 : MemLp U 2 μ)
    (g : EuclideanSpace ℝ ι) :
    gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g =
      ∫ ω, ⟪U ω,g⟫ • U ω ∂μ := by
  have hi2 := hU2.integrable_norm_pow'
  have hc (i j : ι) : Integrable (fun ω => U ω i*U ω j) μ := by
    have hh := integrable_coordinate_product_of_weighted_norm_sq (fun _ => 1) U
      measurable_const hU (by simpa using hi2)
    simpa only [one_mul] using hh i j
  have hi : Integrable (fun ω => ⟪U ω,g⟫ • U ω) μ := by
    refine (hi2.const_mul ‖g‖).mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [norm_smul, Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (U ω) g) (norm_nonneg (U ω))
    convert hh using 1
    ring
  ext i
  have hproj := (EuclideanSpace.proj i).integral_comp_comm hi
  simp only [EuclideanSpace.coe_proj, map_smul, smul_eq_mul] at hproj
  rw [gaussianMatrixLinearMap_apply, ← hproj]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    have heq (ω : Ω) : (g j*U ω j)*U ω i = g j*(U ω i*U ω j) := by ring
    simp_rw [heq]
    rw [integral_const_mul]
    rfl
  · intro j _
    have heq (ω : Ω) : (g j*U ω j)*U ω i = g j*(U ω i*U ω j) := by ring
    simp_rw [heq]
    exact (hc i j).const_mul _

/-- The actual unbounded numerator splits exactly into its linear covariance
action and raw remainder. -/
theorem gaussianVectorNumerator_unbounded_eq_linear_add_remainder (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hU2 : MemLp U 2 μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) (g : EuclideanSpace ℝ ι) :
    gaussianVectorNumerator μ t U g = gaussianVectorLinearRemainder μ t U g+
      t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g := by
  have hiU := hU2.integrable (by norm_num)
  have hi2 := hU2.integrable_norm_pow'
  have hiN := integrable_weighted_gaussianVector_section t g U (fun _ => 1)
    hU measurable_const (by simpa using hiU.norm)
  simp only [one_mul] at hiN
  have hiL : Integrable (fun ω => ⟪U ω,g⟫ • U ω) μ := by
    refine (hi2.const_mul ‖g‖).mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [norm_smul, Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (U ω) g) (norm_nonneg (U ω))
    convert hh using 1
    ring
  have heq (ω : Ω) : gaussianLinearRemainderKernel t g (U ω) • U ω =
      (gaussianExponential t g (U ω) • U ω-U ω)-t • (⟪U ω,g⟫ • U ω) := by
    unfold gaussianLinearRemainderKernel
    module
  unfold gaussianVectorLinearRemainder
  simp_rw [heq]
  rw [integral_sub (f := fun ω => gaussianExponential t g (U ω) • U ω-U ω)
      (g := fun ω => t • (⟪U ω,g⟫ • U ω)) (hiN.sub hiU) (hiL.smul t),
    integral_sub (f := fun ω => gaussianExponential t g (U ω) • U ω) (g := U) hiN hiU,
    integral_smul, hcenter, sub_zero,
    ← gaussianMatrixSecondMoment_unbounded_apply_eq_integral U hU hU2 g]
  unfold gaussianVectorNumerator
  module

/-- Jensen makes the actual unbounded partition strictly positive, so the
normalized linear-error identity uses a genuine nonzero denominator. -/
theorem gaussianVectorLikelihoodMean_unbounded_sub_linear_eq (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hU2 : MemLp U 2 μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) (g : EuclideanSpace ℝ ι) :
    gaussianVectorLikelihoodMean μ t U g-
      t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g =
      (gaussianTiltPartition μ 0 t 0 U g)⁻¹ •
        (gaussianVectorLinearRemainder μ t U g-gaussianPartitionPerturbation μ t U g •
          (t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)) := by
  let Z := gaussianTiltPartition μ 0 t 0 U g
  let A := t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g
  have hlow := gaussianTiltPartition_unbounded_lower t U hU
    (hU2.integrable (by norm_num)) hU2.integrable_norm_pow' hcenter g
  have hZ : Z ≠ 0 := ne_of_gt ((Real.exp_pos _).trans_le hlow)
  have hpart : gaussianPartitionPerturbation μ t U g = Z-1 := by
    simp [Z, gaussianPartitionPerturbation, gaussianTiltPartition]
  have hlin : A = Z⁻¹ • (Z • A) := by rw [smul_smul, inv_mul_cancel₀ hZ, one_smul]
  unfold gaussianVectorLikelihoodMean
  change Z⁻¹ • gaussianVectorNumerator μ t U g-A = _
  calc _ = Z⁻¹ • gaussianVectorNumerator μ t U g-Z⁻¹ • (Z • A) := by rw [← hlin]
    _ = Z⁻¹ • (gaussianVectorNumerator μ t U g-Z • A) := by rw [smul_sub]
    _ = _ := by
      rw [hpart, gaussianVectorNumerator_unbounded_eq_linear_add_remainder t U hU hU2 hcenter g]
      dsimp [A]
      module

/-- The deterministic Jensen denominator costs at most two once the true
second moment times the squared amplitude is at most one. -/
theorem gaussianTiltPartition_unbounded_inv_le_two (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hU2 : MemLp U 2 μ)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hsmall : t^2*(∫ ω, ‖U ω‖^2 ∂μ) ≤ 1) (g : EuclideanSpace ℝ ι) :
    |(gaussianTiltPartition μ 0 t 0 U g)⁻¹| ≤ 2 := by
  have hlow := gaussianTiltPartition_unbounded_lower t U hU
    (hU2.integrable (by norm_num)) hU2.integrable_norm_pow' hcenter g
  have he : Real.exp (t^2*(∫ ω, ‖U ω‖^2 ∂μ)/2) ≤ 2 :=
    exp_le_two_of_le_half _ (by linarith)
  have hhalf : (1/2 : ℝ) ≤ gaussianTiltPartition μ 0 t 0 U g := by
    refine le_trans ?_ hlow
    rw [show -t^2*(∫ ω, ‖U ω‖^2 ∂μ)/2 = -(t^2*(∫ ω, ‖U ω‖^2 ∂μ)/2) by ring,
      Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hpos : 0 < gaussianTiltPartition μ 0 t 0 U g := by linarith
  rw [abs_inv, abs_of_pos hpos, inv_le_iff_one_le_mul₀ hpos]
  linarith

/-- The actual covariance scale is bounded by the true second moment and its
Jensen exponential budget; this supplies upper-radius bounds internally. -/
theorem frobenius_secondMoment_unbounded_le_exponential_budget
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K : ℝ} (hκ : 0 < κ)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K) :
    Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤
      (∫ ω, ‖U ω‖^2 ∂μ) ∧ (∫ ω, ‖U ω‖^2 ∂μ) ≤ K/κ := by
  have hi2 : Integrable (fun ω => ‖U ω‖^2) μ := by
    simpa only [Real.rpow_two, zero_mul, Real.exp_zero, mul_one] using
      integrable_norm_rpow_mul_exp_norm_sq U hU (p := 2) (a := 0) (by norm_num) hκ hexp
  have hf := sqrt_frobeniusSq_realWeightedSecondMoment_le_integral (fun _ => 1) U
    measurable_const hU (by simpa using hi2)
  refine ⟨?_, integral_norm_sq_le_of_exponential κ K hκ U hi2 hexp hbudget⟩
  have he : realWeightedSecondMoment μ (fun _ => 1) U = secondMomentMatrix (μ := μ) U := by
    ext i j
    simp only [realWeightedSecondMoment, one_mul, secondMomentMatrix]
  rw [he] at hf
  simpa only [abs_one, one_mul] using hf

end SqrtDiffusion.Posterior
