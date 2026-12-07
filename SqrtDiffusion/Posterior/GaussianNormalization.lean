import SqrtDiffusion.Posterior.GaussianLinearization
import SqrtDiffusion.Posterior.GaussianTiltMean
import SqrtDiffusion.Posterior.GaussianLinearMoments

/-! # Zero-anchor partition perturbation and Gaussian linear moments -/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
/-- The shared anchored mean and zero-anchor vector likelihood are the same
actual object when the anchor vector vanishes. -/
theorem gaussianTiltMean_zero_anchor (a t : ℝ) (U : Ω → E) (g : E) :
    gaussianTiltMean μ a t 0 U g = gaussianVectorLikelihoodMean μ t U g := by
  simp [gaussianTiltMean, gaussianVectorLikelihoodMean, gaussianVectorNumerator,
    gaussianTiltPartition, gaussianWeightedNumerator]

/-- Perturbation of the actual zero-anchor Gaussian partition. -/
def gaussianPartitionPerturbation (μ : Measure Ω) (t : ℝ) (U : Ω → E) (g : E) : ℝ :=
  gaussianWeightedNumerator μ t (fun _ => 1) U g - 1

theorem measurable_gaussianPartitionPerturbation (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) : Measurable (gaussianPartitionPerturbation μ t U) :=
  (measurable_gaussianWeightedNumerator t U (fun _ => 1) hUmeas measurable_const).sub measurable_const

theorem memLp_two_bounded_gaussianPartitionPerturbation (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    MemLp (gaussianPartitionPerturbation μ t U) 2 (stdGaussian E) :=
  (memLp_two_bounded_gaussianWeightedNumerator t U (fun _ => 1) hUmeas measurable_const
    R 1 hR (by positivity) hUbound (by simp)).sub (memLp_const (1 : ℝ))

/-- The actual unweighted partition integrates to one under the Gaussian. -/
theorem integral_bounded_gaussianPartition (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ∫ g, gaussianWeightedNumerator μ t (fun _ => 1) U g ∂stdGaussian E = 1 := by
  unfold gaussianWeightedNumerator
  have hj := integrable_bounded_gaussianExponential_affine t 0 1 (0 : E) U (fun _ => 1)
    hUmeas measurable_const R 1 hR (by positivity) hUbound (by simp)
  simp only [zero_smul, one_smul, zero_add] at hj
  rw [integral_integral_swap hj]
  simp only [one_mul, integral_gaussianExponential]
  simp

/-- Exact centered replica for the true partition perturbation. -/
theorem integral_sq_bounded_gaussianPartitionPerturbation (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hcenter : ∫ ω, U ω ∂μ = 0) :
    ∫ g, (gaussianPartitionPerturbation μ t U g) ^ 2 ∂stdGaussian E =
      ∫ ω, Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1 - t ^ 2 * ⟪U ω.1, U ω.2⟫ ∂μ.prod μ := by
  have hZ := memLp_two_bounded_gaussianWeightedNumerator t U (fun _ => 1) hUmeas measurable_const
    R 1 hR (by positivity) hUbound (by simp)
  have hiZ := hZ.integrable (by norm_num)
  have hiZsq := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mp hZ
  have heq (g : E) : (gaussianPartitionPerturbation μ t U g) ^ 2 =
      (gaussianWeightedNumerator μ t (fun _ => 1) U g) ^ 2 -
        2 * gaussianWeightedNumerator μ t (fun _ => 1) U g + 1 := by
    unfold gaussianPartitionPerturbation
    ring
  simp_rw [heq]
  rw [integral_add (f := fun g => (gaussianWeightedNumerator μ t (fun _ => 1) U g) ^ 2 -
      2 * gaussianWeightedNumerator μ t (fun _ => 1) U g) (g := fun _ => (1 : ℝ))
    (hiZsq.sub (hiZ.const_mul 2)) (integrable_const _),
    integral_sub (f := fun g => (gaussianWeightedNumerator μ t (fun _ => 1) U g) ^ 2)
      (g := fun g => 2 * gaussianWeightedNumerator μ t (fun _ => 1) U g) hiZsq (hiZ.const_mul 2), integral_const_mul,
    integral_bounded_gaussianPartition t U hUmeas R hR hUbound,
    integral_sq_bounded_gaussianWeightedNumerator t U (fun _ => 1) hUmeas measurable_const
      R 1 hR (by positivity) hUbound (by simp)]
  simp only [one_mul, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul]
  have hb := ae_abs_replica_inner_le U R hR hUbound
  have hic := integrable_of_ae_abs_bound (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫)
    (by fun_prop) (R ^ 2) hb
  have hie := integrable_of_ae_abs_bound
    (fun ω : Ω × Ω => Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫))
    (by fun_prop) (Real.exp (t ^ 2 * R ^ 2)) (by
      filter_upwards [hb] with ω hω
      rw [Real.abs_exp]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) (sq_nonneg _)))
  rw [integral_sub (f := fun (ω : Ω × Ω) => Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1)
    (g := fun (ω : Ω × Ω) => t ^ 2 * ⟪U ω.1, U ω.2⟫)
    (hie.sub (integrable_const (1 : ℝ))) (hic.const_mul (t ^ 2)),
    integral_sub (f := fun (ω : Ω × Ω) => Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫))
      (g := fun _ => (1 : ℝ)) hie (integrable_const (1 : ℝ)), integral_const_mul,
    integral_prod_inner_eq_zero_of_centered U hUmeas R hR hUbound hcenter]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, mul_zero, sub_zero]
  ring

/-- Mehler commutation for the actual partition perturbation. -/
theorem gaussianMehler_bounded_gaussianPartitionPerturbation (t ρ : ℝ) (hρ : |ρ| ≤ 1)
    (U : Ω → E) (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    gaussianMehler ρ (gaussianPartitionPerturbation μ t U) =
      gaussianPartitionPerturbation μ (t * ρ) U := by
  let σ := Real.sqrt (1 - ρ ^ 2)
  have hs : ρ ^ 2 + σ ^ 2 = 1 := by
    dsimp [σ]
    rw [Real.sq_sqrt (by nlinarith [sq_abs ρ, mul_self_le_mul_self (abs_nonneg ρ) hρ])]
    ring
  funext g
  unfold gaussianMehler gaussianPartitionPerturbation
  change (∫ h, gaussianWeightedNumerator μ t (fun _ => 1) U (ρ • g + σ • h) - 1 ∂stdGaussian E) = _
  rw [integral_sub (integrable_bounded_gaussianNumerator_mix t ρ σ g U (fun _ => 1)
    hUmeas measurable_const R 1 hR (by positivity) hUbound (by simp)) (integrable_const (1 : ℝ)),
    integral_bounded_gaussianWeightedNumerator_mehler t ρ σ hs g U (fun _ => 1)
      hUmeas measurable_const R 1 hR (by positivity) hUbound (by simp)]
  simp

section FiniteCoordinates
variable {ι : Type*} [Fintype ι]

theorem integral_sq_bounded_gaussianPartitionPerturbation_le_frobenius (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    ∫ g, (gaussianPartitionPerturbation μ t U g) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      t ^ 4 * frobeniusSq (secondMomentMatrix (μ := μ) U) := by
  have hb := ae_abs_replica_inner_le U R hR hUbound
  have hisq := integrable_of_ae_abs_bound
    (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ ^ 2) (by fun_prop) (R ^ 4) (by
      filter_upwards [hb] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs ⟪U ω.1, U ω.2⟫,
        mul_self_le_mul_self (abs_nonneg ⟪U ω.1, U ω.2⟫) hω])
  have hpoint : ∀ᵐ ω ∂μ.prod μ,
      |Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1 - t ^ 2 * ⟪U ω.1, U ω.2⟫| ≤
        t ^ 4 * ⟪U ω.1, U ω.2⟫ ^ 2 := by
    filter_upwards [hb] with ω hω
    have hs : |t ^ 2 * ⟪U ω.1, U ω.2⟫| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hω (sq_nonneg _)).trans hsmall
    have h := Real.abs_exp_sub_one_sub_id_le hs
    convert h using 1
    ring
  have hm : Measurable (fun ω : Ω × Ω => Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1 -
      t ^ 2 * ⟪U ω.1, U ω.2⟫) := by fun_prop
  have hi := (hisq.const_mul (t ^ 4)).mono' hm.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hpoint)
  rw [integral_sq_bounded_gaussianPartitionPerturbation t U hUmeas R hR hUbound hcenter]
  calc
    _ ≤ ∫ ω, t ^ 4 * ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ := by
      apply integral_mono_ae hi (hisq.const_mul _)
      filter_upwards [hpoint] with ω hω
      exact (le_abs_self _).trans hω
    _ = _ := by rw [integral_const_mul,
      integral_prod_inner_sq_eq_frobeniusSq_of_bounded U hUmeas R hR hUbound]

/-- Genuine covariance-scale L² norm of the partition perturbation. -/
theorem eLpNorm_two_bounded_gaussianPartitionPerturbation_le_frobenius (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    eLpNorm (gaussianPartitionPerturbation μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (t ^ 2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  have hn : 0 ≤ frobeniusSq (secondMomentMatrix (μ := μ) U) := by unfold frobeniusSq; positivity
  apply eLpNorm_two_le_of_integral_sq_le_real _
    (memLp_two_bounded_gaussianPartitionPerturbation t U hUmeas R hR hUbound) _ (by positivity)
  have heq : (t ^ 2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) ^ 2 =
      t ^ 4 * frobeniusSq (secondMomentMatrix (μ := μ) U) := by
    rw [mul_pow, Real.sq_sqrt hn]
    ring
  rw [heq]
  exact integral_sq_bounded_gaussianPartitionPerturbation_le_frobenius t U hUmeas R hR hUbound hcenter hsmall

/-- Real-exponent hypercontractivity of the actual centered partition perturbation. -/
theorem gaussianPartitionPerturbation_hypercontractive_frobenius (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    MemLp (gaussianPartitionPerturbation μ (t * ρ) U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianPartitionPerturbation μ (t * ρ) U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (t ^ 2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  have h := gaussianMehler_hypercontractive_scalar ρ p hp hρ hρp
    (memLp_two_bounded_gaussianPartitionPerturbation t U hUmeas R hR hUbound)
  rw [gaussianMehler_bounded_gaussianPartitionPerturbation t ρ hρ U hUmeas R hR hUbound] at h
  exact ⟨h.1, h.2.trans (eLpNorm_two_bounded_gaussianPartitionPerturbation_le_frobenius
    t U hUmeas R hR hUbound hcenter hsmall)⟩

/-- The actual posterior second-moment map is the matrix encoded by the
Bochner integral of its rank-one actions. -/
theorem gaussianMatrixSecondMoment_apply_eq_integral
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (g : EuclideanSpace ℝ ι) :
    gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g =
      ∫ ω, ⟪U ω, g⟫ • U ω ∂μ := by
  have hi : Integrable (fun ω => ⟪U ω, g⟫ • U ω) μ := by
    refine (integrable_const (R ^ 2 * ‖g‖)).mono' (by fun_prop) ?_
    filter_upwards [hUbound] with ω hu
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (‖U ω‖ * ‖g‖) * ‖U ω‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ R ^ 2 * ‖g‖ := by
        have hs : ‖U ω‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
        nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg g)]
  ext i
  have hproj := (EuclideanSpace.proj i).integral_comp_comm hi
  simp only [EuclideanSpace.coe_proj, map_smul, smul_eq_mul] at hproj
  rw [gaussianMatrixLinearMap_apply, ← hproj]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    have heq (ω : Ω) : (g j * U ω j) * U ω i = g j * (U ω i * U ω j) := by ring
    simp_rw [heq]
    rw [integral_const_mul]
    rfl
  · intro j _
    have heq (ω : Ω) : (g j * U ω j) * U ω i = g j * (U ω i * U ω j) := by ring
    simp_rw [heq]
    exact (integrable_coord_mul_of_bounded U hUmeas R hR hUbound i j).const_mul _

/-- Actual raw numerator splits into the linear covariance action and the
raw vector remainder, with Bochner centering explicitly used. -/
theorem gaussianVectorNumerator_eq_linear_add_remainder (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (g : EuclideanSpace ℝ ι) :
    gaussianVectorNumerator μ t U g = gaussianVectorLinearRemainder μ t U g +
      t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g := by
  have hiU := integrable_bounded_signal U hUmeas R hUbound
  have hiN := integrable_bounded_gaussianVectorNumerator_section t g U hUmeas R hR hUbound
  have hiL : Integrable (fun ω => ⟪U ω, g⟫ • U ω) μ := by
    refine (integrable_const (R ^ 2 * ‖g‖)).mono' (by fun_prop) ?_
    filter_upwards [hUbound] with ω hu
    rw [norm_smul, Real.norm_eq_abs]
    have h := abs_real_inner_le_norm (U ω) g
    have hs : ‖U ω‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (U ω)),
      mul_le_mul_of_nonneg_right hs (norm_nonneg g)]
  have heq (ω : Ω) : gaussianLinearRemainderKernel t g (U ω) • U ω =
      (gaussianExponential t g (U ω) • U ω - U ω) - t • (⟪U ω, g⟫ • U ω) := by
    unfold gaussianLinearRemainderKernel
    module
  unfold gaussianVectorLinearRemainder
  simp_rw [heq]
  rw [integral_sub (f := fun ω => gaussianExponential t g (U ω) • U ω - U ω)
    (g := fun ω => t • (⟪U ω, g⟫ • U ω)) (hiN.sub hiU) (hiL.smul t),
    integral_sub (f := fun ω => gaussianExponential t g (U ω) • U ω) (g := U) hiN hiU,
    integral_smul, hcenter, sub_zero,
    ← gaussianMatrixSecondMoment_apply_eq_integral U hUmeas R hR hUbound g]
  unfold gaussianVectorNumerator
  module

/-- Exact Frobenius-to-second-moment comparison for the actual signal law. -/
theorem frobenius_secondMoment_le_integral_norm_sq
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ ∫ ω, ‖U ω‖ ^ 2 ∂μ := by
  have hi : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    refine integrable_of_ae_abs_bound _ (by fun_prop) (R ^ 2) ?_
    filter_upwards [hUbound] with ω hu
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (U ω)]
  have hb := ae_abs_replica_inner_le U R hR hUbound
  have hic := integrable_of_ae_abs_bound
    (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ ^ 2) (by fun_prop) (R ^ 4) (by
      filter_upwards [hb] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs ⟪U ω.1, U ω.2⟫,
        mul_self_le_mul_self (abs_nonneg ⟪U ω.1, U ω.2⟫) hω])
  have hs : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ (∫ ω, ‖U ω‖ ^ 2 ∂μ) ^ 2 := by
    rw [← integral_prod_inner_sq_eq_frobeniusSq_of_bounded U hUmeas R hR hUbound]
    calc
      _ ≤ ∫ ω : Ω × Ω, ‖U ω.1‖ ^ 2 * ‖U ω.2‖ ^ 2 ∂μ.prod μ := by
        apply integral_mono hic (hi.mul_prod hi)
        intro ω
        have h := abs_real_inner_le_norm (U ω.1) (U ω.2)
        nlinarith [mul_self_le_mul_self (abs_nonneg _) h, sq_abs ⟪U ω.1, U ω.2⟫]
      _ = _ := by
        rw [integral_prod_mul (fun ω : Ω => ‖U ω‖ ^ 2) (fun ω : Ω => ‖U ω‖ ^ 2)]
        ring
  calc
    _ ≤ Real.sqrt ((∫ ω, ‖U ω‖ ^ 2 ∂μ) ^ 2) := Real.sqrt_le_sqrt hs
    _ = _ := Real.sqrt_sq (integral_nonneg fun ω => sq_nonneg _)

theorem frobenius_secondMoment_le_radius_sq
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ R ^ 2 := by
  apply (frobenius_secondMoment_le_integral_norm_sq U hUmeas R hR hUbound).trans
  have hi : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    refine integrable_of_ae_abs_bound _ (by fun_prop) (R ^ 2) ?_
    filter_upwards [hUbound] with ω hu
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (U ω)]
  calc
    _ ≤ ∫ _ : Ω, R ^ 2 ∂μ := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [hUbound] with ω hu
      nlinarith [norm_nonneg (U ω)]
    _ = _ := by simp

/-- Exact quotient identity for the actual centered posterior likelihood mean. -/
theorem gaussianVectorLikelihoodMean_sub_linear_eq (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (g : EuclideanSpace ℝ ι) :
    gaussianVectorLikelihoodMean μ t U g - t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g =
      (gaussianTiltPartition μ 0 t 0 U g)⁻¹ •
        (gaussianVectorLinearRemainder μ t U g - gaussianPartitionPerturbation μ t U g •
          (t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)) := by
  let Z := gaussianTiltPartition μ 0 t 0 U g
  let L := t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g
  have hZ : Z ≠ 0 := (gaussianTiltPartition_pos 0 t 0 U g hUmeas R hR hUbound hcenter).ne'
  have hpart : gaussianPartitionPerturbation μ t U g = Z - 1 := by
    simp [Z, gaussianPartitionPerturbation, gaussianTiltPartition]
  have hlin : L = Z⁻¹ • (Z • L) := by rw [smul_smul, inv_mul_cancel₀ hZ, one_smul]
  unfold gaussianVectorLikelihoodMean
  change Z⁻¹ • gaussianVectorNumerator μ t U g - L = _
  calc
    _ = Z⁻¹ • gaussianVectorNumerator μ t U g - Z⁻¹ • (Z • L) := by rw [← hlin]
    _ = Z⁻¹ • (gaussianVectorNumerator μ t U g - Z • L) := by rw [smul_sub]
    _ = _ := by
      rw [hpart, gaussianVectorNumerator_eq_linear_add_remainder t U hUmeas R hR hUbound hcenter g]
      dsimp [L]
      module

/-- Normalized zero-anchor linear error: every random product is genuinely
in Lᵖ before its norm is estimated. The exact covariance factor is retained. -/
theorem gaussianVectorLikelihoodMean_linear_error_hypercontractive (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (2 * p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    MemLp (fun g => gaussianVectorLikelihoodMean μ (t * ρ) U g -
      (t * ρ) • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => gaussianVectorLikelihoodMean μ (t * ρ) U g -
        (t * ρ) • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (4 * t ^ 2 * R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  let Cmat := secondMomentMatrix (μ := μ) U
  let L := Real.sqrt (frobeniusSq Cmat)
  let A := gaussianMatrixLinearMap Cmat
  let s := t * ρ
  let B := gaussianVectorLinearRemainder μ s U
  let Z := gaussianPartitionPerturbation μ s U
  let F := fun g => gaussianVectorLikelihoodMean μ s U g - s • A g
  let H := B - Z • (s • (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hLR : L ≤ R ^ 2 := frobenius_secondMoment_le_radius_sq U hUmeas R hR hUbound
  have hρp' : (p - 1) * ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hB := gaussianVectorLinearRemainder_hypercontractive_frobenius t ρ p hp hρ hρp' U
    hUmeas R hR hUbound hsmall
  have hZ := gaussianPartitionPerturbation_hypercontractive_frobenius t ρ (2 * p) (by linarith)
    hρ hρp U hUmeas R hR hUbound hcenter hsmall
  have hA := gaussianMatrixLinearMap_memLp_bound (2 * p) (by linarith) Cmat
  have hAL : MemLp (s • (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
      (ENNReal.ofReal (2 * p)) (stdGaussian (EuclideanSpace ℝ ι)) := hA.1.const_smul s
  have : (ENNReal.ofReal (2 * p)).HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal p) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < 2 * p),
      ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < p),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hH : MemLp H (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
    hB.1.sub (hZ.1.smul hAL)
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, mul_self_le_mul_self (abs_nonneg ρ) hρ]
  have hs : s ^ 2 * R ^ 2 ≤ 1 := by
    dsimp [s]
    calc
      _ = (t ^ 2 * R ^ 2) * ρ ^ 2 := by ring
      _ ≤ (t ^ 2 * R ^ 2) * 1 := mul_le_mul_of_nonneg_left hρsq (by positivity)
      _ ≤ 1 := by simpa using hsmall
  have hmF : Measurable F := by
    dsimp [F]
    exact (measurable_gaussianVectorLikelihoodMean s U hUmeas).sub (A.continuous.measurable.const_smul s)
  have hpoint : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖F g‖ ≤ 2 * ‖H g‖ := by
    filter_upwards [] with g
    have hden := gaussianTiltPartition_lower_half 0 s 0 U g hUmeas R hR hUbound hcenter hs
    have hpos := gaussianTiltPartition_pos 0 s 0 U g hUmeas R hR hUbound hcenter
    have hinv : |(gaussianTiltPartition μ 0 s 0 U g)⁻¹| ≤ 2 := by
      rw [abs_inv, abs_of_pos hpos, inv_le_iff_one_le_mul₀ hpos]
      linarith
    change ‖gaussianVectorLikelihoodMean μ s U g - s • A g‖ ≤ _
    rw [gaussianVectorLikelihoodMean_sub_linear_eq s U hUmeas R hR hUbound hcenter g,
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have hm := (hH.const_smul (2 : ℝ)).mono hmF.aestronglyMeasurable
    (by simpa only [Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hpoint)
  have hfactor : |s| * Real.sqrt (2 * p - 1) * L ≤ R := by
    have hn : 0 ≤ 2 * p - 1 := by linarith
    have hsq : (|s| * Real.sqrt (2 * p - 1) * R) ^ 2 ≤ 1 := by
      have hbase := mul_le_mul_of_nonneg_left hρp (show 0 ≤ t ^ 2 * R ^ 2 by positivity)
      have heq : (|s| * Real.sqrt (2 * p - 1) * R) ^ 2 =
          (t ^ 2 * R ^ 2) * ((2 * p - 1) * ρ ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hn]
        dsimp [s]
        ring
      rw [heq]
      exact hbase.trans (by simpa using hsmall)
    have hunit : |s| * Real.sqrt (2 * p - 1) * R ≤ 1 := by
      nlinarith [show 0 ≤ |s| * Real.sqrt (2 * p - 1) * R by positivity]
    calc
      _ ≤ |s| * Real.sqrt (2 * p - 1) * R ^ 2 :=
        mul_le_mul_of_nonneg_left hLR (by positivity)
      _ = (|s| * Real.sqrt (2 * p - 1) * R) * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right hunit hR
      _ = R := one_mul _
  have hALbound : eLpNorm (s • (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
      (ENNReal.ofReal (2 * p)) (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal R := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    calc
      _ ≤ ENNReal.ofReal |s| * ENNReal.ofReal (Real.sqrt (2 * p - 1) * L) := by
        gcongr
        exact hA.2
      _ = ENNReal.ofReal (|s| * Real.sqrt (2 * p - 1) * L) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg s)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hfactor
  refine ⟨hm, ?_⟩
  change eLpNorm F (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤ _
  calc
    _ ≤ 2 * eLpNorm H (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
      simpa only [ENNReal.ofReal_ofNat] using
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmF.aestronglyMeasurable hpoint (ENNReal.ofReal p)
    _ ≤ 2 * (eLpNorm B (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) +
        eLpNorm (Z • (s • (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)))
          (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι))) := by
      gcongr
      exact eLpNorm_sub_le (by simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith))
    _ ≤ 2 * (ENNReal.ofReal (t ^ 2 * R * L) + ENNReal.ofReal (t ^ 2 * L) * ENNReal.ofReal R) := by
      gcongr
      · exact hB.2
      · exact (eLpNorm_smul_le_mul_eLpNorm hZ.1.aestronglyMeasurable hAL.aestronglyMeasurable).trans
          (mul_le_mul' hZ.2 hALbound)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ 2 * L),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ t ^ 2 * R * L) (by positivity),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end FiniteCoordinates
end SqrtDiffusion.Posterior
