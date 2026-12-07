import SqrtDiffusion.Posterior.GaussianTiltQuotient

/-! # Actual vector Gaussian likelihood numerators

Bochner sections and Gaussian L² membership are established before the exact
finite-coordinate replica formula. The coordinate expansion is an equality,
so no ambient-dimension factor enters the Frobenius estimate.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Actual Bochner numerator of the zero-anchor likelihood mean. -/
def gaussianVectorNumerator (μ : Measure Ω) (t : ℝ) (U : Ω → E) (g : E) : E :=
  ∫ ω, gaussianExponential t g (U ω) • U ω ∂μ

theorem measurable_gaussianVectorNumerator (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) : Measurable (gaussianVectorNumerator μ t U) := by
  have hf : StronglyMeasurable (fun z : E × Ω =>
      gaussianExponential t z.1 (U z.2) • U z.2) := by
    unfold gaussianExponential
    fun_prop
  exact hf.integral_prod_right'.measurable

theorem integrable_bounded_gaussianVectorNumerator_section (t : ℝ) (g : E)
    (U : Ω → E) (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Integrable (fun ω => gaussianExponential t g (U ω) • U ω) μ := by
  refine (integrable_const (Real.exp (|t| * R * ‖g‖) * R)).mono'
    (by unfold gaussianExponential; fun_prop) ?_
  filter_upwards [hUbound] with ω hu
  rw [norm_smul]
  exact mul_le_mul (norm_gaussianExponential_le t R hR g (U ω) hu) hu
    (norm_nonneg _) (Real.exp_pos _).le

theorem norm_bounded_gaussianVectorNumerator_le (t : ℝ) (g : E)
    (U : Ω → E) (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ‖gaussianVectorNumerator μ t U g‖ ≤ Real.exp (|t| * R * ‖g‖) * R := by
  unfold gaussianVectorNumerator
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ _ : Ω, Real.exp (|t| * R * ‖g‖) * R ∂μ := by
      apply integral_mono_ae
        (integrable_bounded_gaussianVectorNumerator_section t g U hUmeas R hR hUbound).norm
        (integrable_const _)
      filter_upwards [hUbound] with ω hu
      rw [norm_smul]
      exact mul_le_mul (norm_gaussianExponential_le t R hR g (U ω) hu) hu
        (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by simp

/-- Joint Bochner integrability of the genuine vector likelihood kernel. -/
theorem integrable_bounded_gaussianVectorKernel (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Integrable (fun z : E × Ω => gaussianExponential t z.1 (U z.2) • U z.2)
      ((stdGaussian E).prod μ) := by
  have hi := ((integrable_exp_norm_stdGaussian (E := E) (|t| * R)).mul_const R).mul_prod
    (integrable_const (μ := μ) (1 : ℝ))
  refine hi.mono' (by
    have hm : Measurable (fun z : E × Ω => gaussianExponential t z.1 (U z.2) • U z.2) := by
      unfold gaussianExponential
      fun_prop
    exact hm.aestronglyMeasurable) ?_
  have hb : ∀ᵐ z ∂(stdGaussian E).prod μ, ‖U z.2‖ ≤ R :=
    (quasiMeasurePreserving_snd (μ := stdGaussian E) (ν := μ)).tendsto_ae.eventually hUbound
  filter_upwards [hb] with z hu
  simp only [mul_one]
  rw [norm_smul]
  exact mul_le_mul (norm_gaussianExponential_le t R hR z.1 (U z.2) hu) hu
    (norm_nonneg _) (Real.exp_pos _).le

/-- Gaussian square integrability from an integrable growth bound, independent
of the later exact replica calculation. -/
theorem memLp_two_bounded_gaussianVectorNumerator (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    MemLp (gaussianVectorNumerator μ t U) 2 (stdGaussian E) := by
  refine ((memLp_two_exp_norm_stdGaussian (E := E) (|t| * R)).mul_const R).mono'
    (measurable_gaussianVectorNumerator t U hUmeas).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun g =>
    norm_bounded_gaussianVectorNumerator_le t g U hUmeas R hR hUbound

/-- Bochner centering cancels the signed first replica moment. -/
theorem integral_prod_inner_eq_zero_of_centered (U : Ω → E) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    ∫ ω, ⟪U ω.1, U ω.2⟫ ∂μ.prod μ = 0 := by
  have hi : Integrable (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫) (μ.prod μ) :=
    integrable_of_ae_abs_bound _ (by fun_prop) (R ^ 2)
      (ae_abs_replica_inner_le U R hR hUbound)
  rw [integral_prod _ hi]
  simp_rw [integral_inner (integrable_bounded_signal U hUmeas R hUbound), hcenter,
    inner_zero_right, integral_zero]

/-- Joint integrability survives the affine Gaussian mixing used by Mehler. -/
theorem integrable_bounded_gaussianVectorKernel_affine (t ρ σ : ℝ) (g : E)
    (U : Ω → E) (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Integrable (fun z : E × Ω =>
      gaussianExponential t (ρ • g + σ • z.1) (U z.2) • U z.2)
        ((stdGaussian E).prod μ) := by
  have hi := integrable_bounded_gaussianExponential_affine t ρ σ g U (fun _ => 1)
    hUmeas measurable_const R 1 hR (by positivity) hUbound (by simp)
  have hm : Measurable (fun z : E × Ω =>
      gaussianExponential t (ρ • g + σ • z.1) (U z.2) • U z.2) := by
    unfold gaussianExponential
    fun_prop
  refine (hi.norm.mul_const R).mono' hm.aestronglyMeasurable ?_
  have hb : ∀ᵐ z ∂(stdGaussian E).prod μ, ‖U z.2‖ ≤ R :=
    (quasiMeasurePreserving_snd (μ := stdGaussian E) (ν := μ)).tendsto_ae.eventually hUbound
  filter_upwards [hb] with z hu
  simp only [one_mul, norm_smul]
  exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

/-- Mehler commutation for the genuine vector posterior numerator. -/
theorem integral_bounded_gaussianVectorNumerator_mehler (t ρ σ : ℝ)
    (hrotation : ρ ^ 2 + σ ^ 2 = 1) (g : E) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ∫ h, gaussianVectorNumerator μ t U (ρ • g + σ • h) ∂stdGaussian E =
      gaussianVectorNumerator μ (t * ρ) U g := by
  unfold gaussianVectorNumerator
  rw [integral_integral_swap
    (integrable_bounded_gaussianVectorKernel_affine t ρ σ g U hUmeas R hR hUbound)]
  simp_rw [integral_smul_const, integral_gaussianExponential_mehler t ρ σ hrotation]

/-- Actual zero-anchor likelihood mean, normalized by its actual partition. -/
def gaussianVectorLikelihoodMean (μ : Measure Ω) (t : ℝ) (U : Ω → E) (g : E) : E :=
  (gaussianTiltPartition μ 0 t 0 U g)⁻¹ • gaussianVectorNumerator μ t U g

theorem measurable_gaussianVectorLikelihoodMean (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) : Measurable (gaussianVectorLikelihoodMean μ t U) := by
  have hZ : Measurable (gaussianTiltPartition μ 0 t 0 U) :=
    measurable_gaussianWeightedNumerator t U (fun ω => Real.exp (0 * ⟪(0 : E), U ω⟫))
      hUmeas (by fun_prop)
  exact hZ.inv.smul (measurable_gaussianVectorNumerator t U hUmeas)

/-- Normalization has finite norm and a genuine Lᵖ carrier; it is controlled
by the pointwise Jensen denominator bound. -/
theorem gaussianVectorLikelihoodMean_memLp_bound (t : ℝ) (p : ℝ≥0∞)
    (U : Ω → E) (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hsmall : t ^ 2 * R ^ 2 ≤ 1) (hN : MemLp (gaussianVectorNumerator μ t U) p (stdGaussian E)) :
    MemLp (gaussianVectorLikelihoodMean μ t U) p (stdGaussian E) ∧
      eLpNorm (gaussianVectorLikelihoodMean μ t U) p (stdGaussian E) ≤
        2 * eLpNorm (gaussianVectorNumerator μ t U) p (stdGaussian E) := by
  have hmeas : AEStronglyMeasurable (gaussianVectorLikelihoodMean μ t U) (stdGaussian E) :=
    (measurable_gaussianVectorLikelihoodMean (μ := μ) t U hUmeas).aestronglyMeasurable
  have hpoint : ∀ᵐ g ∂stdGaussian E,
      ‖gaussianVectorLikelihoodMean μ t U g‖ ≤ 2 * ‖gaussianVectorNumerator μ t U g‖ := by
    filter_upwards [] with g
    have hZ := gaussianTiltPartition_lower_half 0 t 0 U g hUmeas R hR hUbound hcenter hsmall
    have hpos := gaussianTiltPartition_pos 0 t 0 U g hUmeas R hR hUbound hcenter
    have hinv : |(gaussianTiltPartition μ 0 t 0 U g)⁻¹| ≤ 2 := by
      rw [abs_inv, abs_of_pos hpos, inv_le_iff_one_le_mul₀ hpos]
      linarith
    unfold gaussianVectorLikelihoodMean
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  refine ⟨(hN.const_smul (2 : ℝ)).mono hmeas ?_, ?_⟩
  · simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      using hpoint
  · simpa only [ENNReal.ofReal_ofNat] using
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hpoint p

section FiniteCoordinates

variable {ι : Type*} [Fintype ι]

theorem gaussianVectorNumerator_apply (t : ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (g : EuclideanSpace ℝ ι) (i : ι) :
    gaussianVectorNumerator μ t U g i =
      gaussianWeightedNumerator μ t (fun ω => U ω i) U g := by
  have hi := integrable_bounded_gaussianVectorNumerator_section t g U hUmeas R hR hUbound
  have heq := (EuclideanSpace.proj i).integral_comp_comm hi
  simpa only [gaussianVectorNumerator, gaussianWeightedNumerator,
    Function.comp_apply, map_smul, smul_eq_mul, EuclideanSpace.coe_proj, mul_comm] using heq.symm

/-- The exact vector norm-square replica identity for an actual bounded law. -/
theorem integral_norm_sq_bounded_gaussianVectorNumerator (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ∫ g, ‖gaussianVectorNumerator μ t U g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ ω, ⟪U ω.1, U ω.2⟫ * Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) ∂μ.prod μ := by
  have hwbound (i : ι) : ∀ᵐ ω ∂μ, |U ω i| ≤ R := by
    filter_upwards [hUbound] with ω hω
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (U ω) i).trans hω
  have hsq (g : EuclideanSpace ℝ ι) : ‖gaussianVectorNumerator μ t U g‖ ^ 2 =
      ∑ i, (gaussianWeightedNumerator μ t (fun ω => U ω i) U g) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [gaussianVectorNumerator_apply t U hUmeas R hR hUbound]
    simp
  simp_rw [hsq]
  rw [integral_finsetSum]
  · have hrep (i : ι) := integral_sq_bounded_gaussianWeightedNumerator t U
      (fun ω => U ω i) hUmeas (by fun_prop) R R hR hR hUbound (hwbound i)
    simp_rw [hrep]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards [] with ω
      rw [← Finset.sum_mul, PiLp.inner_apply]
      simp [RCLike.inner_apply, mul_comm]
    · intro i _
      have hj := integrable_bounded_gaussianReplica t U (fun ω => U ω i)
        hUmeas (by fun_prop) R R hR hR hUbound (hwbound i)
      have hi := hj.integral_prod_right
      have heq (ω : Ω × Ω) :
          (∫ g, (U ω.1 i * gaussianExponential t g (U ω.1)) *
            (U ω.2 i * gaussianExponential t g (U ω.2))
              ∂stdGaussian (EuclideanSpace ℝ ι)) =
          (U ω.1 i * U ω.2 i) * Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) := by
        have heq (g : EuclideanSpace ℝ ι) :
            (U ω.1 i * gaussianExponential t g (U ω.1)) *
              (U ω.2 i * gaussianExponential t g (U ω.2)) =
            (U ω.1 i * U ω.2 i) *
              (gaussianExponential t g (U ω.1) * gaussianExponential t g (U ω.2)) := by ring
        simp_rw [heq]
        rw [integral_const_mul, integral_gaussianExponential_mul]
      simpa only [heq] using hi
  · intro i _
    exact (memLp_two_iff_integrable_sq
      (measurable_gaussianWeightedNumerator t U (fun ω => U ω i) hUmeas (by fun_prop)).aestronglyMeasurable).mp
      (memLp_two_bounded_gaussianWeightedNumerator t U (fun ω => U ω i)
        hUmeas (by fun_prop) R R hR hR hUbound (hwbound i))

/-- The actual centered vector replica, with its constant term removed. -/
theorem integral_norm_sq_bounded_gaussianVectorNumerator_centered (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    ∫ g, ‖gaussianVectorNumerator μ t U g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ ω, ⟪U ω.1, U ω.2⟫ *
        (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1) ∂μ.prod μ := by
  have hb := ae_abs_replica_inner_le U R hR hUbound
  have hic := integrable_of_ae_abs_bound (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫)
    (by fun_prop) (R ^ 2) hb
  have hie := integrable_of_ae_abs_bound
    (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ * Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫))
    (by fun_prop) (R ^ 2 * Real.exp (t ^ 2 * R ^ 2)) (by
      filter_upwards [hb] with ω hω
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul hω (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) (sq_nonneg _)))
        (Real.exp_pos _).le (sq_nonneg _))
  rw [integral_norm_sq_bounded_gaussianVectorNumerator t U hUmeas R hR hUbound]
  have heq (ω : Ω × Ω) : ⟪U ω.1, U ω.2⟫ *
      (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1) =
      ⟪U ω.1, U ω.2⟫ * Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) -
        ⟪U ω.1, U ω.2⟫ := by ring
  simp_rw [heq]
  rw [integral_sub hie hic, integral_prod_inner_eq_zero_of_centered U hUmeas R hR hUbound hcenter,
    sub_zero]

/-- Dimension-free L² bound with the exact Frobenius square of the second
moment matrix. Centering turns this second moment into the covariance. -/
theorem integral_norm_sq_bounded_gaussianVectorNumerator_le_frobenius (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    ∫ g, ‖gaussianVectorNumerator μ t U g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * t ^ 2 * frobeniusSq (secondMomentMatrix (μ := μ) U) := by
  have hb := ae_abs_replica_inner_le U R hR hUbound
  have hpoint : ∀ᵐ ω ∂μ.prod μ,
      |⟪U ω.1, U ω.2⟫ * (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1)| ≤
        2 * t ^ 2 * ⟪U ω.1, U ω.2⟫ ^ 2 := by
    filter_upwards [hb] with ω hω
    have hs : |t ^ 2 * ⟪U ω.1, U ω.2⟫| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hω (sq_nonneg _)).trans hsmall
    rw [abs_mul]
    calc
      _ ≤ |⟪U ω.1, U ω.2⟫| * (2 * |t ^ 2 * ⟪U ω.1, U ω.2⟫|) :=
        mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le hs) (abs_nonneg _)
      _ = _ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        nlinarith [sq_abs ⟪U ω.1, U ω.2⟫]
  have hisq := integrable_of_ae_abs_bound
    (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ ^ 2) (by fun_prop) (R ^ 4) (by
      filter_upwards [hb] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs ⟪U ω.1, U ω.2⟫,
        mul_self_le_mul_self (abs_nonneg ⟪U ω.1, U ω.2⟫) hω])
  have hi := (hisq.const_mul (2 * t ^ 2)).mono'
    (by have hm : Measurable (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ *
      (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1)) := by fun_prop
        exact hm.aestronglyMeasurable)
    (by simpa only [Real.norm_eq_abs] using hpoint)
  rw [integral_norm_sq_bounded_gaussianVectorNumerator_centered t U hUmeas R hR hUbound hcenter]
  calc
    _ ≤ ∫ ω, 2 * t ^ 2 * ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ := by
      apply integral_mono_ae hi (hisq.const_mul _)
      filter_upwards [hpoint] with ω hω
      exact (le_abs_self _).trans hω
    _ = _ := by rw [integral_const_mul,
      integral_prod_inner_sq_eq_frobeniusSq_of_bounded U hUmeas R hR hUbound]

omit [IsProbabilityMeasure μ] in
/-- The Gaussian L² norm is bounded using its actual Bochner norm-square integral. -/
theorem eLpNorm_two_le_of_integral_norm_sq_le {F : Type*} [NormedAddCommGroup F]
    (f : Ω → F) (hf : MemLp f 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ C ^ 2) : eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  have hs : Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ C := by
    calc
      _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hbound
      _ = C := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
  apply ENNReal.ofReal_le_ofReal
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
    inv_eq_one_div, ← Real.sqrt_eq_rpow] using hs

theorem eLpNorm_two_bounded_gaussianVectorNumerator_le_frobenius (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    eLpNorm (gaussianVectorNumerator μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.sqrt (2 * t ^ 2 * frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  have hn : 0 ≤ frobeniusSq (secondMomentMatrix (μ := μ) U) := by
    unfold frobeniusSq
    positivity
  apply eLpNorm_two_le_of_integral_norm_sq_le _
    (memLp_two_bounded_gaussianVectorNumerator t U hUmeas R hR hUbound) _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  exact integral_norm_sq_bounded_gaussianVectorNumerator_le_frobenius t U hUmeas R hR
    hUbound hcenter hsmall

/-- Actual vector Mehler hypercontractivity transfers the amplified Frobenius
estimate to any permitted real exponent, with no coordinatewise estimate. -/
theorem gaussianVectorNumerator_hypercontractive_frobenius (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    MemLp (gaussianVectorNumerator μ (t * ρ) U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianVectorNumerator μ (t * ρ) U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.sqrt (2 * t ^ 2 * frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  have hrotation : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [sq_abs ρ,
      mul_self_le_mul_self (abs_nonneg ρ) hρ])]
    ring
  have heq : gaussianMehler ρ (gaussianVectorNumerator μ t U) =
      gaussianVectorNumerator μ (t * ρ) U := by
    funext g
    exact integral_bounded_gaussianVectorNumerator_mehler t ρ _ hrotation g U hUmeas R hR hUbound
  have h := gaussianMehler_hypercontractive ρ p hp hρ hρp
    (memLp_two_bounded_gaussianVectorNumerator t U hUmeas R hR hUbound)
  rw [heq] at h
  exact ⟨h.1, h.2.trans (eLpNorm_two_bounded_gaussianVectorNumerator_le_frobenius
    t U hUmeas R hR hUbound hcenter hsmall)⟩

/-- Bounded zero-anchor likelihood means inherit the exact covariance factor
at the amplified strength required by Gaussian hypercontractivity. -/
theorem gaussianVectorLikelihoodMean_hypercontractive_frobenius (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    MemLp (gaussianVectorLikelihoodMean μ (t * ρ) U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianVectorLikelihoodMean μ (t * ρ) U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      2 * ENNReal.ofReal (Real.sqrt (2 * t ^ 2 * frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  have hN := gaussianVectorNumerator_hypercontractive_frobenius t ρ p hp hρ hρp U
    hUmeas R hR hUbound hcenter hsmall
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, mul_self_le_mul_self (abs_nonneg ρ) hρ]
  have hs : (t * ρ) ^ 2 * R ^ 2 ≤ 1 := by
    calc
      _ = (t ^ 2 * R ^ 2) * ρ ^ 2 := by ring
      _ ≤ (t ^ 2 * R ^ 2) * 1 := mul_le_mul_of_nonneg_left hρsq (by positivity)
      _ ≤ 1 := by simpa using hsmall
  have h := gaussianVectorLikelihoodMean_memLp_bound (t * ρ) (ENNReal.ofReal p) U
    hUmeas R hR hUbound hcenter hs hN.1
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hN.2 (by positivity))⟩

end FiniteCoordinates

end SqrtDiffusion.Posterior
