import SqrtDiffusion.Posterior.GaussianVectorReplica
import SqrtDiffusion.Posterior.GaussianBochnerReplica

/-! # Gaussian linear likelihood remainders

The raw remainder subtracts the constant and linear Gaussian terms before
integration. Signed replica kernels remain signed until the absolute bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual scalar likelihood with its constant and linear terms removed. -/
def gaussianLinearRemainderKernel (t : ℝ) (g u : E) : ℝ :=
  gaussianExponential t g u - 1 - t * ⟪u, g⟫

theorem memLp_two_gaussianExponential (t : ℝ) (u : E) :
    MemLp (fun g => gaussianExponential t g u) 2 (stdGaussian E) := by
  apply (memLp_two_iff_integrable_sq (by unfold gaussianExponential; fun_prop)).mpr
  simpa only [pow_two] using integrable_gaussianExponential_mul t u u

theorem memLp_two_gaussianLinearRemainderKernel (t : ℝ) (u : E) :
    MemLp (fun g => gaussianLinearRemainderKernel t g u) 2 (stdGaussian E) :=
  ((memLp_two_gaussianExponential t u).sub (memLp_const (1 : ℝ))).sub
    (((IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner u).const_mul t)

theorem integrable_gaussianLinearRemainderKernel_mul (t : ℝ) (u v : E) :
    Integrable (fun g => gaussianLinearRemainderKernel t g u * gaussianLinearRemainderKernel t g v)
      (stdGaussian E) :=
  (memLp_two_gaussianLinearRemainderKernel t u).integrable_mul
    (memLp_two_gaussianLinearRemainderKernel t v)

/-- Fixed-signal Gaussian sections remain integrable after affine mixing. -/
theorem integrable_gaussianExponential_affine (t ρ σ : ℝ) (g u : E) :
    Integrable (fun h => gaussianExponential t (ρ • g + σ • h) u) (stdGaussian E) := by
  have heq (h : E) : gaussianExponential t (ρ • g + σ • h) u =
      Real.exp (t * ρ * ⟪u, g⟫ - t ^ 2 * ‖u‖ ^ 2 / 2) *
        Real.exp ((t * σ) * ⟪u, h⟫) := by
    unfold gaussianExponential
    rw [← Real.exp_add, inner_add_right, inner_smul_right, inner_smul_right]
    congr 1
    ring
  simp_rw [heq]
  exact (integrable_exp_inner_stdGaussian u (t * σ)).const_mul _

/-- Mehler scales the subtracted linear amplitude by exactly `ρ`. -/
theorem integral_gaussianLinearRemainderKernel_mehler (t ρ σ : ℝ)
    (hrotation : ρ ^ 2 + σ ^ 2 = 1) (g u : E) :
    ∫ h, gaussianLinearRemainderKernel t (ρ • g + σ • h) u ∂stdGaussian E =
      gaussianLinearRemainderKernel (t * ρ) g u := by
  have hiP : Integrable (fun h : E => ⟪u, h⟫) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).const_inner u
  have hiA : Integrable (fun h : E => ⟪u, ρ • g + σ • h⟫) (stdGaussian E) := by
    simp only [inner_add_right, inner_smul_right]
    exact (integrable_const _).add (hiP.const_mul σ)
  unfold gaussianLinearRemainderKernel
  rw [integral_sub (f := fun h => gaussianExponential t (ρ • g + σ • h) u - 1)
    (g := fun h => t * ⟪u, ρ • g + σ • h⟫)
    ((integrable_gaussianExponential_affine t ρ σ g u).sub (integrable_const (1 : ℝ))) (hiA.const_mul t),
    integral_sub (f := fun h => gaussianExponential t (ρ • g + σ • h) u)
      (g := fun _ => (1 : ℝ)) (integrable_gaussianExponential_affine t ρ σ g u) (integrable_const _),
    integral_gaussianExponential_mehler t ρ σ hrotation, integral_const_mul]
  simp only [inner_add_right, inner_smul_right]
  rw [integral_add (f := fun _ => ρ * ⟪u, g⟫) (g := fun h => σ * ⟪u, h⟫)
    (integrable_const _) (hiP.const_mul σ)]
  simp_rw [integral_const_mul]
  rw [show (∫ h : E, ⟪u, h⟫ ∂stdGaussian E) = 0 from integral_strongDual_stdGaussian (innerSL ℝ u)]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An elementary growth bound used only to establish genuine integrability. -/
theorem norm_gaussianLinearRemainderKernel_le (t R : ℝ) (hR : 0 ≤ R)
    (g u : E) (hu : ‖u‖ ≤ R) :
    ‖gaussianLinearRemainderKernel t g u‖ ≤
      (2 + |t| * R) * Real.exp ((|t| * R + 1) * ‖g‖) := by
  let K := |t| * R
  have hK : 0 ≤ K := mul_nonneg (abs_nonneg _) hR
  have hE : Real.exp (K * ‖g‖) ≤ Real.exp ((K + 1) * ‖g‖) := by
    apply Real.exp_le_exp.mpr
    nlinarith [norm_nonneg g]
  have h1 : 1 ≤ Real.exp ((K + 1) * ‖g‖) := Real.one_le_exp (by positivity)
  have hnorm : ‖g‖ ≤ Real.exp ((K + 1) * ‖g‖) := by
    have h := Real.add_one_le_exp ‖g‖
    have he : Real.exp ‖g‖ ≤ Real.exp ((K + 1) * ‖g‖) := by
      apply Real.exp_le_exp.mpr
      nlinarith [norm_nonneg g]
    linarith
  have hp : ‖t * ⟪u, g⟫‖ ≤ K * ‖g‖ := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u g) (abs_nonneg t)).trans
      (by dsimp [K]; nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg g), abs_nonneg t])
  calc
    _ ≤ (‖gaussianExponential t g u‖ + ‖(1 : ℝ)‖) + ‖t * ⟪u, g⟫‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ Real.exp (K * ‖g‖) + 1 + K * ‖g‖ := by
      simp only [norm_one]
      exact add_le_add (add_le_add (norm_gaussianExponential_le t R hR g u hu) le_rfl) hp
    _ ≤ (2 + K) * Real.exp ((K + 1) * ‖g‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm hK]

section ActualLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The raw vector linear remainder of the actual posterior likelihood. -/
def gaussianVectorLinearRemainder (μ : Measure Ω) (t : ℝ) (U : Ω → E) (g : E) : E :=
  ∫ ω, gaussianLinearRemainderKernel t g (U ω) • U ω ∂μ

theorem measurable_gaussianVectorLinearRemainder (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) : Measurable (gaussianVectorLinearRemainder μ t U) := by
  have hf : StronglyMeasurable (fun z : E × Ω =>
      gaussianLinearRemainderKernel t z.1 (U z.2) • U z.2) := by
    unfold gaussianLinearRemainderKernel gaussianExponential
    fun_prop
  exact hf.integral_prod_right'.measurable

theorem integrable_bounded_gaussianVectorLinearRemainder_section (t : ℝ) (g : E)
    (U : Ω → E) (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Integrable (fun ω => gaussianLinearRemainderKernel t g (U ω) • U ω) μ := by
  refine (integrable_const ((2 + |t| * R) * Real.exp ((|t| * R + 1) * ‖g‖) * R)).mono'
    (by unfold gaussianLinearRemainderKernel gaussianExponential; fun_prop) ?_
  filter_upwards [hUbound] with ω hu
  rw [norm_smul]
  exact mul_le_mul (norm_gaussianLinearRemainderKernel_le t R hR g (U ω) hu) hu
    (norm_nonneg _) (by positivity)

theorem norm_bounded_gaussianVectorLinearRemainder_le (t : ℝ) (g : E)
    (U : Ω → E) (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ‖gaussianVectorLinearRemainder μ t U g‖ ≤
      ((2 + |t| * R) * R) * Real.exp ((|t| * R + 1) * ‖g‖) := by
  unfold gaussianVectorLinearRemainder
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ _ : Ω, ((2 + |t| * R) * R) * Real.exp ((|t| * R + 1) * ‖g‖) ∂μ := by
      apply integral_mono_ae
        (integrable_bounded_gaussianVectorLinearRemainder_section t g U hUmeas R hR hUbound).norm
        (integrable_const _)
      filter_upwards [hUbound] with ω hu
      rw [norm_smul]
      calc
        _ ≤ ((2 + |t| * R) * Real.exp ((|t| * R + 1) * ‖g‖)) * R :=
          mul_le_mul (norm_gaussianLinearRemainderKernel_le t R hR g (U ω) hu) hu
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := by simp

theorem memLp_two_bounded_gaussianVectorLinearRemainder (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    MemLp (gaussianVectorLinearRemainder μ t U) 2 (stdGaussian E) := by
  refine ((memLp_two_exp_norm_stdGaussian (E := E) (|t| * R + 1)).const_mul
    ((2 + |t| * R) * R)).mono'
    (measurable_gaussianVectorLinearRemainder t U hUmeas).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun g =>
    norm_bounded_gaussianVectorLinearRemainder_le t g U hUmeas R hR hUbound

/-- Actual joint absolute integrability of the signed vector-remainder replica. -/
theorem integrable_bounded_gaussianVectorLinearReplica (t : ℝ) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Integrable (fun z : E × (Ω × Ω) => ⟪U z.2.1, U z.2.2⟫ *
      (gaussianLinearRemainderKernel t z.1 (U z.2.1) *
        gaussianLinearRemainderKernel t z.1 (U z.2.2))) ((stdGaussian E).prod (μ.prod μ)) := by
  let K := |t| * R + 1
  let A := 2 + |t| * R
  have hi := ((integrable_exp_norm_stdGaussian (E := E) (2 * K)).const_mul (R ^ 2 * A ^ 2)).mul_prod
    (integrable_const (μ := μ.prod μ) (1 : ℝ))
  have hm : Measurable (fun z : E × (Ω × Ω) => ⟪U z.2.1, U z.2.2⟫ *
      (gaussianLinearRemainderKernel t z.1 (U z.2.1) *
        gaussianLinearRemainderKernel t z.1 (U z.2.2))) := by
    unfold gaussianLinearRemainderKernel gaussianExponential
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable ?_
  have hb := ae_abs_replica_inner_le U R hR hUbound
  have hbc : ∀ᵐ z ∂(stdGaussian E).prod (μ.prod μ), |⟪U z.2.1, U z.2.2⟫| ≤ R ^ 2 :=
    (quasiMeasurePreserving_snd (μ := stdGaussian E) (ν := μ.prod μ)).tendsto_ae.eventually hb
  have hb1 : ∀ᵐ ω ∂μ.prod μ, ‖U ω.1‖ ≤ R :=
    (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hUbound
  have hb2 : ∀ᵐ ω ∂μ.prod μ, ‖U ω.2‖ ≤ R :=
    (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hUbound
  have hz1 := (quasiMeasurePreserving_snd (μ := stdGaussian E) (ν := μ.prod μ)).tendsto_ae.eventually hb1
  have hz2 := (quasiMeasurePreserving_snd (μ := stdGaussian E) (ν := μ.prod μ)).tendsto_ae.eventually hb2
  filter_upwards [hbc, hz1, hz2] with z hc h1 h2
  rw [mul_one, norm_mul, norm_mul, Real.norm_eq_abs]
  calc
    _ ≤ R ^ 2 * ((A * Real.exp (K * ‖z.1‖)) * (A * Real.exp (K * ‖z.1‖))) := by
      apply mul_le_mul hc _ (by positivity) (sq_nonneg R)
      exact mul_le_mul (norm_gaussianLinearRemainderKernel_le t R hR z.1 (U z.2.1) h1)
        (norm_gaussianLinearRemainderKernel_le t R hR z.1 (U z.2.2) h2)
        (norm_nonneg _) (by dsimp [A]; positivity)
    _ = _ := by rw [show (2 * K) * ‖z.1‖ = K * ‖z.1‖ + K * ‖z.1‖ by ring, Real.exp_add]; ring

/-- True joint Bochner integrability after affine Gaussian mixing. -/
theorem integrable_bounded_gaussianVectorLinearRemainder_affine (t ρ σ : ℝ) (g : E)
    (U : Ω → E) (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Integrable (fun z : E × Ω =>
      gaussianLinearRemainderKernel t (ρ • g + σ • z.1) (U z.2) • U z.2)
        ((stdGaussian E).prod μ) := by
  have hi := integrable_bounded_gaussianAffineKernel (gaussianLinearRemainderKernel t)
    (by unfold gaussianLinearRemainderKernel gaussianExponential; fun_prop)
    (2 + |t| * R) 0 (|t| * R + 1) R 1 (by positivity) (by positivity)
    (by positivity) (by positivity)
    (fun x u hu => by simpa only [zero_mul, add_zero] using
      norm_gaussianLinearRemainderKernel_le t R hR x u hu)
    ρ σ g U (fun _ => 1) hUmeas measurable_const hUbound (by simp)
  have hm : Measurable (fun z : E × Ω =>
      gaussianLinearRemainderKernel t (ρ • g + σ • z.1) (U z.2) • U z.2) := by
    unfold gaussianLinearRemainderKernel gaussianExponential
    fun_prop
  refine (hi.norm.mul_const R).mono' hm.aestronglyMeasurable ?_
  have hb : ∀ᵐ z ∂(stdGaussian E).prod μ, ‖U z.2‖ ≤ R :=
    (quasiMeasurePreserving_snd (μ := stdGaussian E) (ν := μ)).tendsto_ae.eventually hUbound
  filter_upwards [hb] with z hu
  simp only [one_mul, norm_smul]
  exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

/-- Mehler commutes with the raw vector remainder and its subtracted linear term. -/
theorem integral_bounded_gaussianVectorLinearRemainder_mehler (t ρ σ : ℝ)
    (hrotation : ρ ^ 2 + σ ^ 2 = 1) (g : E) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ∫ h, gaussianVectorLinearRemainder μ t U (ρ • g + σ • h) ∂stdGaussian E =
      gaussianVectorLinearRemainder μ (t * ρ) U g := by
  unfold gaussianVectorLinearRemainder
  rw [integral_integral_swap
    (integrable_bounded_gaussianVectorLinearRemainder_affine t ρ σ g U hUmeas R hR hUbound)]
  simp_rw [integral_smul_const, integral_gaussianLinearRemainderKernel_mehler t ρ σ hrotation]

end ActualLaw

section FiniteCoordinates

variable {ι : Type*} [Fintype ι]

/-- Mixed first Gaussian likelihood moment from the proved product-Gaussian moments. -/
theorem integral_inner_mul_gaussianExponential_toLp (t : ℝ) (u v : ι → ℝ) :
    ∫ g : EuclideanSpace ℝ ι, ⟪WithLp.toLp 2 u, g⟫ *
      gaussianExponential t g (WithLp.toLp 2 v) ∂stdGaussian (EuclideanSpace ℝ ι) =
        t * dotProduct u v := by
  classical
  rw [← map_pi_eq_stdGaussian (ι := ι), integral_map]
  · simp only [gaussianExponential_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp_rw [dotProduct_comm _ u]
    change (∫ g, dotProduct u g * gaussianPiExponential (t • v) g ∂gaussianPi) = _
    rw [integral_gaussianPiLinear]
    simp only [dotProduct_smul, smul_eq_mul]
  · fun_prop
  · unfold gaussianExponential
    fun_prop

theorem integral_inner_mul_gaussianExponential (t : ℝ)
    (u v : EuclideanSpace ℝ ι) :
    ∫ g, ⟪u, g⟫ * gaussianExponential t g v ∂stdGaussian (EuclideanSpace ℝ ι) =
      t * ⟪u, v⟫ := by
  have h := integral_inner_mul_gaussianExponential_toLp t (WithLp.ofLp u) (WithLp.ofLp v)
  simpa only [WithLp.toLp_ofLp, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h

/-- Exact mixed second moment of Gaussian projections. -/
theorem integral_inner_mul_inner_stdGaussian (u v : EuclideanSpace ℝ ι) :
    ∫ g, ⟪u, g⟫ * ⟪v, g⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪u, v⟫ := by
  classical
  rw [← map_pi_eq_stdGaussian (ι := ι), integral_map]
  · have h := integral_gaussianPiLinearMul (fun _ : ι => 0) (WithLp.ofLp u) (WithLp.ofLp v)
    have heq (g : ι → ℝ) : gaussianPiExponential (fun _ => 0) g = 1 := by
      simp [gaussianPiExponential, gaussianScalarExponential]
    simpa only [heq, mul_one, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, WithLp.ofLp_toLp, dotProduct, mul_zero, Finset.sum_const_zero,
      zero_mul, add_zero, gaussianPi, mul_comm, one_mul] using h
  · fun_prop
  · fun_prop

/-- The exact signed linear-remainder kernel; positivity is not asserted. -/
theorem integral_gaussianLinearRemainderKernel_mul (t : ℝ)
    (u v : EuclideanSpace ℝ ι) :
    ∫ g, gaussianLinearRemainderKernel t g u * gaussianLinearRemainderKernel t g v
      ∂stdGaussian (EuclideanSpace ℝ ι) =
        Real.exp (t ^ 2 * ⟪u, v⟫) - 1 - t ^ 2 * ⟪u, v⟫ := by
  have hEu := (memLp_two_gaussianExponential t u)
  have hEv := (memLp_two_gaussianExponential t v)
  have hPu : MemLp (fun g => ⟪u, g⟫) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).const_inner u
  have hPv : MemLp (fun g => ⟪v, g⟫) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).const_inner v
  have hiEu := integrable_gaussianExponential t u
  have hiEv := integrable_gaussianExponential t v
  have hiEE := hEu.integrable_mul hEv
  have hiPEu := hPv.integrable_mul hEu
  have hiPEv := hPu.integrable_mul hEv
  have hiPP := hPu.integrable_mul hPv
  have hiPu := hPu.integrable (by norm_num)
  have hiPv := hPv.integrable (by norm_num)
  have heq (g : EuclideanSpace ℝ ι) :
      gaussianLinearRemainderKernel t g u * gaussianLinearRemainderKernel t g v =
        gaussianExponential t g u * gaussianExponential t g v - gaussianExponential t g u -
          t * (⟪v, g⟫ * gaussianExponential t g u) - gaussianExponential t g v + 1 +
          t * ⟪v, g⟫ - t * (⟪u, g⟫ * gaussianExponential t g v) + t * ⟪u, g⟫ +
          t ^ 2 * (⟪u, g⟫ * ⟪v, g⟫) := by
    unfold gaussianLinearRemainderKernel
    ring
  simp_rw [heq]
  rw [integral_add, integral_add, integral_sub, integral_add, integral_add,
    integral_sub, integral_sub, integral_sub]
  · simp only [integral_const_mul, integral_gaussianExponential_mul, integral_gaussianExponential,
      integral_inner_mul_gaussianExponential, integral_inner_mul_inner_stdGaussian,
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hmu : ∫ g, ⟪u, g⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = 0 :=
      integral_strongDual_stdGaussian (innerSL ℝ u)
    have hmv : ∫ g, ⟪v, g⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = 0 :=
      integral_strongDual_stdGaussian (innerSL ℝ v)
    rw [hmu, hmv, real_inner_comm v u]
    ring
  all_goals
    repeat'
      first
      | assumption
      | exact integrable_const _
      | apply Integrable.sub
      | apply Integrable.add
      | apply Integrable.neg
      | apply Integrable.const_mul

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The actual vector remainder has the signed replica prescribed by the
Gaussian moments, with all Fubini hypotheses proved from bounded support. -/
theorem integral_norm_sq_bounded_gaussianVectorLinearRemainder (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ∫ g, ‖gaussianVectorLinearRemainder μ t U g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ ω, ⟪U ω.1, U ω.2⟫ *
        (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1 - t ^ 2 * ⟪U ω.1, U ω.2⟫) ∂μ.prod μ := by
  have heq (g : EuclideanSpace ℝ ι) : ‖gaussianVectorLinearRemainder μ t U g‖ ^ 2 =
      ∫ ω, ⟪U ω.1, U ω.2⟫ *
        (gaussianLinearRemainderKernel t g (U ω.1) *
          gaussianLinearRemainderKernel t g (U ω.2)) ∂μ.prod μ := by
    rw [gaussianVectorLinearRemainder,
      norm_integral_sq_eq_integral_prod_inner _
        (by unfold gaussianLinearRemainderKernel gaussianExponential; fun_prop)
        (integrable_bounded_gaussianVectorLinearRemainder_section t g U hUmeas R hR hUbound)]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [real_inner_smul_left, inner_smul_right]
    ring
  simp_rw [heq]
  rw [integral_integral_swap (integrable_bounded_gaussianVectorLinearReplica t U hUmeas R hR hUbound)]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [integral_const_mul, integral_gaussianLinearRemainderKernel_mul]

/-- Absolute comparison of the signed replica extracts the precision squared
before using the exact covariance Frobenius identity. -/
theorem integral_norm_sq_bounded_gaussianVectorLinearRemainder_le_frobenius (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    ∫ g, ‖gaussianVectorLinearRemainder μ t U g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      t ^ 4 * R ^ 2 * frobeniusSq (secondMomentMatrix (μ := μ) U) := by
  have hb := ae_abs_replica_inner_le U R hR hUbound
  have hpoint : ∀ᵐ ω ∂μ.prod μ,
      |⟪U ω.1, U ω.2⟫ * (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1 -
        t ^ 2 * ⟪U ω.1, U ω.2⟫)| ≤ t ^ 4 * R ^ 2 * ⟪U ω.1, U ω.2⟫ ^ 2 := by
    filter_upwards [hb] with ω hω
    have hs : |t ^ 2 * ⟪U ω.1, U ω.2⟫| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hω (sq_nonneg _)).trans hsmall
    rw [abs_mul]
    calc
      _ ≤ |⟪U ω.1, U ω.2⟫| * (t ^ 2 * ⟪U ω.1, U ω.2⟫) ^ 2 :=
        mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hs) (abs_nonneg _)
      _ ≤ R ^ 2 * (t ^ 2 * ⟪U ω.1, U ω.2⟫) ^ 2 :=
        mul_le_mul_of_nonneg_right hω (sq_nonneg _)
      _ = _ := by ring
  have hisq := integrable_of_ae_abs_bound
    (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ ^ 2) (by fun_prop) (R ^ 4) (by
      filter_upwards [hb] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs ⟪U ω.1, U ω.2⟫,
        mul_self_le_mul_self (abs_nonneg ⟪U ω.1, U ω.2⟫) hω])
  have hm : Measurable (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ *
      (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1 - t ^ 2 * ⟪U ω.1, U ω.2⟫)) := by fun_prop
  have hi := (hisq.const_mul (t ^ 4 * R ^ 2)).mono' hm.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hpoint)
  rw [integral_norm_sq_bounded_gaussianVectorLinearRemainder t U hUmeas R hR hUbound]
  calc
    _ ≤ ∫ ω, t ^ 4 * R ^ 2 * ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ := by
      apply integral_mono_ae hi (hisq.const_mul _)
      filter_upwards [hpoint] with ω hω
      exact (le_abs_self _).trans hω
    _ = _ := by rw [integral_const_mul,
      integral_prod_inner_sq_eq_frobeniusSq_of_bounded U hUmeas R hR hUbound]

/-- Exact Frobenius scale for the raw linear-remainder L² norm. -/
theorem eLpNorm_two_bounded_gaussianVectorLinearRemainder_le_frobenius (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    eLpNorm (gaussianVectorLinearRemainder μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (t ^ 2 * R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  have hn : 0 ≤ frobeniusSq (secondMomentMatrix (μ := μ) U) := by unfold frobeniusSq; positivity
  apply eLpNorm_two_le_of_integral_norm_sq_le _
    (memLp_two_bounded_gaussianVectorLinearRemainder t U hUmeas R hR hUbound) _ (by positivity)
  have heq : (t ^ 2 * R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) ^ 2 =
      t ^ 4 * R ^ 2 * frobeniusSq (secondMomentMatrix (μ := μ) U) := by
    rw [mul_pow, Real.sq_sqrt hn]
    ring
  rw [heq]
  exact integral_norm_sq_bounded_gaussianVectorLinearRemainder_le_frobenius t U hUmeas R hR hUbound hsmall

/-- Actual vector hypercontractivity yields the amplified precision times
radius times covariance scale, with genuine Lᵖ membership. -/
theorem gaussianVectorLinearRemainder_hypercontractive_frobenius (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    MemLp (gaussianVectorLinearRemainder μ (t * ρ) U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianVectorLinearRemainder μ (t * ρ) U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (t ^ 2 * R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  have hrotation : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [sq_abs ρ,
      mul_self_le_mul_self (abs_nonneg ρ) hρ])]
    ring
  have heq : gaussianMehler ρ (gaussianVectorLinearRemainder μ t U) =
      gaussianVectorLinearRemainder μ (t * ρ) U := by
    funext g
    exact integral_bounded_gaussianVectorLinearRemainder_mehler t ρ _ hrotation g U hUmeas R hR hUbound
  have h := gaussianMehler_hypercontractive ρ p hp hρ hρp
    (memLp_two_bounded_gaussianVectorLinearRemainder t U hUmeas R hR hUbound)
  rw [heq] at h
  exact ⟨h.1, h.2.trans (eLpNorm_two_bounded_gaussianVectorLinearRemainder_le_frobenius
    t U hUmeas R hR hUbound hsmall)⟩

end FiniteCoordinates

end SqrtDiffusion.Posterior
