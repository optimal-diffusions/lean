import SqrtDiffusion.Posterior.GaussianVectorReplica
import SqrtDiffusion.Posterior.GaussianBochnerReplica

/-! # Unbounded signed-weight vector Gaussian likelihoods

All observation sections are justified by completing the Gaussian square.
Replica integrability is supplied by an actual signal exponential moment.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The true Bochner numerator with an arbitrary fixed scalar signal weight. -/
def gaussianWeightedVectorNumerator (μ : Measure Ω) (t : ℝ) (w : Ω → ℝ) (U : Ω → E) (g : E) : E :=
  ∫ ω, (w ω * gaussianExponential t g (U ω)) • U ω ∂μ

theorem measurable_gaussianWeightedVectorNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w) :
    Measurable (gaussianWeightedVectorNumerator μ t w U) := by
  have h : StronglyMeasurable (fun z : E × Ω => (w z.2 * gaussianExponential t z.1 (U z.2)) • U z.2) := by
    unfold gaussianExponential
    fun_prop
  exact h.integral_prod_right'.measurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Completing the square bounds each likelihood uniformly in its signal value. -/
theorem norm_gaussianExponential_le_exp_norm_sq (t : ℝ) (g u : E) :
    ‖gaussianExponential t g u‖ ≤ Real.exp (‖g‖ ^ 2 / 2) := by
  unfold gaussianExponential
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_monotone
  have h := norm_sub_sq_real (t • u) g
  rw [norm_smul, real_inner_smul_left] at h
  simp only [Real.norm_eq_abs, mul_pow, sq_abs] at h
  nlinarith [sq_nonneg ‖t • u - g‖]

theorem integrable_gaussianExponential_mix (t ρ σ : ℝ) (g u : E) :
    Integrable (fun h => gaussianExponential t (ρ • g + σ • h) u) (stdGaussian E) := by
  have heq (h : E) : gaussianExponential t (ρ • g + σ • h) u =
      Real.exp (t * ρ * ⟪u, g⟫ - t ^ 2 * ‖u‖ ^ 2 / 2) * Real.exp ((t * σ) * ⟪u, h⟫) := by
    simp only [gaussianExponential, inner_add_right, real_inner_smul_right, ← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  exact (integrable_exp_inner_stdGaussian u (t * σ)).const_mul _

omit [IsProbabilityMeasure μ] in
theorem integrable_weighted_gaussianVector_section (t : ℝ) (g : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (hweight : Integrable (fun ω => |w ω| * ‖U ω‖) μ) :
    Integrable (fun ω => (w ω * gaussianExponential t g (U ω)) • U ω) μ := by
  refine (hweight.const_mul (Real.exp (‖g‖ ^ 2 / 2))).mono'
    (by unfold gaussianExponential; fun_prop) ?_
  filter_upwards [] with ω
  rw [norm_smul, norm_mul, Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left (norm_gaussianExponential_le_exp_norm_sq t g (U ω)) (abs_nonneg (w ω))
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (U ω))]

theorem integrable_weighted_gaussianVector_mix (t ρ σ : ℝ) (hrot : ρ ^ 2 + σ ^ 2 = 1) (g : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (hweight : Integrable (fun ω => |w ω| * ‖U ω‖) μ) :
    Integrable (fun z : E × Ω => (w z.2 * gaussianExponential t (ρ • g + σ • z.1) (U z.2)) • U z.2)
      ((stdGaussian E).prod μ) := by
  let f := fun z : E × Ω => (w z.2 * gaussianExponential t (ρ • g + σ • z.1) (U z.2)) • U z.2
  have hmeas : Measurable f := by dsimp [f]; unfold gaussianExponential; fun_prop
  have hnorm (ω : Ω) : ∫ h, ‖f (h, ω)‖ ∂stdGaussian E =
      (|w ω| * ‖U ω‖) * gaussianExponential (t * ρ) g (U ω) := by
    have heq (h : E) : ‖f (h, ω)‖ = (|w ω| * ‖U ω‖) *
        gaussianExponential t (ρ • g + σ • h) (U ω) := by
      dsimp [f]
      rw [norm_smul, norm_mul, Real.norm_eq_abs]
      unfold gaussianExponential
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      ring
    simp_rw [heq]
    rw [integral_const_mul, integral_gaussianExponential_mehler t ρ σ hrot]
  apply (integrable_prod_iff' hmeas.aestronglyMeasurable).2
  refine ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun ω => by
      have h : Integrable (fun h => w ω * gaussianExponential t (ρ • g + σ • h) (U ω)) (stdGaussian E) :=
        (integrable_gaussianExponential_mix t ρ σ g (U ω)).const_mul _
      exact h.smul_const (U ω)
  · simp_rw [hnorm]
    refine (hweight.const_mul (Real.exp (‖g‖ ^ 2 / 2))).mono' ?_ ?_
    · have hm : Measurable (fun ω => (|w ω| * ‖U ω‖) * gaussianExponential (t * ρ) g (U ω)) := by
        unfold gaussianExponential
        fun_prop
      exact hm.aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (by unfold gaussianExponential; positivity)]
    have h := norm_gaussianExponential_le_exp_norm_sq (t * ρ) g (U ω)
    rw [Real.norm_of_nonneg (by unfold gaussianExponential; positivity)] at h
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg (w ω)) (norm_nonneg (U ω)))]

theorem integral_weighted_gaussianVectorNumerator_mehler (t ρ σ : ℝ) (hrot : ρ ^ 2 + σ ^ 2 = 1)
    (g : E) (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (hweight : Integrable (fun ω => |w ω| * ‖U ω‖) μ) :
    ∫ h, gaussianWeightedVectorNumerator μ t w U (ρ • g + σ • h) ∂stdGaussian E =
      gaussianWeightedVectorNumerator μ (t * ρ) w U g := by
  unfold gaussianWeightedVectorNumerator
  rw [integral_integral_swap (integrable_weighted_gaussianVector_mix t ρ σ hrot g U w hUmeas hwmeas hweight)]
  simp_rw [integral_smul_const, integral_const_mul, integral_gaussianExponential_mehler t ρ σ hrot]

/-- A natural signal-side envelope for absolute vector replica integrability. -/
def gaussianVectorReplicaEnvelope (t : ℝ) (w : Ω → ℝ) (U : Ω → E) (ω : Ω) : ℝ :=
  |w ω| * ‖U ω‖ * Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exp_inner_le_exp_half_norm_sq (t : ℝ) (u v : E) :
    Real.exp (t ^ 2 * ⟪u, v⟫) ≤
      Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2) * Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2) := by
  rw [← Real.exp_add]
  apply Real.exp_monotone
  have h : 2 * ⟪u, v⟫ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith [real_inner_le_norm u v, sq_nonneg (‖u‖ - ‖v‖)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_weight_of_replicaEnvelope (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (henv : Integrable (gaussianVectorReplicaEnvelope t w U) μ) :
    Integrable (fun ω => |w ω| * ‖U ω‖) μ := by
  refine henv.mono' ?_ ?_
  · have hm : Measurable (fun ω => |w ω| * ‖U ω‖) := by fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [] with ω
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    have he : 1 ≤ Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2) := Real.one_le_exp_iff.2 (by positivity)
    simpa only [mul_one, gaussianVectorReplicaEnvelope] using
      (mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg (w ω)) (norm_nonneg (U ω))))

theorem integrable_weighted_gaussianVectorReplica (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (henv : Integrable (gaussianVectorReplicaEnvelope t w U) μ) :
    Integrable (fun z : E × (Ω × Ω) =>
      (w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianExponential t z.1 (U z.2.2)) * ⟪U z.2.1, U z.2.2⟫)
      ((stdGaussian E).prod (μ.prod μ)) := by
  let f := fun z : E × (Ω × Ω) =>
    (w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
      (w z.2.2 * gaussianExponential t z.1 (U z.2.2)) * ⟪U z.2.1, U z.2.2⟫
  have hmeas : Measurable f := by dsimp [f]; unfold gaussianExponential; fun_prop
  have hnorm (p : Ω × Ω) : ∫ g, ‖f (g, p)‖ ∂stdGaussian E =
      |w p.1 * w p.2 * ⟪U p.1, U p.2⟫| * Real.exp (t ^ 2 * ⟪U p.1, U p.2⟫) := by
    have heq (g : E) : ‖f (g, p)‖ = |w p.1 * w p.2 * ⟪U p.1, U p.2⟫| *
        (gaussianExponential t g (U p.1) * gaussianExponential t g (U p.2)) := by
      dsimp [f]
      simp only [abs_mul, gaussianExponential, Real.abs_exp]
      ring
    simp_rw [heq]
    rw [integral_const_mul, integral_gaussianExponential_mul]
  apply (integrable_prod_iff' hmeas.aestronglyMeasurable).2
  refine ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun p => by
      have heq (g : E) : f (g, p) = (w p.1 * w p.2 * ⟪U p.1, U p.2⟫) *
          (gaussianExponential t g (U p.1) * gaussianExponential t g (U p.2)) := by dsimp [f]; ring
      simp_rw [heq]
      exact (integrable_gaussianExponential_mul t (U p.1) (U p.2)).const_mul _
  · simp_rw [hnorm]
    refine (henv.mul_prod henv).mono' (by fun_prop) ?_
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
    calc
      _ ≤ ((|w p.1| * ‖U p.1‖) * (|w p.2| * ‖U p.2‖)) *
          (Real.exp (t ^ 2 * ‖U p.1‖ ^ 2 / 2) * Real.exp (t ^ 2 * ‖U p.2‖ ^ 2 / 2)) := by
        apply mul_le_mul
        · rw [abs_mul, abs_mul]
          have h := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (U p.1) (U p.2))
            (mul_nonneg (abs_nonneg (w p.1)) (abs_nonneg (w p.2)))
          nlinarith
        · exact exp_inner_le_exp_half_norm_sq t _ _
        · positivity
        · positivity
      _ = _ := by dsimp [gaussianVectorReplicaEnvelope]; ring

theorem norm_sq_weighted_gaussianVectorNumerator_replica (t : ℝ) (g : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (hweight : Integrable (fun ω => |w ω| * ‖U ω‖) μ) :
    ‖gaussianWeightedVectorNumerator μ t w U g‖ ^ 2 =
      ∫ ω, (w ω.1 * gaussianExponential t g (U ω.1)) *
        (w ω.2 * gaussianExponential t g (U ω.2)) * ⟪U ω.1, U ω.2⟫ ∂μ.prod μ := by
  have h := norm_integral_sq_eq_integral_prod_inner
    (fun ω => (w ω * gaussianExponential t g (U ω)) • U ω)
    (by unfold gaussianExponential; fun_prop)
    (integrable_weighted_gaussianVector_section t g U w hUmeas hwmeas hweight)
  unfold gaussianWeightedVectorNumerator
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  ring

theorem memLp_two_weighted_gaussianVectorNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (henv : Integrable (gaussianVectorReplicaEnvelope t w U) μ) :
    MemLp (gaussianWeightedVectorNumerator μ t w U) 2 (stdGaussian E) := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_gaussianWeightedVectorNumerator t U w hUmeas hwmeas).aestronglyMeasurable).2
  have hi := (integrable_weighted_gaussianVectorReplica t U w hUmeas hwmeas henv).integral_prod_left
  have hweight := integrable_weight_of_replicaEnvelope t U w hUmeas hwmeas henv
  have heq (g : E) : (∫ ω, (w ω.1 * gaussianExponential t g (U ω.1)) *
      (w ω.2 * gaussianExponential t g (U ω.2)) * ⟪U ω.1, U ω.2⟫ ∂μ.prod μ) =
      ‖gaussianWeightedVectorNumerator μ t w U g‖ ^ 2 :=
    (norm_sq_weighted_gaussianVectorNumerator_replica t g U w hUmeas hwmeas hweight).symm
  simpa only [heq] using hi

theorem integral_norm_sq_weighted_gaussianVectorNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (henv : Integrable (gaussianVectorReplicaEnvelope t w U) μ) :
    ∫ g, ‖gaussianWeightedVectorNumerator μ t w U g‖ ^ 2 ∂stdGaussian E =
      ∫ ω, w ω.1 * w ω.2 * ⟪U ω.1, U ω.2⟫ * Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) ∂μ.prod μ := by
  have hweight := integrable_weight_of_replicaEnvelope t U w hUmeas hwmeas henv
  simp_rw [norm_sq_weighted_gaussianVectorNumerator_replica t _ U w hUmeas hwmeas hweight]
  rw [integral_integral_swap (integrable_weighted_gaussianVectorReplica t U w hUmeas hwmeas henv)]
  apply integral_congr_ae
  filter_upwards [] with ω
  have heq (g : E) : (w ω.1 * gaussianExponential t g (U ω.1)) *
      (w ω.2 * gaussianExponential t g (U ω.2)) * ⟪U ω.1, U ω.2⟫ =
      (w ω.1 * w ω.2 * ⟪U ω.1, U ω.2⟫) *
        (gaussianExponential t g (U ω.1) * gaussianExponential t g (U ω.2)) := by ring
  simp_rw [heq]
  rw [integral_const_mul, integral_gaussianExponential_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_replicaEnvelope_of_diagonal (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (hdiag : Integrable (fun ω => w ω ^ 2 * ‖U ω‖ ^ 2 * Real.exp (t ^ 2 * ‖U ω‖ ^ 2)) μ) :
    Integrable (gaussianVectorReplicaEnvelope t w U) μ := by
  have hm : Measurable (gaussianVectorReplicaEnvelope t w U) := by
    unfold gaussianVectorReplicaEnvelope
    fun_prop
  have heq (ω : Ω) : gaussianVectorReplicaEnvelope t w U ω ^ 2 =
      w ω ^ 2 * ‖U ω‖ ^ 2 * Real.exp (t ^ 2 * ‖U ω‖ ^ 2) := by
    unfold gaussianVectorReplicaEnvelope
    simp only [mul_pow, sq_abs]
    rw [pow_two (Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)), ← Real.exp_add, add_halves]
  have hi : MemLp (gaussianVectorReplicaEnvelope t w U) 2 μ :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (by simpa only [heq] using hdiag)
  exact hi.integrable (by norm_num)

theorem gaussianMehler_weightedVectorNumerator (t ρ : ℝ) (hρ : |ρ| ≤ 1)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (hweight : Integrable (fun ω => |w ω| * ‖U ω‖) μ) :
    gaussianMehler ρ (gaussianWeightedVectorNumerator μ t w U) =
      gaussianWeightedVectorNumerator μ (t * ρ) w U := by
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hrot : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  funext g
  exact integral_weighted_gaussianVectorNumerator_mehler t ρ _ hrot g U w hUmeas hwmeas hweight

theorem gaussianWeightedVectorNumerator_hypercontractive (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (henv : Integrable (gaussianVectorReplicaEnvelope t w U) μ) :
    MemLp (gaussianWeightedVectorNumerator μ (t * ρ) w U) (ENNReal.ofReal p) (stdGaussian E) ∧
    eLpNorm (gaussianWeightedVectorNumerator μ (t * ρ) w U) (ENNReal.ofReal p) (stdGaussian E) ≤
      eLpNorm (gaussianWeightedVectorNumerator μ t w U) 2 (stdGaussian E) := by
  have h := gaussianMehler_hypercontractive ρ p hp hρ hρp
    (memLp_two_weighted_gaussianVectorNumerator t U w hUmeas hwmeas henv)
  rw [gaussianMehler_weightedVectorNumerator t ρ hρ U w hUmeas hwmeas
    (integrable_weight_of_replicaEnvelope t U w hUmeas hwmeas henv)] at h
  exact h

end SqrtDiffusion.Posterior
