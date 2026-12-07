import SqrtDiffusion.Posterior.GaussianWeightedVectorReplica

/-! # Extracting the weighted mean from Gaussian vector replicas -/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

/-- A global exponential perturbation bound from the two tangent inequalities. -/
theorem abs_exp_sub_one_le_abs_mul_exp_abs (θ : ℝ) :
    |Real.exp θ - 1| ≤ |θ| * Real.exp |θ| := by
  by_cases hθ : 0 ≤ θ
  · have he : 1 ≤ Real.exp θ := Real.one_le_exp_iff.2 hθ
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp θ - 1), abs_of_nonneg hθ]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-θ)) (Real.exp_nonneg θ)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    nlinarith
  · have hθ : θ ≤ 0 := le_of_not_ge hθ
    have he : Real.exp θ ≤ 1 := Real.exp_le_one_iff.2 hθ
    rw [abs_of_nonpos (by linarith : Real.exp θ - 1 ≤ 0), abs_of_nonpos hθ]
    have h := Real.add_one_le_exp θ
    have hneg : 1 ≤ Real.exp (-θ) := Real.one_le_exp_iff.2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hneg (by linarith : 0 ≤ -θ)]

theorem abs_gaussianVectorReplica_remainder_le (t c : ℝ) :
    |c * (Real.exp (t ^ 2 * c) - 1)| ≤ t ^ 2 * c ^ 2 * Real.exp (t ^ 2 * |c|) := by
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_abs_mul_exp_abs (t ^ 2 * c)) (abs_nonneg c)
  rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at h
  convert h using 1
  rw [← sq_abs c]
  ring

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Positive weighted second-moment envelope, retaining its actual signal integral. -/
def gaussianVectorSecondMomentEnvelope (t : ℝ) (w : Ω → ℝ) (U : Ω → E) (ω : Ω) : ℝ :=
  |w ω| * ‖U ω‖ ^ 2 * Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exp_abs_inner_le_exp_half_norm_sq (t : ℝ) (u v : E) :
    Real.exp (t ^ 2 * |⟪u, v⟫|) ≤
      Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2) * Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2) := by
  rw [← Real.exp_add]
  apply Real.exp_monotone
  have h : 2 * |⟪u, v⟫| ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith [abs_real_inner_le_norm u v, sq_nonneg (‖u‖ - ‖v‖)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_weighted_gaussianVectorReplica_remainder_le (t w w' : ℝ) (u v : E) :
    |w * w' * ⟪u, v⟫ * (Real.exp (t ^ 2 * ⟪u, v⟫) - 1)| ≤
      t ^ 2 * (|w| * ‖u‖ ^ 2 * Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2)) *
        (|w'| * ‖v‖ ^ 2 * Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2)) := by
  have hc : ⟪u, v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg ⟪u, v⟫) (abs_real_inner_le_norm u v)
    nlinarith [sq_abs ⟪u, v⟫]
  have he := exp_abs_inner_le_exp_half_norm_sq t u v
  have heq : w * w' * ⟪u, v⟫ * (Real.exp (t ^ 2 * ⟪u, v⟫) - 1) =
      (w * w') * (⟪u, v⟫ * (Real.exp (t ^ 2 * ⟪u, v⟫) - 1)) := by ring
  rw [heq, abs_mul, abs_mul]
  calc
    _ ≤ (|w| * |w'|) * (t ^ 2 * ⟪u, v⟫ ^ 2 * Real.exp (t ^ 2 * |⟪u, v⟫|)) :=
      mul_le_mul_of_nonneg_left (abs_gaussianVectorReplica_remainder_le t _) (by positivity)
    _ ≤ (|w| * |w'|) * (t ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) *
        (Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2) * Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2))) := by
      gcongr
    _ = _ := by ring

theorem integral_weighted_inner_eq_norm_sq (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (hweight : Integrable (fun ω => |w ω| * ‖U ω‖) μ) :
    ∫ ω, w ω.1 * w ω.2 * ⟪U ω.1, U ω.2⟫ ∂μ.prod μ = ‖∫ ω, w ω • U ω ∂μ‖ ^ 2 := by
  have hi : Integrable (fun ω => w ω • U ω) μ := by
    simpa [gaussianExponential] using
      integrable_weighted_gaussianVector_section 0 0 U w hUmeas hwmeas hweight
  rw [norm_integral_sq_eq_integral_prod_inner (fun ω => w ω • U ω) (by fun_prop) hi]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  ring

theorem integral_norm_sq_weightedGaussianVector_le (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (henv : Integrable (gaussianVectorReplicaEnvelope t w U) μ)
    (hsecond : Integrable (gaussianVectorSecondMomentEnvelope t w U) μ) :
    ∫ g, ‖gaussianWeightedVectorNumerator μ t w U g‖ ^ 2 ∂stdGaussian E ≤
      ‖∫ ω, w ω • U ω ∂μ‖ ^ 2 + t ^ 2 * (∫ ω, gaussianVectorSecondMomentEnvelope t w U ω ∂μ) ^ 2 := by
  let C := fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫
  let Q := fun ω : Ω × Ω => w ω.1 * w ω.2
  let B := fun ω : Ω × Ω => Q ω * C ω * (Real.exp (t ^ 2 * C ω) - 1)
  let F := gaussianVectorSecondMomentEnvelope t w U
  have hweight := integrable_weight_of_replicaEnvelope t U w hUmeas hwmeas henv
  have hlin : Integrable (fun ω => Q ω * C ω) (μ.prod μ) := by
    refine (hweight.mul_prod hweight).mono' (by dsimp [Q, C]; fun_prop) ?_
    filter_upwards [] with ω
    dsimp [Q, C]
    rw [abs_mul, abs_mul]
    have h := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (U ω.1) (U ω.2))
      (mul_nonneg (abs_nonneg (w ω.1)) (abs_nonneg (w ω.2)))
    nlinarith
  have hB : ∀ ω : Ω × Ω, |B ω| ≤ t ^ 2 * (F ω.1 * F ω.2) := by
    intro ω
    have h := abs_weighted_gaussianVectorReplica_remainder_le t (w ω.1) (w ω.2) (U ω.1) (U ω.2)
    convert h using 1
    dsimp [F, gaussianVectorSecondMomentEnvelope]
    ring
  have hiBound : Integrable (fun ω : Ω × Ω => t ^ 2 * (F ω.1 * F ω.2)) (μ.prod μ) :=
    (hsecond.mul_prod hsecond).const_mul _
  have hiB : Integrable B (μ.prod μ) :=
    hiBound.mono' (by dsimp [B, C, Q]; fun_prop)
      (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hB ω)
  rw [integral_norm_sq_weighted_gaussianVectorNumerator t U w hUmeas hwmeas henv]
  have heq (ω : Ω × Ω) : Q ω * C ω * Real.exp (t ^ 2 * C ω) = Q ω * C ω + B ω := by dsimp [B]; ring
  change (∫ ω, Q ω * C ω * Real.exp (t ^ 2 * C ω) ∂μ.prod μ) ≤ _
  simp_rw [heq]
  rw [integral_add (f := fun ω => Q ω * C ω) (g := B) hlin hiB]
  have hmean : ∫ ω, Q ω * C ω ∂μ.prod μ = ‖∫ ω, w ω • U ω ∂μ‖ ^ 2 :=
    integral_weighted_inner_eq_norm_sq U w hUmeas hwmeas hweight
  rw [hmean]
  apply add_le_add le_rfl
  calc
    _ ≤ ∫ ω, t ^ 2 * (F ω.1 * F ω.2) ∂μ.prod μ :=
      integral_mono_ae hiB hiBound (Filter.Eventually.of_forall fun ω => (le_abs_self _).trans (hB ω))
    _ = _ := by rw [integral_const_mul, integral_prod_mul]; ring

end SqrtDiffusion.Posterior
