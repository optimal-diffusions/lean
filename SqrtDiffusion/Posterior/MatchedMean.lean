import SqrtDiffusion.Posterior.GaussianMatchedWeights
import SqrtDiffusion.Posterior.GaussianTiltQuotient
import SqrtDiffusion.Posterior.GaussianVectorReplica

/-! # The actual normalized positive-quadratic matched mean -/

noncomputable section
open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def matchedMeanPartition (μ : Measure Ω) (a : ℝ) (r : E) (U : Ω → E) (g : E) : ℝ :=
  ∫ ω, Real.exp (matchedMeanExponent a r g (U ω)) ∂μ

def matchedMeanNumerator (μ : Measure Ω) (a : ℝ) (r : E) (U : Ω → E) (g : E) : E :=
  ∫ ω, Real.exp (matchedMeanExponent a r g (U ω)) • U ω ∂μ

def matchedMean (μ : Measure Ω) (a : ℝ) (r : E) (U : Ω → E) (g : E) : E :=
  (matchedMeanPartition μ a r U g)⁻¹ • matchedMeanNumerator μ a r U g

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem matchedMeanNumerator_eq_weighted (a : ℝ) (ha : 0 ≤ a) (r : E) (U : Ω → E) :
    matchedMeanNumerator μ a r U = gaussianWeightedVectorNumerator μ (matchedMeanAmplitude a)
      (fun ω => matchedMeanWeight a r (U ω)) U := by
  funext g
  unfold matchedMeanNumerator gaussianWeightedVectorNumerator
  simp_rw [exp_matchedMeanExponent_eq_weight_likelihood a ha]

theorem measurable_matchedMeanNumerator (a : ℝ) (r : E) (U : Ω → E) (hUmeas : Measurable U) :
    Measurable (matchedMeanNumerator μ a r U) := by
  unfold matchedMeanNumerator
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold matchedMeanExponent
  fun_prop

theorem measurable_matchedMeanPartition (a : ℝ) (r : E) (U : Ω → E) (hUmeas : Measurable U) :
    Measurable (matchedMeanPartition μ a r U) := by
  unfold matchedMeanPartition
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold matchedMeanExponent
  fun_prop

theorem measurable_matchedMean (a : ℝ) (r : E) (U : Ω → E) (hUmeas : Measurable U) :
    Measurable (matchedMean μ a r U) :=
  ((measurable_matchedMeanPartition a r U hUmeas).inv).smul
    (measurable_matchedMeanNumerator a r U hUmeas)

omit [IsProbabilityMeasure μ] in
theorem integrable_matchedMeanExponent (a : ℝ) (r g : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D)
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable (fun ω => matchedMeanExponent a r g (U ω)) μ := by
  have hiU := integrable_matchedMeanSignal r U hUmeas D hD hexp
  have hiΘ := integrable_theta_pow_exp D 0 hD (by positivity) 1
    (by unfold matchedMeanStatistic; fun_prop) (fun ω => matchedMeanStatistic_nonneg r (U ω)) hexp
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at hiΘ
  have hiNorm : Integrable (fun ω => ‖U ω‖ ^ 2) μ := hiΘ.mono'
    (by fun_prop) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sq_le_matchedMeanStatistic r (U ω))
  have hig : Integrable (fun ω => ⟪U ω, g⟫) μ := by
    have h : Integrable (fun ω => ⟪g, U ω⟫) μ := (innerSL ℝ g).integrable_comp hiU
    exact h.congr (Filter.Eventually.of_forall fun ω => (real_inner_comm g (U ω)).symm)
  unfold matchedMeanExponent
  exact (((hig.const_mul _).sub ((innerSL ℝ r).integrable_comp hiU |>.const_mul a)).add
    ((hiNorm.const_mul a).div_const 2)).div_const _

omit [IsProbabilityMeasure μ] in
theorem integrable_exp_matchedMeanExponent (a : ℝ) (ha : 0 ≤ a) (r g : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (haD : a ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable (fun ω => Real.exp (matchedMeanExponent a r g (U ω))) μ := by
  have hi := (integrable_matchedMeanWeight a ha r U hUmeas D hD haD hexp).const_mul
    (Real.exp (‖g‖ ^ 2 / 2))
  refine hi.mono' (by unfold matchedMeanExponent; fun_prop) ?_
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), exp_matchedMeanExponent_eq_weight_likelihood a ha]
  have hb := norm_gaussianExponential_le_exp_norm_sq (matchedMeanAmplitude a) g (U ω)
  rw [Real.norm_of_nonneg (by unfold gaussianExponential; positivity)] at hb
  exact (mul_le_mul_of_nonneg_left hb (by unfold matchedMeanWeight; positivity)).trans_eq (mul_comm _ _)

omit [IsProbabilityMeasure μ] in
theorem integrable_matchedMeanNumerator_section (a : ℝ) (ha : 0 ≤ a) (r g : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (haD : a ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable (fun ω => Real.exp (matchedMeanExponent a r g (U ω)) • U ω) μ := by
  simp_rw [exp_matchedMeanExponent_eq_weight_likelihood a ha]
  exact integrable_weighted_gaussianVector_section _ g U _ hUmeas
    (by unfold matchedMeanWeight matchedMeanLogWeight; fun_prop)
    (integrable_matchedMeanWeightedSignal a ha r U hUmeas D hD haD hexp)

theorem integrable_matchedMeanNumerator_mix (a ρ σ : ℝ) (ha : 0 ≤ a)
    (hrot : ρ ^ 2 + σ ^ 2 = 1) (r g : E) (U : Ω → E) (hUmeas : Measurable U)
    (D : ℝ) (hD : 0 < D) (haD : a ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable (fun z : E × Ω =>
      Real.exp (matchedMeanExponent a r (ρ • g + σ • z.1) (U z.2)) • U z.2)
      ((stdGaussian E).prod μ) := by
  simp_rw [exp_matchedMeanExponent_eq_weight_likelihood a ha]
  exact integrable_weighted_gaussianVector_mix _ ρ σ hrot g U _ hUmeas
    (by unfold matchedMeanWeight matchedMeanLogWeight; fun_prop)
    (integrable_matchedMeanWeightedSignal a ha r U hUmeas D hD haD hexp)

theorem integrable_matchedMeanNumerator_joint (a : ℝ) (ha : 0 ≤ a) (r : E)
    (U : Ω → E) (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (haD : a ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable (fun z : E × Ω => Real.exp (matchedMeanExponent a r z.1 (U z.2)) • U z.2)
      ((stdGaussian E).prod μ) := by
  simpa only [zero_smul, one_smul, zero_add] using
    integrable_matchedMeanNumerator_mix a 0 1 ha (by norm_num) r 0 U hUmeas D hD haD hexp

theorem matchedMeanPartition_ge_one (a : ℝ) (ha : 0 ≤ a) (r g : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (haD : a ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) : 1 ≤ matchedMeanPartition μ a r U g := by
  have hiU := integrable_matchedMeanSignal r U hUmeas D hD hexp
  have hiΘ := integrable_theta_pow_exp D 0 hD (by positivity) 1
    (by unfold matchedMeanStatistic; fun_prop) (fun ω => matchedMeanStatistic_nonneg r (U ω)) hexp
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at hiΘ
  have hiNorm : Integrable (fun ω => ‖U ω‖ ^ 2) μ := hiΘ.mono'
    (by fun_prop) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sq_le_matchedMeanStatistic r (U ω))
  have hir : Integrable (fun ω => ⟪r, U ω⟫) μ := (innerSL ℝ r).integrable_comp hiU
  have hig : Integrable (fun ω => ⟪U ω, g⟫) μ := by
    have h : Integrable (fun ω => ⟪g, U ω⟫) μ := (innerSL ℝ g).integrable_comp hiU
    exact h.congr (Filter.Eventually.of_forall fun ω => (real_inner_comm g (U ω)).symm)
  have hmean : 0 ≤ ∫ ω, matchedMeanExponent a r g (U ω) ∂μ := by
    unfold matchedMeanExponent
    rw [integral_div, integral_add (f := fun ω => Real.sqrt a * ⟪U ω, g⟫ - a * ⟪r, U ω⟫)
      (g := fun ω => a * ‖U ω‖ ^ 2 / 2) ((hig.const_mul _).sub (hir.const_mul a))
      ((hiNorm.const_mul a).div_const 2), integral_sub (hig.const_mul _) (hir.const_mul a),
      integral_const_mul, integral_const_mul, integral_div, integral_const_mul]
    have hg : ∫ ω, ⟪U ω, g⟫ ∂μ = 0 := by
      simp only [real_inner_comm]
      rw [integral_inner hiU g, hcenter, inner_zero_right]
    rw [hg, integral_inner hiU r, hcenter, inner_zero_right]
    have hn : 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    simp only [mul_zero, sub_self, zero_add]
    positivity
  exact (show (1 : ℝ) ≤ Real.exp (∫ ω, matchedMeanExponent a r g (U ω) ∂μ) by
    simpa using Real.exp_monotone hmean).trans
    (exp_integral_le_integral_exp_real _ (integrable_matchedMeanExponent a r g U hUmeas D hD hexp)
      (integrable_exp_matchedMeanExponent a ha r g U hUmeas D hD haD hexp))

/-- A genuine Gaussian Lp bound for the unnormalized positive-quadratic numerator. -/
theorem matchedMeanNumerator_memLp_bound (a p : ℝ) (ha : 0 ≤ a) (hp : 2 ≤ p)
    (r : E) (U : Ω → E) (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D)
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ)
    (hbound : ∫ ω, Real.exp (matchedMeanStatistic r (U ω) / D) ∂μ ≤ 2)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : a * p * D ≤ 1 / 32) :
    MemLp (matchedMeanNumerator μ a r U) (ENNReal.ofReal p) (stdGaussian E) ∧
    eLpNorm (matchedMeanNumerator μ a r U) (ENNReal.ofReal p) (stdGaussian E) ≤
      ENNReal.ofReal (5 * Real.sqrt (a * p) * D) := by
  let s := matchedMeanAmplitude a
  let t := s * Real.sqrt (p - 1)
  let ρ := (Real.sqrt (p - 1))⁻¹
  let w := fun ω => matchedMeanWeight a r (U ω)
  have hwmeas : Measurable w := by dsimp [w]; unfold matchedMeanWeight matchedMeanLogWeight; fun_prop
  have hq : 0 < p - 1 := by linarith
  have hroot : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.2 hq
  have hρ : |ρ| ≤ 1 := by
    dsimp [ρ]
    rw [abs_of_pos (inv_pos.2 hroot)]
    exact (inv_le_one₀ hroot).2 (Real.one_le_sqrt.2 (by linarith))
  have hρp : (p - 1) * ρ ^ 2 ≤ 1 := by
    dsimp [ρ]
    rw [inv_pow, Real.sq_sqrt hq.le, mul_inv_cancel₀ hq.ne']
  have htρ : t * ρ = s := by
    dsimp [t, ρ]
    rw [mul_assoc, mul_inv_cancel₀ hroot.ne', mul_one]
  have htsq : t ^ 2 ≤ a * (p - 1) := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt hq.le]
    exact mul_le_mul_of_nonneg_right (matchedMeanAmplitude_sq_le a ha) hq.le
  have hap : 0 ≤ a * p := mul_nonneg ha (by linarith)
  have haDsmall : a * D ≤ 1 / 64 := by
    have h := mul_nonneg (mul_nonneg ha hD.le) (show 0 ≤ p - 2 by linarith)
    nlinarith
  have haD : a ≤ 1 / (2 * D) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * D)).2
    nlinarith
  have hk : a + t ^ 2 / 2 ≤ 1 / (2 * D) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * D)).2
    have htD := mul_le_mul_of_nonneg_right htsq hD.le
    nlinarith
  have henv := integrable_matchedReplicaEnvelope a t ha r U hUmeas D hD hk hexp
  have hsecond := integrable_matchedSecondEnvelope a t ha r U hUmeas D hD hk hexp
  have hsecondBound := integral_matchedSecondEnvelope_le a t ha r U hUmeas D hD hk hexp hbound
  have hsecondNonneg : 0 ≤ ∫ ω, gaussianVectorSecondMomentEnvelope t w U ω ∂μ :=
    integral_nonneg fun ω => by unfold gaussianVectorSecondMomentEnvelope; positivity
  have hmean := norm_sq_integral_matchedMeanWeight_signal_le a ha r U hUmeas D hD haD hexp hbound hcenter
  have hmeansmall : 128 * a ^ 2 * D ^ 3 ≤ a * p * D ^ 2 := by
    have h : 128 * a * D ≤ p := by nlinarith
    have hm := mul_le_mul_of_nonneg_right h (mul_nonneg ha (sq_nonneg D))
    nlinarith
  have hsq := integral_norm_sq_weightedGaussianVector_le t U w hUmeas hwmeas henv hsecond
  have hsqBound : ∫ g, ‖gaussianWeightedVectorNumerator μ t w U g‖ ^ 2 ∂stdGaussian E ≤
      (5 * Real.sqrt (a * p) * D) ^ 2 := by
    have hS : (∫ ω, gaussianVectorSecondMomentEnvelope t w U ω ∂μ) ^ 2 ≤ (4 * D) ^ 2 :=
      pow_le_pow_left₀ hsecondNonneg hsecondBound 2
    have hTS := mul_le_mul_of_nonneg_left hS (sq_nonneg t)
    have hT := mul_le_mul_of_nonneg_right htsq (sq_nonneg (4 * D))
    rw [mul_pow, mul_pow, Real.sq_sqrt hap]
    dsimp [w] at hsq
    nlinarith [sq_nonneg D]
  have hL2 := eLpNorm_two_le_of_integral_norm_sq_le _
    (memLp_two_weighted_gaussianVectorNumerator t U w hUmeas hwmeas henv)
    (5 * Real.sqrt (a * p) * D) (by positivity) hsqBound
  have h := gaussianWeightedVectorNumerator_hypercontractive t ρ p hp hρ hρp U w hUmeas hwmeas henv
  rw [htρ] at h
  rw [matchedMeanNumerator_eq_weighted a ha]
  exact ⟨h.1, h.2.trans hL2⟩

/-- The centered-law matched mean, with universal constant 5 and no denominator premise. -/
theorem matchedMean_memLp_bound (a p : ℝ) (ha : 0 ≤ a) (hp : 2 ≤ p)
    (r : E) (U : Ω → E) (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D)
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ)
    (hbound : ∫ ω, Real.exp (matchedMeanStatistic r (U ω) / D) ∂μ ≤ 2)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : a * p * D ≤ 1 / 32) :
    MemLp (matchedMean μ a r U) (ENNReal.ofReal p) (stdGaussian E) ∧
    eLpNorm (matchedMean μ a r U) (ENNReal.ofReal p) (stdGaussian E) ≤
      ENNReal.ofReal (5 * Real.sqrt (a * p) * D) := by
  have haD : a ≤ 1 / (2 * D) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * D)).2
    have h := mul_nonneg (mul_nonneg ha hD.le) (show 0 ≤ p - 2 by linarith)
    nlinarith
  have hN := matchedMeanNumerator_memLp_bound a p ha hp r U hUmeas D hD hexp hbound hcenter hsmall
  have hnorm : ∀ g, ‖matchedMean μ a r U g‖ ≤ ‖matchedMeanNumerator μ a r U g‖ := by
    intro g
    have hZ := matchedMeanPartition_ge_one a ha r g U hUmeas D hD haD hexp hcenter
    unfold matchedMean
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by linarith))]
    have hi : (matchedMeanPartition μ a r U g)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).2 hZ
    exact (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans_eq (one_mul _)
  exact ⟨hN.1.mono (measurable_matchedMean a r U hUmeas).aestronglyMeasurable
    (Filter.Eventually.of_forall hnorm),
    (eLpNorm_mono_ae (measurable_matchedMean a r U hUmeas).aestronglyMeasurable (Filter.Eventually.of_forall hnorm)).trans hN.2⟩

end SqrtDiffusion.Posterior
