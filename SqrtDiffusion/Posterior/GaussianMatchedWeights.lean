import SqrtDiffusion.Posterior.GaussianWeightedVectorBounds
import SqrtDiffusion.Posterior.ExponentialMoments

/-! # The actual positive-quadratic matched-mean weight -/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def matchedMeanStatistic (r u : E) : ℝ := ‖u‖ ^ 2 + |⟪r, u⟫|

def matchedMeanAmplitude (a : ℝ) : ℝ := Real.sqrt a / (1 + a)

def matchedMeanExponent (a : ℝ) (r g u : E) : ℝ :=
  (Real.sqrt a * ⟪u, g⟫ - a * ⟪r, u⟫ + a * ‖u‖ ^ 2 / 2) / (1 + a)

def matchedMeanLogWeight (a : ℝ) (r u : E) : ℝ :=
  -(a / (1 + a)) * ⟪r, u⟫ + ((a / (1 + a) + matchedMeanAmplitude a ^ 2) / 2) * ‖u‖ ^ 2

def matchedMeanWeight (a : ℝ) (r u : E) : ℝ := Real.exp (matchedMeanLogWeight a r u)

theorem matchedMeanStatistic_nonneg (r u : E) : 0 ≤ matchedMeanStatistic r u := by
  unfold matchedMeanStatistic
  positivity

theorem norm_sq_le_matchedMeanStatistic (r u : E) : ‖u‖ ^ 2 ≤ matchedMeanStatistic r u := by
  unfold matchedMeanStatistic
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem matchedMeanAmplitude_sq_le (a : ℝ) (ha : 0 ≤ a) : matchedMeanAmplitude a ^ 2 ≤ a := by
  unfold matchedMeanAmplitude
  rw [div_pow, Real.sq_sqrt ha]
  have hd : 0 < (1 + a) ^ 2 := by positivity
  apply (div_le_iff₀ hd).2
  nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (1 + a) ^ 2 by nlinarith) ha]

theorem exp_matchedMeanExponent_eq_weight_likelihood (a : ℝ) (ha : 0 ≤ a) (r g u : E) :
    Real.exp (matchedMeanExponent a r g u) =
      matchedMeanWeight a r u * gaussianExponential (matchedMeanAmplitude a) g u := by
  unfold matchedMeanWeight gaussianExponential
  rw [← Real.exp_add]
  congr 1
  unfold matchedMeanExponent matchedMeanLogWeight matchedMeanAmplitude
  have hd : 1 + a ≠ 0 := by linarith
  field_simp
  ring

theorem abs_matchedMeanLogWeight_le (a : ℝ) (ha : 0 ≤ a) (r u : E) :
    |matchedMeanLogWeight a r u| ≤ a * matchedMeanStatistic r u := by
  have hd : 0 < 1 + a := by positivity
  have hc : 0 ≤ a / (1 + a) := div_nonneg ha hd.le
  have hca : a / (1 + a) ≤ a := by
    apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg a]
  have hs := matchedMeanAmplitude_sq_le a ha
  have hcoef : 0 ≤ (a / (1 + a) + matchedMeanAmplitude a ^ 2) / 2 := by positivity
  have hcoefle : (a / (1 + a) + matchedMeanAmplitude a ^ 2) / 2 ≤ a := by linarith
  unfold matchedMeanLogWeight
  calc
    _ ≤ |-(a / (1 + a)) * ⟪r, u⟫| +
        |((a / (1 + a) + matchedMeanAmplitude a ^ 2) / 2) * ‖u‖ ^ 2| := abs_add_le _ _
    _ = (a / (1 + a)) * |⟪r, u⟫| +
        ((a / (1 + a) + matchedMeanAmplitude a ^ 2) / 2) * ‖u‖ ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hc, abs_mul, abs_of_nonneg hcoef,
        abs_of_nonneg (sq_nonneg ‖u‖)]
    _ ≤ _ := by
      unfold matchedMeanStatistic
      nlinarith [mul_le_mul_of_nonneg_right hca (abs_nonneg ⟪r, u⟫),
        mul_le_mul_of_nonneg_right hcoefle (sq_nonneg ‖u‖)]

theorem matchedMeanWeight_le_exp_statistic (a : ℝ) (ha : 0 ≤ a) (r u : E) :
    matchedMeanWeight a r u ≤ Real.exp (a * matchedMeanStatistic r u) := by
  exact Real.exp_monotone ((le_abs_self _).trans (abs_matchedMeanLogWeight_le a ha r u))

theorem abs_matchedMeanWeight_sub_one_le (a : ℝ) (ha : 0 ≤ a) (r u : E) :
    |matchedMeanWeight a r u - 1| ≤
      a * matchedMeanStatistic r u * Real.exp (a * matchedMeanStatistic r u) := by
  have h := abs_exp_sub_one_le_abs_mul_exp_abs (matchedMeanLogWeight a r u)
  refine h.trans ?_
  exact mul_le_mul (abs_matchedMeanLogWeight_le a ha r u)
    (Real.exp_monotone (abs_matchedMeanLogWeight_le a ha r u)) (Real.exp_nonneg _)
    (mul_nonneg ha (matchedMeanStatistic_nonneg r u))

section ScalarMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Θ : Ω → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem theta_pow_exp_le (D k : ℝ) (hD : 0 < D) (hk : k ≤ 1 / (2 * D))
    (n : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    θ ^ n * Real.exp (k * θ) ≤ (2 * n * D) ^ n * Real.exp (θ / D) := by
  have hs : 0 < 1 / (2 * D) := by positivity
  have hf : momentFactor n (1 / (2 * D)) = (2 * n * D) ^ n := by
    unfold momentFactor
    rw [Real.rpow_natCast]
    congr 1
    field_simp
  have h := rpow_mul_exp_le (x := θ) (p := n) (a := 1 / (2 * D)) (b := k)
    hθ (Nat.cast_nonneg n) hs
  rw [Real.rpow_natCast, hf] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_monotone ?_) (by positivity))
  have he : k + 1 / (2 * D) ≤ 1 / D := by
    calc
      _ ≤ 1 / (2 * D) + 1 / (2 * D) := add_le_add hk le_rfl
      _ = _ := by field_simp; ring
  exact (mul_le_mul_of_nonneg_right he hθ).trans_eq (by ring)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [IsProbabilityMeasure μ] in
theorem integrable_theta_pow_exp (D k : ℝ) (hD : 0 < D) (hk : k ≤ 1 / (2 * D)) (n : ℕ)
    (hΘmeas : Measurable Θ) (hΘ : ∀ ω, 0 ≤ Θ ω)
    (hexp : Integrable (fun ω => Real.exp (Θ ω / D)) μ) :
    Integrable (fun ω => Θ ω ^ n * Real.exp (k * Θ ω)) μ := by
  refine (hexp.const_mul ((2 * n * D) ^ n)).mono' (by fun_prop) ?_
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hΘ ω) _) (Real.exp_nonneg _))]
  exact theta_pow_exp_le D k hD hk n (Θ ω) (hΘ ω)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [IsProbabilityMeasure μ] in
theorem integral_theta_pow_exp_le (D k : ℝ) (hD : 0 < D) (hk : k ≤ 1 / (2 * D)) (n : ℕ)
    (hΘmeas : Measurable Θ) (hΘ : ∀ ω, 0 ≤ Θ ω)
    (hexp : Integrable (fun ω => Real.exp (Θ ω / D)) μ)
    (hbound : ∫ ω, Real.exp (Θ ω / D) ∂μ ≤ 2) :
    ∫ ω, Θ ω ^ n * Real.exp (k * Θ ω) ∂μ ≤ 2 * (2 * n * D) ^ n := by
  calc
    _ ≤ ∫ ω, (2 * n * D) ^ n * Real.exp (Θ ω / D) ∂μ :=
      integral_mono (integrable_theta_pow_exp D k hD hk n hΘmeas hΘ hexp) (hexp.const_mul _)
        (fun ω => theta_pow_exp_le D k hD hk n (Θ ω) (hΘ ω))
    _ = (2 * n * D) ^ n * ∫ ω, Real.exp (Θ ω / D) ∂μ := integral_const_mul _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (2 * n * D) ^ n)]

end ScalarMoment

theorem norm_le_one_add_matchedMeanStatistic (r u : E) : ‖u‖ ≤ 1 + matchedMeanStatistic r u := by
  have h := norm_sq_le_matchedMeanStatistic r u
  nlinarith [sq_nonneg (‖u‖ - 1 / 2)]

theorem matchedReplicaEnvelope_le (a t : ℝ) (ha : 0 ≤ a) (r u : E) :
    |matchedMeanWeight a r u| * ‖u‖ * Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2) ≤
      (1 + matchedMeanStatistic r u) * Real.exp ((a + t ^ 2 / 2) * matchedMeanStatistic r u) := by
  rw [matchedMeanWeight, Real.abs_exp]
  have hweight := matchedMeanWeight_le_exp_statistic a ha r u
  have hΘ := matchedMeanStatistic_nonneg r u
  have hnorm := norm_le_one_add_matchedMeanStatistic r u
  have hexp : Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2) ≤
      Real.exp ((t ^ 2 / 2) * matchedMeanStatistic r u) := by
    apply Real.exp_monotone
    nlinarith [mul_le_mul_of_nonneg_left (norm_sq_le_matchedMeanStatistic r u) (sq_nonneg t)]
  calc
    _ ≤ (Real.exp (a * matchedMeanStatistic r u) * (1 + matchedMeanStatistic r u)) *
        Real.exp ((t ^ 2 / 2) * matchedMeanStatistic r u) := by
      apply mul_le_mul (mul_le_mul hweight hnorm (norm_nonneg _) (Real.exp_nonneg _)) hexp
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring

theorem matchedSecondEnvelope_le (a t : ℝ) (ha : 0 ≤ a) (r u : E) :
    |matchedMeanWeight a r u| * ‖u‖ ^ 2 * Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2) ≤
      matchedMeanStatistic r u * Real.exp ((a + t ^ 2 / 2) * matchedMeanStatistic r u) := by
  rw [matchedMeanWeight, Real.abs_exp]
  have hweight := matchedMeanWeight_le_exp_statistic a ha r u
  have hΘ := matchedMeanStatistic_nonneg r u
  have hnorm := norm_sq_le_matchedMeanStatistic r u
  have hexp : Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2) ≤
      Real.exp ((t ^ 2 / 2) * matchedMeanStatistic r u) := by
    apply Real.exp_monotone
    nlinarith [mul_le_mul_of_nonneg_left hnorm (sq_nonneg t)]
  calc
    _ ≤ (Real.exp (a * matchedMeanStatistic r u) * matchedMeanStatistic r u) *
        Real.exp ((t ^ 2 / 2) * matchedMeanStatistic r u) := by
      apply mul_le_mul (mul_le_mul hweight hnorm (sq_nonneg _) (Real.exp_nonneg _)) hexp
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring

section ExponentialSignal

variable [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem integrable_one_add_theta_exp (D k : ℝ) (hD : 0 < D) (hk : k ≤ 1 / (2 * D))
    (Θ : Ω → ℝ) (hΘmeas : Measurable Θ) (hΘ : ∀ ω, 0 ≤ Θ ω)
    (hexp : Integrable (fun ω => Real.exp (Θ ω / D)) μ) :
    Integrable (fun ω => (1 + Θ ω) * Real.exp (k * Θ ω)) μ := by
  have h0 := integrable_theta_pow_exp D k hD hk 0 hΘmeas hΘ hexp
  have h1 := integrable_theta_pow_exp D k hD hk 1 hΘmeas hΘ hexp
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  have heq (ω : Ω) : (1 + Θ ω) * Real.exp (k * Θ ω) =
      Real.exp (k * Θ ω) + Θ ω * Real.exp (k * Θ ω) := by ring
  simp_rw [heq]
  exact h0.add h1

omit [IsProbabilityMeasure μ] in
theorem integrable_matchedMeanWeight (a : ℝ) (ha : 0 ≤ a) (r : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (haD : a ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable (fun ω => matchedMeanWeight a r (U ω)) μ := by
  have hi := integrable_theta_pow_exp D a hD haD 0
    (by unfold matchedMeanStatistic; fun_prop) (fun ω => matchedMeanStatistic_nonneg r (U ω)) hexp
  simp only [pow_zero, one_mul] at hi
  refine hi.mono' ?_ ?_
  · have hm : Measurable (fun ω => matchedMeanWeight a r (U ω)) := by
      unfold matchedMeanWeight matchedMeanLogWeight
      fun_prop
    exact hm.aestronglyMeasurable
  filter_upwards [] with ω
  change ‖Real.exp (matchedMeanLogWeight a r (U ω))‖ ≤ _
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact matchedMeanWeight_le_exp_statistic a ha r (U ω)

omit [IsProbabilityMeasure μ] in
theorem integrable_matchedMeanWeightedSignal (a : ℝ) (ha : 0 ≤ a) (r : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (haD : a ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable (fun ω => |matchedMeanWeight a r (U ω)| * ‖U ω‖) μ := by
  have hi := integrable_one_add_theta_exp D a hD haD (fun ω => matchedMeanStatistic r (U ω))
    (by unfold matchedMeanStatistic; fun_prop) (fun ω => matchedMeanStatistic_nonneg r (U ω)) hexp
  refine hi.mono' ?_ ?_
  · have hm : Measurable (fun ω => |matchedMeanWeight a r (U ω)| * ‖U ω‖) := by
      unfold matchedMeanWeight matchedMeanLogWeight
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [] with ω
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    simpa [zero_pow, matchedMeanWeight] using matchedReplicaEnvelope_le a 0 ha r (U ω)

omit [IsProbabilityMeasure μ] in
theorem integrable_matchedReplicaEnvelope (a t : ℝ) (ha : 0 ≤ a) (r : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (hk : a + t ^ 2 / 2 ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable (gaussianVectorReplicaEnvelope t (fun ω => matchedMeanWeight a r (U ω)) U) μ := by
  have hi := integrable_one_add_theta_exp D (a + t ^ 2 / 2) hD hk (fun ω => matchedMeanStatistic r (U ω))
    (by unfold matchedMeanStatistic; fun_prop) (fun ω => matchedMeanStatistic_nonneg r (U ω)) hexp
  refine hi.mono' ?_ ?_
  · have hm : Measurable (gaussianVectorReplicaEnvelope t (fun ω => matchedMeanWeight a r (U ω)) U) := by
      unfold gaussianVectorReplicaEnvelope matchedMeanWeight matchedMeanLogWeight
      fun_prop
    exact hm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (by unfold gaussianVectorReplicaEnvelope; positivity)]
  exact matchedReplicaEnvelope_le a t ha r (U ω)

omit [IsProbabilityMeasure μ] in
theorem integrable_matchedSecondEnvelope (a t : ℝ) (ha : 0 ≤ a) (r : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (hk : a + t ^ 2 / 2 ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable (gaussianVectorSecondMomentEnvelope t (fun ω => matchedMeanWeight a r (U ω)) U) μ := by
  have hi := integrable_theta_pow_exp D (a + t ^ 2 / 2) hD hk 1
    (by unfold matchedMeanStatistic; fun_prop) (fun ω => matchedMeanStatistic_nonneg r (U ω)) hexp
  simp only [pow_one] at hi
  refine hi.mono' ?_ ?_
  · have hm : Measurable (gaussianVectorSecondMomentEnvelope t (fun ω => matchedMeanWeight a r (U ω)) U) := by
      unfold gaussianVectorSecondMomentEnvelope matchedMeanWeight matchedMeanLogWeight
      fun_prop
    exact hm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (by unfold gaussianVectorSecondMomentEnvelope; positivity)]
  exact matchedSecondEnvelope_le a t ha r (U ω)

omit [IsProbabilityMeasure μ] in
theorem integral_matchedSecondEnvelope_le (a t : ℝ) (ha : 0 ≤ a) (r : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (hk : a + t ^ 2 / 2 ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ)
    (hbound : ∫ ω, Real.exp (matchedMeanStatistic r (U ω) / D) ∂μ ≤ 2) :
    ∫ ω, gaussianVectorSecondMomentEnvelope t (fun ω => matchedMeanWeight a r (U ω)) U ω ∂μ ≤ 4 * D := by
  have hi := integrable_theta_pow_exp D (a + t ^ 2 / 2) hD hk 1
    (by unfold matchedMeanStatistic; fun_prop) (fun ω => matchedMeanStatistic_nonneg r (U ω)) hexp
  simp only [pow_one] at hi
  have h := integral_theta_pow_exp_le D (a + t ^ 2 / 2) hD hk 1
    (by unfold matchedMeanStatistic; fun_prop) (fun ω => matchedMeanStatistic_nonneg r (U ω)) hexp hbound
  simp only [pow_one, Nat.cast_one, mul_one] at h
  refine (integral_mono (integrable_matchedSecondEnvelope a t ha r U hUmeas D hD hk hexp) hi
    (fun ω => matchedSecondEnvelope_le a t ha r (U ω))).trans ?_
  nlinarith

variable [FiniteDimensional ℝ E]

omit [IsProbabilityMeasure μ] in
theorem integrable_matchedMeanSignal (r : E) (U : Ω → E) (hUmeas : Measurable U)
    (D : ℝ) (hD : 0 < D)
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ) :
    Integrable U μ := by
  have hi := integrable_matchedMeanWeightedSignal 0 (by norm_num) r U hUmeas D hD (by positivity) hexp
  have hinorm : Integrable (fun ω => ‖U ω‖) μ := by
    simpa [matchedMeanWeight, matchedMeanLogWeight, matchedMeanAmplitude] using hi
  exact hinorm.mono' hUmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => le_rfl)

theorem norm_sq_integral_matchedMeanWeight_signal_le (a : ℝ) (ha : 0 ≤ a) (r : E) (U : Ω → E)
    (hUmeas : Measurable U) (D : ℝ) (hD : 0 < D) (haD : a ≤ 1 / (2 * D))
    (hexp : Integrable (fun ω => Real.exp (matchedMeanStatistic r (U ω) / D)) μ)
    (hbound : ∫ ω, Real.exp (matchedMeanStatistic r (U ω) / D) ∂μ ≤ 2)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    ‖∫ ω, matchedMeanWeight a r (U ω) • U ω ∂μ‖ ^ 2 ≤ 128 * a ^ 2 * D ^ 3 := by
  let Θ := fun ω => matchedMeanStatistic r (U ω)
  let w := fun ω => matchedMeanWeight a r (U ω)
  let F := fun ω => ‖U ω‖ * Real.exp (a * Θ ω / 2)
  let H := fun ω => Θ ω * Real.exp (a * Θ ω / 2)
  have hΘmeas : Measurable Θ := by dsimp [Θ]; unfold matchedMeanStatistic; fun_prop
  have hΘ : ∀ ω, 0 ≤ Θ ω := fun ω => matchedMeanStatistic_nonneg r (U ω)
  have hi1 := integrable_theta_pow_exp D a hD haD 1 hΘmeas hΘ hexp
  have hi2 := integrable_theta_pow_exp D a hD haD 2 hΘmeas hΘ hexp
  simp only [pow_one] at hi1
  have hiNorm : Integrable (fun ω => ‖U ω‖ ^ 2 * Real.exp (a * Θ ω)) μ := by
    refine hi1.mono' (by dsimp [Θ]; unfold matchedMeanStatistic; fun_prop) ?_
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (norm_sq_le_matchedMeanStatistic r (U ω)) (Real.exp_nonneg _)
  have hexpSq (θ : ℝ) : Real.exp (a * θ / 2) ^ 2 = Real.exp (a * θ) := by
    rw [pow_two, ← Real.exp_add, add_halves]
  have hFsq (ω : Ω) : F ω ^ 2 = ‖U ω‖ ^ 2 * Real.exp (a * Θ ω) := by
    dsimp [F]
    rw [mul_pow, hexpSq]
  have hHsq (ω : Ω) : H ω ^ 2 = Θ ω ^ 2 * Real.exp (a * Θ ω) := by
    dsimp [H]
    rw [mul_pow, hexpSq]
  have hF : MemLp F 2 μ := (memLp_two_iff_integrable_sq (by
    have hm : Measurable F := by dsimp [F]; fun_prop
    exact hm.aestronglyMeasurable)).2 (by simpa only [hFsq] using hiNorm)
  have hH : MemLp H 2 μ := (memLp_two_iff_integrable_sq (by
    have hm : Measurable H := by dsimp [H]; fun_prop
    exact hm.aestronglyMeasurable)).2 (by simpa only [hHsq] using hi2)
  have hFn : ∀ ω, 0 ≤ F ω := fun ω => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hHn : ∀ ω, 0 ≤ H ω := fun ω => mul_nonneg (hΘ ω) (Real.exp_nonneg _)
  have hA : ∫ ω, F ω ^ 2 ∂μ ≤ 4 * D := by
    simp_rw [hFsq]
    have h := integral_theta_pow_exp_le D a hD haD 1 hΘmeas hΘ hexp hbound
    simp only [pow_one, Nat.cast_one, mul_one] at h
    refine (integral_mono hiNorm hi1 (fun ω =>
      mul_le_mul_of_nonneg_right (norm_sq_le_matchedMeanStatistic r (U ω)) (Real.exp_nonneg _))).trans ?_
    nlinarith
  have hB : ∫ ω, H ω ^ 2 ∂μ ≤ 32 * D ^ 2 := by
    simp_rw [hHsq]
    have h := integral_theta_pow_exp_le D a hD haD 2 hΘmeas hΘ hexp hbound
    norm_num only [Nat.cast_ofNat] at h
    nlinarith
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hFn) (Filter.Eventually.of_forall hHn)
    (by simpa only [ENNReal.ofReal_ofNat] using hF) (by simpa only [ENNReal.ofReal_ofNat] using hH)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hc
  have hcs : ∫ ω, F ω * H ω ∂μ ≤ Real.sqrt (4 * D) * Real.sqrt (32 * D ^ 2) := by
    refine hc.trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hiprod : Integrable (fun ω => F ω * H ω) μ :=
    (hF.mul hH : MemLp (F * H) 1 μ).integrable (by norm_num)
  have hiU := integrable_matchedMeanSignal r U hUmeas D hD hexp
  have hiwU : Integrable (fun ω => w ω • U ω) μ := by
    simpa [gaussianExponential] using integrable_weighted_gaussianVector_section 0 0 U w hUmeas
      (by dsimp [w]; unfold matchedMeanWeight matchedMeanLogWeight; fun_prop)
      (integrable_matchedMeanWeightedSignal a ha r U hUmeas D hD haD hexp)
  have hirem : Integrable (fun ω => (w ω - 1) • U ω) μ := by
    simp_rw [sub_smul, one_smul]
    exact hiwU.sub hiU
  have heq : ∫ ω, (w ω - 1) • U ω ∂μ = ∫ ω, w ω • U ω ∂μ := by
    simp_rw [sub_smul, one_smul]
    rw [integral_sub hiwU hiU, hcenter, sub_zero]
  have hn : ‖∫ ω, w ω • U ω ∂μ‖ ≤ a * (Real.sqrt (4 * D) * Real.sqrt (32 * D ^ 2)) := by
    rw [← heq]
    calc
      _ ≤ ∫ ω, ‖(w ω - 1) • U ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, a * (F ω * H ω) ∂μ := by
        apply integral_mono hirem.norm (hiprod.const_mul _)
        intro ω
        change ‖(w ω - 1) • U ω‖ ≤ a * (F ω * H ω)
        rw [norm_smul, Real.norm_eq_abs]
        have h := mul_le_mul_of_nonneg_right (abs_matchedMeanWeight_sub_one_le a ha r (U ω)) (norm_nonneg (U ω))
        have hex : Real.exp (a * Θ ω / 2) * Real.exp (a * Θ ω / 2) = Real.exp (a * Θ ω) := by
          rw [← Real.exp_add, add_halves]
        calc
          _ ≤ (a * Θ ω * Real.exp (a * Θ ω)) * ‖U ω‖ := h
          _ = _ := by dsimp [F, H]; rw [← hex]; ring
      _ = a * ∫ ω, F ω * H ω ∂μ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs ha
  have hs := mul_self_le_mul_self (norm_nonneg (∫ ω, w ω • U ω ∂μ)) hn
  calc
    _ ≤ (a * (Real.sqrt (4 * D) * Real.sqrt (32 * D ^ 2))) ^ 2 := by nlinarith
    _ = 128 * a ^ 2 * D ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring

end ExponentialSignal

end SqrtDiffusion.Posterior
