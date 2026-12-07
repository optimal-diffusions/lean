import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Exponential moments, polynomial weights, and tails

Quantitative consequences of a genuine integrable exponential moment for a
nonnegative measurable statistic. Real exponents include the natural moment
orders needed for posterior estimates. No concrete Gaussian posterior is
defined here.
-/

noncomputable section

open MeasureTheory

namespace SqrtDiffusion.Posterior

/-- Explicit polynomial absorption factor, with the convention `0^0 = 1`. -/
def momentFactor (p a : ℝ) : ℝ := (p / a) ^ p

theorem momentFactor_nonneg {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) :
    0 ≤ momentFactor p a :=
  Real.rpow_nonneg (div_nonneg hp ha.le) p

/-- Polynomial growth is absorbed by an exponential with any positive slack. -/
theorem rpow_le_momentFactor_exp {x p a : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p)
    (ha : 0 < a) : x ^ p ≤ momentFactor p a * Real.exp (a * x) := by
  simpa only [abs_of_nonneg hx, abs_of_pos ha, momentFactor] using
    ProbabilityTheory.rpow_abs_le_mul_exp_abs x hp ha.ne'

theorem pow_le_momentFactor_exp {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (n : ℕ) :
    x ^ n ≤ momentFactor n a * Real.exp (a * x) := by
  simpa only [Real.rpow_natCast] using
    rpow_le_momentFactor_exp hx (Nat.cast_nonneg n) ha

/-- A polynomial times a smaller exponential is dominated by a larger one. -/
theorem rpow_mul_exp_le {x p a b : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (ha : 0 < a) :
    x ^ p * Real.exp (b * x) ≤ momentFactor p a * Real.exp ((b + a) * x) := by
  calc
    x ^ p * Real.exp (b * x) ≤
        (momentFactor p a * Real.exp (a * x)) * Real.exp (b * x) :=
      mul_le_mul_of_nonneg_right (rpow_le_momentFactor_exp hx hp ha) (Real.exp_nonneg _)
    _ = momentFactor p a * Real.exp ((b + a) * x) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Leaving two positive slacks supplies both polynomial absorption and tail decay. -/
theorem rpow_mul_exp_tail_le {x p a b R : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p)
    (ha : 0 < a) (hR : R ≤ x) :
    x ^ p * Real.exp (b * x) ≤
      (momentFactor p a * Real.exp (-a * R)) * Real.exp ((b + 2 * a) * x) := by
  calc
    x ^ p * Real.exp (b * x) ≤ momentFactor p a * Real.exp ((b + a) * x) :=
      rpow_mul_exp_le hx hp ha
    _ = (momentFactor p a * Real.exp (-a * x)) * Real.exp ((b + 2 * a) * x) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (momentFactor p a * Real.exp (-a * R)) * Real.exp ((b + 2 * a) * x) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (momentFactor_nonneg hp ha)
      exact Real.exp_le_exp.mpr (by nlinarith)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Θ : α → ℝ}

/-- The nonnegative polynomial-exponential weight retained above threshold `R`. -/
def weightedExpTail (Θ : α → ℝ) (p b R : ℝ) (x : α) : ℝ :=
  if R ≤ Θ x then Θ x ^ p * Real.exp (b * Θ x) else 0

theorem measurable_weightedExpTail (hΘ : Measurable Θ) (p b R : ℝ) :
    Measurable (weightedExpTail Θ p b R) := by
  apply Measurable.ite (measurableSet_le measurable_const hΘ)
  · exact (hΘ.pow_const p).mul ((measurable_const.mul hΘ).exp)
  · exact measurable_const

omit [MeasurableSpace α] in
theorem weightedExpTail_nonneg (hΘ : ∀ x, 0 ≤ Θ x) (p b R : ℝ) (x : α) :
    0 ≤ weightedExpTail Θ p b R x := by
  unfold weightedExpTail
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (hΘ x) p) (Real.exp_nonneg _)
  · exact le_rfl

omit [MeasurableSpace α] in
theorem weightedExpTail_le (hΘ : ∀ x, 0 ≤ Θ x) {p a b R : ℝ}
    (hp : 0 ≤ p) (ha : 0 < a) (x : α) :
    weightedExpTail Θ p b R x ≤
      (momentFactor p a * Real.exp (-a * R)) * Real.exp ((b + 2 * a) * Θ x) := by
  unfold weightedExpTail
  split_ifs with hR
  · exact rpow_mul_exp_tail_le (hΘ x) hp ha hR
  · exact mul_nonneg (mul_nonneg (momentFactor_nonneg hp ha) (Real.exp_nonneg _))
      (Real.exp_nonneg _)

/-- The weighted tail is integrable as a consequence of the larger exponential moment. -/
theorem integrable_weightedExpTail (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {p a b R : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (hexp : Integrable (fun x => Real.exp ((b + 2 * a) * Θ x)) μ) :
    Integrable (weightedExpTail Θ p b R) μ := by
  apply (hexp.const_mul (momentFactor p a * Real.exp (-a * R))).mono'
    (measurable_weightedExpTail hΘm p b R).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (weightedExpTail_nonneg hΘ p b R x)]
    exact weightedExpTail_le hΘ hp ha x

/-- Quantitative weighted-tail integration, with no assumed tail inequality. -/
theorem integral_weightedExpTail_le (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {p a b R : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (hexp : Integrable (fun x => Real.exp ((b + 2 * a) * Θ x)) μ) :
    (∫ x, weightedExpTail Θ p b R x ∂μ) ≤
      (momentFactor p a * Real.exp (-a * R)) *
        ∫ x, Real.exp ((b + 2 * a) * Θ x) ∂μ := by
  calc
    (∫ x, weightedExpTail Θ p b R x ∂μ) ≤
        ∫ x, (momentFactor p a * Real.exp (-a * R)) *
          Real.exp ((b + 2 * a) * Θ x) ∂μ :=
      integral_mono (integrable_weightedExpTail hΘm hΘ hp ha hexp)
        (hexp.const_mul _) (weightedExpTail_le hΘ hp ha)
    _ = _ := integral_const_mul _ _

theorem integral_weightedExpTail_le_of_moment_bound
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {p a b R K : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (hexp : Integrable (fun x => Real.exp ((b + 2 * a) * Θ x)) μ)
    (hK : (∫ x, Real.exp ((b + 2 * a) * Θ x) ∂μ) ≤ Real.exp K) :
    (∫ x, weightedExpTail Θ p b R x ∂μ) ≤
      momentFactor p a * Real.exp (K - a * R) := by
  calc
    (∫ x, weightedExpTail Θ p b R x ∂μ) ≤
        (momentFactor p a * Real.exp (-a * R)) * Real.exp K :=
      (integral_weightedExpTail_le hΘm hΘ hp ha hexp).trans
        (mul_le_mul_of_nonneg_left hK
          (mul_nonneg (momentFactor_nonneg hp ha) (Real.exp_nonneg _)))
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The same exponential moment supplies integrability before tail truncation. -/
theorem integrable_rpow_mul_exp_of_exponential (hΘm : Measurable Θ)
    (hΘ : ∀ x, 0 ≤ Θ x) {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (hexp : Integrable (fun x => Real.exp ((b + a) * Θ x)) μ) :
    Integrable (fun x => Θ x ^ p * Real.exp (b * Θ x)) μ := by
  apply (hexp.const_mul (momentFactor p a)).mono'
    ((hΘm.pow_const p).mul ((measurable_const.mul hΘm).exp)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖Θ x ^ p * Real.exp (b * Θ x)‖ ≤ momentFactor p a * Real.exp ((b + a) * Θ x)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hΘ x) p) (Real.exp_nonneg _))]
    exact rpow_mul_exp_le (hΘ x) hp ha

theorem integral_rpow_mul_exp_le (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (hexp : Integrable (fun x => Real.exp ((b + a) * Θ x)) μ) :
    (∫ x, Θ x ^ p * Real.exp (b * Θ x) ∂μ) ≤
      momentFactor p a * ∫ x, Real.exp ((b + a) * Θ x) ∂μ := by
  calc
    (∫ x, Θ x ^ p * Real.exp (b * Θ x) ∂μ) ≤
        ∫ x, momentFactor p a * Real.exp ((b + a) * Θ x) ∂μ :=
      integral_mono (integrable_rpow_mul_exp_of_exponential hΘm hΘ hp ha hexp)
        (hexp.const_mul _) (fun x => rpow_mul_exp_le (hΘ x) hp ha)
    _ = _ := integral_const_mul _ _

theorem integrable_rpow_of_exponential (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (hexp : Integrable (fun x => Real.exp (a * Θ x)) μ) :
    Integrable (fun x => Θ x ^ p) μ := by
  have h := integrable_rpow_mul_exp_of_exponential hΘm hΘ hp ha (b := 0) (by simpa using hexp)
  simpa using h

theorem integral_rpow_le_of_exponential (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (hexp : Integrable (fun x => Real.exp (a * Θ x)) μ) :
    (∫ x, Θ x ^ p ∂μ) ≤ momentFactor p a * ∫ x, Real.exp (a * Θ x) ∂μ := by
  have h := integral_rpow_mul_exp_le hΘm hΘ hp ha (b := 0) (by simpa using hexp)
  simpa using h

/-- Splitting at a threshold retains polynomial dependence on the exponential
moment parameter rather than multiplying the whole estimate by `exp K`. -/
theorem integral_rpow_mul_exp_le_split [IsProbabilityMeasure μ]
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {p a b R K : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hexp : Integrable (fun x => Real.exp ((b + 2 * a) * Θ x)) μ)
    (hK : (∫ x, Real.exp ((b + 2 * a) * Θ x) ∂μ) ≤ Real.exp K) :
    (∫ x, Θ x ^ p * Real.exp (b * Θ x) ∂μ) ≤
      R ^ p * Real.exp (b * R) + momentFactor p a * Real.exp (K - a * R) := by
  have ht := integrable_weightedExpTail hΘm hΘ hp ha (R := 0) hexp
  have heq (x : α) : weightedExpTail Θ p b 0 x = Θ x ^ p * Real.exp (b * Θ x) := by
    simp [weightedExpTail, hΘ x]
  have hf : Integrable (fun x => Θ x ^ p * Real.exp (b * Θ x)) μ := by
    exact ht.congr (Filter.Eventually.of_forall heq)
  have htail := integrable_weightedExpTail hΘm hΘ hp ha (R := R) hexp
  have hbound (x : α) : Θ x ^ p * Real.exp (b * Θ x) ≤
      R ^ p * Real.exp (b * R) + weightedExpTail Θ p b R x := by
    by_cases hxR : R ≤ Θ x
    · simp only [weightedExpTail, ite_eq_left hxR]
      exact le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hR p) (Real.exp_nonneg _))
    · simp only [weightedExpTail, ite_eq_right hxR, add_zero]
      exact mul_le_mul (Real.rpow_le_rpow (hΘ x) (le_of_not_ge hxR) hp)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hxR) hb))
        (Real.exp_nonneg _) (Real.rpow_nonneg hR p)
  calc
    (∫ x, Θ x ^ p * Real.exp (b * Θ x) ∂μ) ≤
        ∫ x, R ^ p * Real.exp (b * R) + weightedExpTail Θ p b R x ∂μ :=
      integral_mono hf ((integrable_const _).add htail) hbound
    _ = R ^ p * Real.exp (b * R) + ∫ x, weightedExpTail Θ p b R x ∂μ := by
      rw [integral_add (integrable_const _) htail]
      simp
    _ ≤ R ^ p * Real.exp (b * R) + momentFactor p a * Real.exp (K - a * R) :=
      add_le_add_right (integral_weightedExpTail_le_of_moment_bound hΘm hΘ hp ha hexp hK) _

/-- Exponential integrability implies every finite positive Lᵖ membership. -/
theorem memLp_of_exponential (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hexp : Integrable (fun x => Real.exp (a * Θ x)) μ) :
    MemLp Θ (ENNReal.ofReal p) μ := by
  apply (integrable_norm_rpow_iff hΘm.aestronglyMeasurable
    (by positivity) ENNReal.ofReal_ne_top).mp
  have hn (x : α) : ‖Θ x‖ = Θ x := Real.norm_of_nonneg (hΘ x)
  simpa only [hn, ENNReal.toReal_ofReal hp.le] using
    integrable_rpow_of_exponential hΘm hΘ hp.le ha hexp

/-- The exponential Markov bound, stated using the real value of the tail mass. -/
theorem real_measure_tail_le_exponential [IsFiniteMeasure μ] (hΘm : Measurable Θ)
    {c R : ℝ} (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * Θ x)) μ) :
    μ.real {x | R ≤ Θ x} ≤ Real.exp (-c * R) * ∫ x, Real.exp (c * Θ x) ∂μ := by
  have hs : MeasurableSet {x | R ≤ Θ x} := measurableSet_le measurable_const hΘm
  have hbound (x : α) : {x | R ≤ Θ x}.indicator (fun _ => (1 : ℝ)) x ≤
      Real.exp (-c * R) * Real.exp (c * Θ x) := by
    by_cases hR : R ≤ Θ x
    · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left hR]
      calc
        1 ≤ Real.exp (-c * R + c * Θ x) := Real.one_le_exp_iff.mpr (by nlinarith)
        _ = _ := Real.exp_add _ _
    · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_right hR]
      positivity
  calc
    μ.real {x | R ≤ Θ x} = ∫ x, {x | R ≤ Θ x}.indicator (fun _ => (1 : ℝ)) x ∂μ :=
      (integral_indicator_one hs).symm
    _ ≤ ∫ x, Real.exp (-c * R) * Real.exp (c * Θ x) ∂μ :=
      integral_mono ((integrable_const (1 : ℝ)).indicator hs) (hexp.const_mul _) hbound
    _ = _ := integral_const_mul _ _

theorem real_measure_tail_le_of_moment_bound [IsFiniteMeasure μ] (hΘm : Measurable Θ)
    {c R K : ℝ} (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * Θ x)) μ)
    (hK : (∫ x, Real.exp (c * Θ x) ∂μ) ≤ Real.exp K) :
    μ.real {x | R ≤ Θ x} ≤ Real.exp (K - c * R) := by
  calc
    μ.real {x | R ≤ Θ x} ≤ Real.exp (-c * R) * Real.exp K :=
      (real_measure_tail_le_exponential hΘm hc hexp).trans
        (mul_le_mul_of_nonneg_left hK (Real.exp_nonneg _))
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Young's inequality for a square-root perturbation, with an explicit slack. -/
theorem two_mul_sqrt_le {x a B : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    2 * B * Real.sqrt x ≤ a * x + B ^ 2 / a := by
  have hs := Real.sq_sqrt hx
  have hss : (a * Real.sqrt x) ^ 2 = a ^ 2 * x := by rw [mul_pow, hs]
  have hcancel : a * (B ^ 2 / a) = B ^ 2 := by
    rw [mul_div_cancel₀ _ ha.ne']
  have hnonneg : 0 ≤ a * (a * x + B ^ 2 / a - 2 * B * Real.sqrt x) := by
    nlinarith [sq_nonneg (a * Real.sqrt x - B)]
  have h := (mul_nonneg_iff_of_pos_left ha).mp hnonneg
  linarith

/-- The global complex exponential remainder bound, without a smallness premise. -/
theorem norm_cexp_sub_one_le_mul_exp (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1

/-- Mixed linear/square-root tilt control preserves its two different scales. -/
theorem sq_norm_cexp_sub_one_le_mixed {z : ℂ} {x A B a : ℝ}
    (hx : 0 ≤ x) (ha : 0 < a)
    (hz : ‖z‖ ≤ A * x + B * Real.sqrt x) :
    ‖Complex.exp z - 1‖ ^ 2 ≤
      (2 * Real.exp (B ^ 2 / a)) *
        ((A ^ 2 * x ^ 2 + B ^ 2 * x) * Real.exp ((2 * A + a) * x)) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_cexp_sub_one_le_mul_exp z) 2
  have hpoly : ‖z‖ ^ 2 ≤ 2 * (A ^ 2 * x ^ 2 + B ^ 2 * x) := by
    have hm := pow_le_pow_left₀ (norm_nonneg z) hz 2
    have hs : (B * Real.sqrt x) ^ 2 = B ^ 2 * x := by rw [mul_pow, Real.sq_sqrt hx]
    nlinarith [sq_nonneg (A * x - B * Real.sqrt x)]
  have he : 2 * ‖z‖ ≤ (2 * A + a) * x + B ^ 2 / a := by
    have h := two_mul_sqrt_le hx ha (B := B)
    linarith
  calc
    ‖Complex.exp z - 1‖ ^ 2 ≤ ‖z‖ ^ 2 * Real.exp (2 * ‖z‖) := by
      simpa only [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] using hsq
    _ ≤ (2 * (A ^ 2 * x ^ 2 + B ^ 2 * x)) *
        Real.exp ((2 * A + a) * x + B ^ 2 / a) :=
      mul_le_mul hpoly (Real.exp_le_exp.mpr he) (Real.exp_nonneg _)
        (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) hx)))
    _ = _ := by
      rw [Real.exp_add]
      ring

variable {Φ : α → ℂ}

/-- Actual integrability of the mixed-tilt squared exponential perturbation. -/
theorem integrable_sq_norm_cexp_sub_one_of_mixed
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (((2 * A + a) + d) * Θ x)) μ) :
    Integrable (fun x => ‖Complex.exp (Φ x) - 1‖ ^ 2) μ := by
  have h2 : Integrable (fun x => Θ x ^ 2 * Real.exp ((2 * A + a) * Θ x)) μ := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_of_exponential hΘm hΘ (p := 2) (by norm_num) hd hexp
  have h1 : Integrable (fun x => Θ x * Real.exp ((2 * A + a) * Θ x)) μ := by
    simpa only [Real.rpow_one] using
      integrable_rpow_mul_exp_of_exponential hΘm hΘ (p := 1) (by norm_num) hd hexp
  have hmajor : Integrable (fun x => (2 * Real.exp (B ^ 2 / a)) *
      ((A ^ 2 * Θ x ^ 2 + B ^ 2 * Θ x) * Real.exp ((2 * A + a) * Θ x))) μ := by
    convert ((h2.const_mul (A ^ 2)).add (h1.const_mul (B ^ 2))).const_mul
      (2 * Real.exp (B ^ 2 / a)) using 1
    ext x
    dsimp
    ring
  apply hmajor.mono'
  · exact ((hΦm.cexp.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_norm_cexp_sub_one_le_mixed (hΘ x) ha (hΦ x)

theorem memLp_cexp_sub_one_of_mixed
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (((2 * A + a) + d) * Θ x)) μ) :
    MemLp (fun x => Complex.exp (Φ x) - 1) 2 μ := by
  apply (integrable_norm_rpow_iff
    (hΦm.cexp.sub measurable_const).aestronglyMeasurable (by norm_num) (by norm_num)).mp
  change Integrable (fun x => ‖Complex.exp (Φ x) - 1‖ ^ ((2 : ENNReal).toReal)) μ
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    integrable_sq_norm_cexp_sub_one_of_mixed hΘm hΘ hΦm ha hd hΦ hexp

/-- Integrating the mixed perturbation gives separate quadratic and linear
moment contributions, with no assumed integrability of the likelihood. -/
theorem integral_sq_norm_cexp_sub_one_le_mixed
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (((2 * A + a) + d) * Θ x)) μ) :
    (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤
      (2 * Real.exp (B ^ 2 / a)) *
        (A ^ 2 * (∫ x, Θ x ^ 2 * Real.exp ((2 * A + a) * Θ x) ∂μ) +
          B ^ 2 * ∫ x, Θ x * Real.exp ((2 * A + a) * Θ x) ∂μ) := by
  have h2 : Integrable (fun x => Θ x ^ 2 * Real.exp ((2 * A + a) * Θ x)) μ := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_of_exponential hΘm hΘ (p := 2) (by norm_num) hd hexp
  have h1 : Integrable (fun x => Θ x * Real.exp ((2 * A + a) * Θ x)) μ := by
    simpa only [Real.rpow_one] using
      integrable_rpow_mul_exp_of_exponential hΘm hΘ (p := 1) (by norm_num) hd hexp
  have hterm2 : Integrable (fun x => A ^ 2 * (Θ x ^ 2 * Real.exp ((2 * A + a) * Θ x))) μ :=
    h2.const_mul _
  have hterm1 : Integrable (fun x => B ^ 2 * (Θ x * Real.exp ((2 * A + a) * Θ x))) μ :=
    h1.const_mul _
  have hmajor : Integrable (fun x => (2 * Real.exp (B ^ 2 / a)) *
      ((A ^ 2 * Θ x ^ 2 + B ^ 2 * Θ x) * Real.exp ((2 * A + a) * Θ x))) μ := by
    convert (hterm2.add hterm1).const_mul (2 * Real.exp (B ^ 2 / a)) using 1
    ext x
    dsimp
    ring
  have heq (x : α) : (A ^ 2 * Θ x ^ 2 + B ^ 2 * Θ x) * Real.exp ((2 * A + a) * Θ x) =
      A ^ 2 * (Θ x ^ 2 * Real.exp ((2 * A + a) * Θ x)) +
        B ^ 2 * (Θ x * Real.exp ((2 * A + a) * Θ x)) := by ring
  calc
    (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤
        ∫ x, (2 * Real.exp (B ^ 2 / a)) *
          ((A ^ 2 * Θ x ^ 2 + B ^ 2 * Θ x) * Real.exp ((2 * A + a) * Θ x)) ∂μ :=
      integral_mono (integrable_sq_norm_cexp_sub_one_of_mixed hΘm hΘ hΦm ha hd hΦ hexp)
        hmajor (fun x => sq_norm_cexp_sub_one_le_mixed (hΘ x) ha (hΦ x))
    _ = _ := by
      rw [integral_const_mul]
      simp_rw [heq]
      rw [integral_add hterm2 hterm1, integral_const_mul, integral_const_mul]

/-- An explicit L² likelihood perturbation estimate whose two coefficients have
the local time and spatial scales. The threshold split avoids an `exp K` loss. -/
theorem integral_sq_norm_cexp_sub_one_le_split [IsProbabilityMeasure μ]
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B a d R K : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hd : 0 < d) (hR : 0 ≤ R)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (((2 * A + a) + 2 * d) * Θ x)) μ)
    (hK : (∫ x, Real.exp (((2 * A + a) + 2 * d) * Θ x) ∂μ) ≤ Real.exp K) :
    (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤
      (2 * Real.exp (B ^ 2 / a)) *
        (A ^ 2 * (R ^ 2 * Real.exp ((2 * A + a) * R) +
          momentFactor 2 d * Real.exp (K - d * R)) +
        B ^ 2 * (R * Real.exp ((2 * A + a) * R) +
          momentFactor 1 d * Real.exp (K - d * R))) := by
  have hb : 0 ≤ 2 * A + a := by positivity
  have h2 : (∫ x, Θ x ^ 2 * Real.exp ((2 * A + a) * Θ x) ∂μ) ≤
      R ^ 2 * Real.exp ((2 * A + a) * R) + momentFactor 2 d * Real.exp (K - d * R) := by
    simpa only [Real.rpow_two] using
      integral_rpow_mul_exp_le_split hΘm hΘ (p := 2) (by norm_num) hd hb hR hexp hK
  have h1 : (∫ x, Θ x * Real.exp ((2 * A + a) * Θ x) ∂μ) ≤
      R * Real.exp ((2 * A + a) * R) + momentFactor 1 d * Real.exp (K - d * R) := by
    simpa only [Real.rpow_one] using
      integral_rpow_mul_exp_le_split hΘm hΘ (p := 1) (by norm_num) hd hb hR hexp hK
  exact (integral_sq_norm_cexp_sub_one_le_mixed hΘm hΘ hΦm ha
    (by positivity : 0 < 2 * d) hΦ hexp).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg A))
        (mul_le_mul_of_nonneg_left h1 (sq_nonneg B))) (by positivity))

end SqrtDiffusion.Posterior
