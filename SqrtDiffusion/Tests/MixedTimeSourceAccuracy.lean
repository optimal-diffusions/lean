import SqrtDiffusion.Tests.MixedTimeAccuracy
import SqrtDiffusion.Tests.TolerantDecision
import SqrtDiffusion.Oracle.AnchorAccuracy

/-! # Source-scale mixed-time accuracy and tolerant false-decision probability

This is the exact-score statistic of the retained approximate construction,
with fixed nominal data. Adaptive restrictions, approximate-score contributions
and T8 parameter substitution remain separate obligations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

/-- The actual look-ahead scale has every required source h bound. -/
theorem exp_three_mul_scale_bounds (h : ℝ) (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) :
    1 ≤ Real.exp (3 * h) ∧ Real.exp (3 * h) ≤ 2 ∧
    Real.exp (3 * h) - 1 ≤ 6 * h ∧
    (Real.exp (3 * h) - 1) ^ 2 ≤ 36 * h ^ 2 ∧
    Real.exp (3 * h) ^ 2 - 1 ≤ 18 * h := by
  have hvl : 1 ≤ Real.exp (3 * h) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0 ≤ 3 * h by positivity)
  have hvu : Real.exp (3 * h) ≤ 2 := by
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_le_exp.mpr hupper
  have hprod : Real.exp (3 * h) * Real.exp (-3 * h) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have he := Real.add_one_le_exp (-3 * h)
  have hmul := mul_le_mul_of_nonneg_left he (Real.exp_pos (3 * h)).le
  rw [hprod] at hmul
  have hδ : Real.exp (3 * h) - 1 ≤ 6 * h := by nlinarith
  have hsq : (Real.exp (3 * h) - 1) ^ 2 ≤ 36 * h ^ 2 := by nlinarith
  have hv2 : Real.exp (3 * h) ^ 2 - 1 ≤ 18 * h := by nlinarith
  exact ⟨hvl, hvu, hδ, hsq, hv2⟩

def mixedTimeSourceBudget (h p c0 C0 rate D L : ℝ) : ℝ :=
  5490 * h * p * L + (288 * (C0 + c0) / c0) * h ^ 2 * D + 5 * Real.exp (-rate * p)

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Source

variable (s : ℝ) (z cache : EuclideanSpace ℝ ι) (h a p c0 C0 rate D L : ℝ)
    (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) (ha : 0 < a) (hp : 2 ≤ p) (hc0 : 0 < c0)
    (hD : 1 ≤ D) (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hm : ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s z cache w c0 C0 D L)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))

include hh hupper ha hp hc0 hD hrate hK0 hL hLD hm hprec

/-- The actual source hpL+h²D+tail bound; the radius and scale estimates are proved. -/
theorem exactMixedTimeStatistic_source_memLp_bound :
    MemLp (fun g => exactMixedTimeStatistic prior s z cache (Real.exp (3 * h)) a g -
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
          (cachedEulerPoint z cache (Real.exp (3 * h))))).toReal)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ∧
    eLpNorm (fun g => exactMixedTimeStatistic prior s z cache (Real.exp (3 * h)) a g -
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
          (cachedEulerPoint z cache (Real.exp (3 * h))))).toReal)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
      ENNReal.ofReal (mixedTimeSourceBudget h p c0 C0 rate D L) := by
  obtain ⟨hvl, hvu, hδ, hδsq, hv2⟩ := exp_three_mul_scale_bounds h hh hupper
  have hactual := exactMixedTimeStatistic_jeffreys_memLp_bound prior s z cache (Real.exp (3 * h))
    a p c0 C0 rate D L hvl hvu ha hp hc0 hD hrate hK0 hL hLD hm hprec
  refine ⟨hactual.1, hactual.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hc : 0 < c0 / 2 := by linarith
  have hC0 : 0 ≤ C0 := by nlinarith
  have hK : 1 ≤ (C0 + c0) * D := by nlinarith [mul_nonneg hc0.le (show 0 ≤ D by linarith)]
  have hctrl := Posterior.conditioningChosenRadius_numerical_control
    (c := c0 / 2) (C₀ := C0 + c0) (rate := rate) hc hD hp ha hK le_rfl hprec
  have haone : a ≤ 1 := hctrl.1
  have hsmall : a * p * (mixedTimeRadius c0 C0 rate D p a) ^ 2 ≤ 1 / 32 := hctrl.2.2.2.2.2.1
  have hsqrt : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr haone
  let tail := Real.exp (-rate * p)
  have ht : 0 ≤ tail := (Real.exp_pos _).le
  have hBE : mixedTimeEvenBudget c0 C0 rate D p a L ≤ 72 * p * L + tail := by
    have he := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ L by linarith)
    unfold mixedTimeEvenBudget
    dsimp [tail]
    nlinarith
  have hBO : mixedTimeOddBudget rate p L = 256 * p * L + tail := rfl
  have hBE0 : 0 ≤ mixedTimeEvenBudget c0 C0 rate D p a L := by unfold mixedTimeEvenBudget; positivity
  have hBO0 : 0 ≤ mixedTimeOddBudget rate p L := by unfold mixedTimeOddBudget; positivity
  have hsum : 2 * mixedTimeEvenBudget c0 C0 rate D p a L +
      (Real.exp (3 * h) + 1) * mixedTimeOddBudget rate p L ≤ 912 * p * L + 5 * tail := by
    have hodd := mul_le_mul_of_nonneg_right (show Real.exp (3 * h) + 1 ≤ 3 by linarith) hBO0
    rw [hBO] at hodd
    nlinarith
  have hT : 0 ≤ mixedTimeTraceBudget c0 C0 D := by unfold mixedTimeTraceBudget; positivity
  have hδ0 : 0 ≤ Real.exp (3 * h) - 1 := by linarith
  have hδ1 : Real.exp (3 * h) - 1 ≤ 1 := by linarith
  have hpart := mul_le_mul_of_nonneg_left hsum hδ0
  have hscale := mul_le_mul_of_nonneg_right hδ (show 0 ≤ 912 * p * L by positivity)
  have htail := mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ 5 * tail by positivity)
  have htrace := mul_le_mul_of_nonneg_right hδsq hT
  have hmean := mul_le_mul_of_nonneg_right hv2 (show 0 ≤ L by linarith)
  have hpl : h * L ≤ h * p * L := by
    nlinarith [mul_nonneg hh (mul_nonneg (show 0 ≤ p - 1 by linarith) (show 0 ≤ L by linarith))]
  have hmain : (Real.exp (3 * h) - 1) * (2 * mixedTimeEvenBudget c0 C0 rate D p a L +
      (Real.exp (3 * h) + 1) * mixedTimeOddBudget rate p L) +
      (Real.exp (3 * h) - 1) ^ 2 * mixedTimeTraceBudget c0 C0 D + (Real.exp (3 * h) ^ 2 - 1) * L ≤
      5490 * h * p * L + 36 * h ^ 2 * mixedTimeTraceBudget c0 C0 D + 5 * tail := by
    nlinarith
  apply hmain.trans_eq
  unfold mixedTimeSourceBudget mixedTimeTraceBudget
  dsimp [tail]
  ring

omit hupper ha hrate hLD hm hprec in
theorem mixedTimeSourceBudget_pos : 0 < mixedTimeSourceBudget h p c0 C0 rate D L := by
  have hC0 : 0 ≤ C0 := by nlinarith
  unfold mixedTimeSourceBudget
  positivity

end Source

/-- The actual fixed-data Gaussian mean map is measurable. -/
theorem measurable_mixedTimeTiltMean (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v a : ℝ) :
    Measurable (mixedTimeTiltMean prior s z cache v a) :=
  Posterior.measurable_gaussianTiltMean a (Real.sqrt a) _ _
    (measurable_baseSignalFluctuation prior s z cache v)

/-- Measurability uses the actual query mean identity, not an assumed statistic map. -/
theorem measurable_exactMixedTimeComponent (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    Measurable (exactMixedTimeComponent prior s z cache v a) := by
  have hm : Measurable (mixedTimeExactOffset prior s z cache v a) := by
    have he : mixedTimeExactOffset prior s z cache v a =
        fun g => mixedTimeMeanOffset prior s z cache v + mixedTimeTiltMean prior s z cache v a g :=
      funext (fun g => mixedTimeExactOffset_eq_gaussianTiltMean prior s z cache g hv ha)
    rw [he]
    exact measurable_const.add (measurable_mixedTimeTiltMean prior s z cache v a)
  unfold exactMixedTimeComponent
  fun_prop

theorem measurable_exactMixedTimeStatistic (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    Measurable (exactMixedTimeStatistic prior s z cache v a) := by
  have hv' := measurable_exactMixedTimeComponent prior s z cache hv ha
  have h1 := measurable_exactMixedTimeComponent prior s z cache (v := 1) (by norm_num) ha
  unfold exactMixedTimeStatistic
  fun_prop

/-- Both tolerant decision guarantees hold with exponentially small error under the actual product law. -/
theorem exactMixedTime_falseDecision_probability (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (h a p c0 C0 rate D L : ℝ) (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (ha : 0 < a) (hp : 2 ≤ p) (hc0 : 0 < c0) (hD : 1 ≤ D)
    (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hm : ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s z cache w c0 C0 D L)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (κ ell c C : ℝ)
    (hs : κ * ell + Real.exp 1 * mixedTimeSourceBudget h p c0 C0 rate D L ≤ C * ell)
    (hc : c * ell + Real.exp 1 * mixedTimeSourceBudget h p c0 C0 rate D L ≤ κ * ell) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))
      (falseDecision (exactMixedTimeStatistic prior s z cache (Real.exp (3 * h)) a)
        (fun _ => (jeffreysDiv (Channel.posterior prior s z)
          (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
            (cachedEulerPoint z cache (Real.exp (3 * h))))).toReal) κ ell c C) ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  let μ := (stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))
  let S := exactMixedTimeStatistic prior s z cache (Real.exp (3 * h)) a
  let J := (jeffreysDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
      (cachedEulerPoint z cache (Real.exp (3 * h))))).toReal
  let B := mixedTimeSourceBudget h p c0 C0 rate D L
  have hactual := exactMixedTimeStatistic_source_memLp_bound prior s z cache h a p c0 C0 rate D L
    hh hupper ha hp hc0 hD hrate hK0 hL hLD hm hprec
  have hB : 0 < B := by
    have hC0 : 0 ≤ C0 := by nlinarith
    dsimp [B, mixedTimeSourceBudget]
    positivity
  have ht := Oracle.real_order_norm_tail μ (fun g => S g - J) p B (Real.exp 1)
    (show 0 < p by linarith) hB (Real.exp_pos _) hactual.2
  have ht' : μ (statisticError S (fun _ => J) (Real.exp 1 * B)) ≤ ENNReal.ofReal (Real.exp (-p)) := by
    simpa only [statisticError, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos 1), ← Real.exp_mul, one_mul] using ht
  exact (measure_falseDecision_le_statisticError μ S (fun _ => J) κ ell c C (Real.exp 1 * B) hs hc).trans ht'

end SqrtDiffusion.Tests
