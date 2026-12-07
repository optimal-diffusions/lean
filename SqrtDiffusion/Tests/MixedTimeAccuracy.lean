import SqrtDiffusion.Tests.MixedTimeJoint

/-! # Actual exact-score mixed-time accuracy with explicit dimensional remainder -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def mixedTimeTraceBudget (c0 C0 D : ℝ) : ℝ := 8 * (C0 + c0) * D / c0

/-- The trace bound is derived from the original posterior moment, through its proved cached transfer. -/
theorem trace_mixedTime_le_from_moments (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (w c0 C0 D L : ℝ) (hwlo : 1 ≤ w) (hwhi : w ≤ 2) (hc0 : 0 < c0)
    (hD : 1 ≤ D) (hK0 : 1 ≤ C0 * D) (hLD : L ≤ D)
    (hm : mixedTimeMomentConditions prior s z cache w c0 C0 D L) :
    0 ≤ Matrix.trace (mixedTimeCovarianceMatrix prior s z cache w) ∧
    Matrix.trace (mixedTimeCovarianceMatrix prior s z cache w) ≤ mixedTimeTraceBudget c0 C0 D := by
  obtain ⟨hζ, _hcov, hexp, hbound⟩ := hm
  have hi := posterior_integrable_and_bound_cached_exp prior s z cache hwlo hwhi hζ hLD hc0 hexp hbound
  have he : C0 * D + c0 * D = (C0 + c0) * D := by ring
  rw [he] at hi
  simp_rw [fluctuationStatistic_eq_eulerTiltStatistic] at hi
  have hc : 0 < c0 / 2 := by linarith
  have hK : 1 ≤ (C0 + c0) * D := by nlinarith [mul_nonneg hc0.le (show 0 ≤ D by linarith)]
  have htrace := Posterior.integral_tiltConditioning_norm_sq_le (cachedResidual z cache)
    (baseSignalFluctuation prior s z cache w) (measurable_baseSignalFluctuation prior s z cache w)
    (c0 / 2) ((C0 + c0) * D) hc hK hi.1 hi.2
  rw [integral_baseSignal_norm_sq_eq_trace] at htrace
  refine ⟨?_, htrace.trans_eq ?_⟩
  · rw [← integral_baseSignal_norm_sq_eq_trace]
    exact integral_nonneg (fun _ => sq_nonneg _)
  · unfold mixedTimeTraceBudget
    ring

/-- Both discarded trace terms and both mean squares appear in the deterministic remainder. -/
theorem mixedTimeLinearProxy_error_le (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (v traceBudget L : ℝ) (hv : 1 ≤ v)
    (ht0 : 0 ≤ Matrix.trace (mixedTimeCovarianceMatrix prior s z cache 1))
    (htv : 0 ≤ Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v))
    (ht0b : Matrix.trace (mixedTimeCovarianceMatrix prior s z cache 1) ≤ traceBudget)
    (htvb : Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v) ≤ traceBudget)
    (hζ0 : ‖mixedTimeMeanOffset prior s z cache 1‖ ^ 2 ≤ L)
    (hζv : ‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 ≤ L) :
    |mixedTimeLinearProxy prior s z cache v -
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))).toReal| ≤
      (v - 1) ^ 2 * traceBudget + (v ^ 2 - 1) * L := by
  have hvpos : 0 < v := by linarith
  have hv2 : 0 ≤ v ^ 2 - 1 := by nlinarith
  rw [mixedTimeLinearProxy_sub_jeffreys prior s z cache hvpos]
  have hdiff : |‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 -
      ‖mixedTimeMeanOffset prior s z cache 1‖ ^ 2| ≤ 2 * L := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg ‖mixedTimeMeanOffset prior s z cache v‖,
      sq_nonneg ‖mixedTimeMeanOffset prior s z cache 1‖]
  calc
    _ ≤ |-(v - 1) ^ 2 / 2 * (Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v) +
        Matrix.trace (mixedTimeCovarianceMatrix prior s z cache 1))| +
      |(v ^ 2 - 1) / 2 * (‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 -
        ‖mixedTimeMeanOffset prior s z cache 1‖ ^ 2)| := abs_add_le _ _
    _ = (v - 1) ^ 2 / 2 * (Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v) +
        Matrix.trace (mixedTimeCovarianceMatrix prior s z cache 1)) +
      (v ^ 2 - 1) / 2 * |‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 -
        ‖mixedTimeMeanOffset prior s z cache 1‖ ^ 2| := by
      rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_nonneg (add_nonneg htv ht0), abs_mul,
        abs_of_nonneg (div_nonneg hv2 (by norm_num))]
    _ ≤ (v - 1) ^ 2 / 2 * (traceBudget + traceBudget) + (v ^ 2 - 1) / 2 * (2 * L) := by gcongr
    _ = _ := by ring

/-- Full actual two-Gaussian error, with no component accuracy or trace conclusion assumed. -/
theorem exactMixedTimeStatistic_jeffreys_memLp_bound (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (v a p c0 C0 rate D L : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2)
    (ha : 0 < a) (hp : 2 ≤ p) (hc0 : 0 < c0) (hD : 1 ≤ D)
    (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hm : ∀ w : ℝ, w = 1 ∨ w = v → mixedTimeMomentConditions prior s z cache w c0 C0 D L)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate)) :
    MemLp (fun g => exactMixedTimeStatistic prior s z cache v a g -
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))).toReal)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ∧
    eLpNorm (fun g => exactMixedTimeStatistic prior s z cache v a g -
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))).toReal)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
      ENNReal.ofReal ((v - 1) * (2 * mixedTimeEvenBudget c0 C0 rate D p a L +
        (v + 1) * mixedTimeOddBudget rate p L) +
        (v - 1) ^ 2 * mixedTimeTraceBudget c0 C0 D + (v ^ 2 - 1) * L) := by
  obtain ⟨hmem, hnorm⟩ := exactMixedTimeStatistic_proxy_bound_from_moments prior s z cache v a p c0 C0 rate D L
    hvlo hvhi ha hp hc0 hD hrate hK0 hL hLD hm hprec
  obtain ⟨htrace0, htrace0b⟩ := trace_mixedTime_le_from_moments prior s z cache 1 c0 C0 D L
    le_rfl (by norm_num) hc0 hD hK0 hLD (hm 1 (Or.inl rfl))
  obtain ⟨htracev, htracevb⟩ := trace_mixedTime_le_from_moments prior s z cache v c0 C0 D L
    hvlo hvhi hc0 hD hK0 hLD (hm v (Or.inr rfl))
  let J := (jeffreysDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))).toReal
  let R := mixedTimeLinearProxy prior s z cache v - J
  have hRb : |R| ≤ (v - 1) ^ 2 * mixedTimeTraceBudget c0 C0 D + (v ^ 2 - 1) * L :=
    mixedTimeLinearProxy_error_le prior s z cache v _ L hvlo htrace0 htracev htrace0b htracevb
      (hm 1 (Or.inl rfl)).1 (hm v (Or.inr rfl)).1
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (show 0 < p by linarith)).ne'
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  have heq : (fun g => exactMixedTimeStatistic prior s z cache v a g - J) =
      fun g => (exactMixedTimeStatistic prior s z cache v a g - mixedTimeLinearProxy prior s z cache v) + R := by
    funext g
    dsimp [R]
    ring
  change MemLp (fun g => exactMixedTimeStatistic prior s z cache v a g - J) _ _ ∧
    eLpNorm (fun g => exactMixedTimeStatistic prior s z cache v a g - J) _ _ ≤ _
  rw [heq]
  refine ⟨hmem.add (memLp_const R), ?_⟩
  apply (eLpNorm_add_le hp1).trans
  rw [eLpNorm_const R hp0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one,
    Real.enorm_eq_ofReal_abs]
  apply (add_le_add hnorm (ENNReal.ofReal_le_ofReal hRb)).trans_eq
  have hBE : 0 ≤ mixedTimeEvenBudget c0 C0 rate D p a L := by unfold mixedTimeEvenBudget; positivity
  have hBO : 0 ≤ mixedTimeOddBudget rate p L := by unfold mixedTimeOddBudget; positivity
  have hB : 0 ≤ (v - 1) * (2 * mixedTimeEvenBudget c0 C0 rate D p a L +
      (v + 1) * mixedTimeOddBudget rate p L) := by positivity
  have hRdim := (abs_nonneg R).trans hRb
  rw [← ENNReal.ofReal_add hB hRdim]
  congr 1
  ring

end SqrtDiffusion.Tests
