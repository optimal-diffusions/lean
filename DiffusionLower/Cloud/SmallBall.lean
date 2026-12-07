import DiffusionLower.Cloud.Reference
import Mathlib.MeasureTheory.Group.Integral

/-!
# A uniform small-ball bound for the Gaussian and for the reference

Source: `main_lower.tex`, the proof of Lemma `lem:private-witness`:
"the Gaussian density bound and ball-volume bound give
`ℙ_ρ{|Y - x| ≤ r₀} ≤ 2(2π)^{-m/2} vol(B(0,r₀)) ≤ 2(2e t₀)^{m/2}`."

The bound is proved here by Chernoff's inequality on `‖Y - x‖²` instead of
through the ball volume, which avoids a Stirling estimate for the Gamma
function.  Completing the square shows the shifted Gaussian exponential moment
is largest at the centre, and the centred moment is the norm-square MGF already
proved in `SqrtDiffusion`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower.Cloud

variable {m : ℕ}

/-- Completing the square: the Gaussian weight times a shifted Gaussian
exponential is a centred Gaussian exponential, damped by a nonnegative factor. -/
private theorem gaussian_shift_square {lam : ℝ} (hlam : 0 ≤ lam) (x y : Euc m) :
    -‖y‖ ^ 2 / 2 + -(lam * ‖y - x‖ ^ 2)
      = -(lam * ‖x‖ ^ 2 / (2 * lam + 1))
        + (-‖y - (2 * lam / (2 * lam + 1)) • x‖ ^ 2 / 2
          + -(lam * ‖y - (2 * lam / (2 * lam + 1)) • x‖ ^ 2)) := by
  have h1 : (2 * lam + 1) ≠ 0 := by positivity
  simp only [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * lam / (2 * lam + 1))]
  field_simp
  ring

/-- The shifted Gaussian exponential moment is largest at the centre. -/
theorem integral_exp_neg_shift_le {lam : ℝ} (hlam : 0 ≤ lam) (x : Euc m) :
    (∫ y, Real.exp (-(lam * ‖y - x‖ ^ 2)) ∂stdGaussian (Euc m))
      ≤ ∫ y, Real.exp (-(lam * ‖y‖ ^ 2)) ∂stdGaussian (Euc m) := by
  have hK0 : 0 ≤ lam * ‖x‖ ^ 2 / (2 * lam + 1) := by positivity
  rw [SqrtDiffusion.Channel.integral_stdGaussian_density,
    SqrtDiffusion.Channel.integral_stdGaussian_density]
  have hpt : ∀ y : Euc m,
      SqrtDiffusion.Channel.gaussianConstant (Fin m) * Real.exp (-‖y‖ ^ 2 / 2)
          * Real.exp (-(lam * ‖y - x‖ ^ 2))
        = Real.exp (-(lam * ‖x‖ ^ 2 / (2 * lam + 1))) *
            (SqrtDiffusion.Channel.gaussianConstant (Fin m)
              * Real.exp (-‖y - (2 * lam / (2 * lam + 1)) • x‖ ^ 2 / 2)
              * Real.exp (-(lam * ‖y - (2 * lam / (2 * lam + 1)) • x‖ ^ 2))) := by
    intro y
    rw [mul_assoc, ← Real.exp_add, gaussian_shift_square hlam x y, Real.exp_add,
      Real.exp_add]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have htrans : (∫ y : Euc m, SqrtDiffusion.Channel.gaussianConstant (Fin m)
        * Real.exp (-‖y - (2 * lam / (2 * lam + 1)) • x‖ ^ 2 / 2)
        * Real.exp (-(lam * ‖y - (2 * lam / (2 * lam + 1)) • x‖ ^ 2)))
      = ∫ y : Euc m, SqrtDiffusion.Channel.gaussianConstant (Fin m)
        * Real.exp (-‖y‖ ^ 2 / 2) * Real.exp (-(lam * ‖y‖ ^ 2)) :=
    integral_sub_right_eq_self
      (fun y => SqrtDiffusion.Channel.gaussianConstant (Fin m)
        * Real.exp (-‖y‖ ^ 2 / 2) * Real.exp (-(lam * ‖y‖ ^ 2)))
      ((2 * lam / (2 * lam + 1)) • x)
  rw [htrans]
  have hnn : 0 ≤ ∫ y : Euc m, SqrtDiffusion.Channel.gaussianConstant (Fin m)
      * Real.exp (-‖y‖ ^ 2 / 2) * Real.exp (-(lam * ‖y‖ ^ 2)) := by
    refine integral_nonneg fun y => ?_
    have := SqrtDiffusion.Channel.gaussianConstant_pos (ι := Fin m)
    positivity
  nlinarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hK0), Real.exp_pos
    (-(lam * ‖x‖ ^ 2 / (2 * lam + 1)))]

/-- **The uniform small-ball bound for the standard Gaussian.** -/
theorem gaussian_small_ball {lam r : ℝ} (hlam : 0 ≤ lam) (x : Euc m) :
    (stdGaussian (Euc m)).real {y : Euc m | ‖y - x‖ ≤ r}
      ≤ Real.exp (lam * r ^ 2) * (1 + 2 * lam) ^ (-(m : ℝ) / 2) := by
  have hmeas : MeasurableSet {y : Euc m | ‖y - x‖ ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have hint : Integrable (fun y : Euc m => Real.exp (-(lam * ‖y - x‖ ^ 2)))
      (stdGaussian (Euc m)) := by
    refine Integrable.mono' (integrable_const 1) (by fun_prop) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y - x‖])
  -- Chernoff
  have hind : ∀ y : Euc m, Set.indicator {y : Euc m | ‖y - x‖ ≤ r} (fun _ => (1 : ℝ)) y
      ≤ Real.exp (lam * r ^ 2) * Real.exp (-(lam * ‖y - x‖ ^ 2)) := by
    intro y
    by_cases hy : y ∈ {y : Euc m | ‖y - x‖ ≤ r}
    · rw [Set.indicator_of_mem hy, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have hy' : ‖y - x‖ ≤ r := hy
      have hsq : ‖y - x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (y - x)]
      nlinarith [hsq]
    · rw [Set.indicator_of_notMem hy]
      positivity
  have hle : (stdGaussian (Euc m)).real {y : Euc m | ‖y - x‖ ≤ r}
      ≤ Real.exp (lam * r ^ 2)
        * ∫ y, Real.exp (-(lam * ‖y - x‖ ^ 2)) ∂stdGaussian (Euc m) := by
    rw [← integral_indicator_one hmeas, ← integral_const_mul]
    exact integral_mono ((integrable_const (1 : ℝ)).indicator hmeas)
      (hint.const_mul _) hind
  refine hle.trans ?_
  have hmom := integral_exp_neg_shift_le hlam x
  have hval : (∫ y, Real.exp (-(lam * ‖y‖ ^ 2)) ∂stdGaussian (Euc m))
      = (1 + 2 * lam) ^ (-(m : ℝ) / 2) := by
    have h := SqrtDiffusion.Channel.integral_stdGaussian_exp_norm_sq (ι := Fin m) (-lam)
      (by linarith)
    simp only [Fintype.card_fin] at h
    rw [show (fun y : Euc m => Real.exp (-(lam * ‖y‖ ^ 2)))
        = fun y : Euc m => Real.exp ((-lam) * ‖y‖ ^ 2) by funext y; ring_nf]
    rw [h]
    norm_num
  rw [← hval]
  exact mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le

/-! ### The reference's small-ball bound and the union over a cloud -/

/-- **The reference small-ball bound** of the proof of `lem:private-witness`:
`ℙ_ρ{‖Y - x‖ ≤ r₀} ≤ 2 (2 e t₀)^{m/2}`, uniformly in `x`. -/
theorem reference_small_ball (hm : 1 ≤ m) {t₀ : ℝ} (ht₀ : 0 < t₀) (x : Euc m) :
    (reference m).real {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀}
      ≤ 2 * (2 * Real.exp 1 * t₀) ^ ((m : ℝ) / 2) := by
  have hmeas : MeasurableSet {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀} :=
    measurableSet_le (by fun_prop) measurable_const
  have hcond := reference_le_two_smul hm {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀}
  have hcondReal : (reference m).real {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀}
      ≤ 2 * (stdGaussian (Euc m)).real {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀} := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) hcond
    rwa [ENNReal.toReal_mul, show ((2 : ℝ≥0∞)).toReal = 2 by simp] at h
  have hlam : (0 : ℝ) ≤ 1 / (4 * t₀) := by positivity
  have hball := gaussian_small_ball (m := m) (r := witnessRadius m t₀) hlam x
  have hr2 : (witnessRadius m t₀) ^ 2 = 2 * m * t₀ := by
    rw [witnessRadius, Real.sq_sqrt]
    positivity
  have h1 : Real.exp (1 / (4 * t₀) * (witnessRadius m t₀) ^ 2)
      = Real.exp 1 ^ ((m : ℝ) / 2) := by
    rw [hr2, Real.exp_one_rpow]
    congr 1
    field_simp
    ring
  have hb : (0 : ℝ) < 1 + 2 * (1 / (4 * t₀)) := by positivity
  have h2 : (1 + 2 * (1 / (4 * t₀))) ^ (-(m : ℝ) / 2)
      = (2 * t₀ / (2 * t₀ + 1)) ^ ((m : ℝ) / 2) := by
    have hinv : (1 + 2 * (1 / (4 * t₀)))⁻¹ = 2 * t₀ / (2 * t₀ + 1) := by
      field_simp
      ring
    rw [neg_div, Real.rpow_neg hb.le, ← Real.inv_rpow hb.le, hinv]
  rw [h1, h2, ← Real.mul_rpow (Real.exp_pos 1).le (by positivity)] at hball
  have hmono : (Real.exp 1 * (2 * t₀ / (2 * t₀ + 1))) ^ ((m : ℝ) / 2)
      ≤ (2 * Real.exp 1 * t₀) ^ ((m : ℝ) / 2) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (Real.exp_pos 1) ht₀, mul_pos (mul_pos (Real.exp_pos 1) ht₀) ht₀]
  linarith [hcondReal, hball, hmono]

/-- **`eq:common-witness-hit`:** a point chosen independently of the cloud lies
in the union of the witness balls only with probability `N · 2 (2 e t₀)^{m/2}`. -/
theorem witness_hit_le (hm : 1 ≤ m) {t₀ : ℝ} (ht₀ : 0 < t₀) (N : ℕ) (x : Euc m) :
    (Measure.pi (fun _ : Fin N => reference m)).real
        {Y : Fin N → Euc m | ∃ j, ‖Y j - x‖ ≤ witnessRadius m t₀}
      ≤ N * (2 * (2 * Real.exp 1 * t₀) ^ ((m : ℝ) / 2)) := by
  have : IsProbabilityMeasure (reference m) := isProbabilityMeasure_reference hm
  have hmeas : MeasurableSet {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀} :=
    measurableSet_le (by fun_prop) measurable_const
  have hset : {Y : Fin N → Euc m | ∃ j, ‖Y j - x‖ ≤ witnessRadius m t₀}
      = ⋃ j : Fin N, (fun Y : Fin N → Euc m => Y j) ⁻¹'
          {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀} := by
    ext Y; simp [Set.mem_iUnion]
  have hmarg : ∀ j : Fin N,
      (Measure.pi (fun _ : Fin N => reference m))
          ((fun Y : Fin N → Euc m => Y j) ⁻¹' {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀})
        = (reference m) {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀} := fun j =>
    (measurePreserving_eval (fun _ : Fin N => reference m) j).measure_preimage
      hmeas.nullMeasurableSet
  have hle : (Measure.pi (fun _ : Fin N => reference m))
        {Y : Fin N → Euc m | ∃ j, ‖Y j - x‖ ≤ witnessRadius m t₀}
      ≤ (N : ℝ≥0∞) * (reference m) {y : Euc m | ‖y - x‖ ≤ witnessRadius m t₀} := by
    rw [hset]
    refine le_trans (measure_iUnion_fintype_le _ _) ?_
    rw [Finset.sum_congr rfl (fun j _ => hmarg j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  exact htoReal.trans
    (mul_le_mul_of_nonneg_left (reference_small_ball hm ht₀ x) (Nat.cast_nonneg N))

end DiffusionLower.Cloud
