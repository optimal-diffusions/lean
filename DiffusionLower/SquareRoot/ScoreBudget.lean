import DiffusionLower.SquareRoot.Oracle

/-! # Deterministic score energy for every realized cloud

Source `eq:xp-score-assumption`. The final inequality is an extended-valued
integral under the actual Gaussian-smoothed empirical prior.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace DiffusionLower.SquareRoot
noncomputable section

theorem suppressed_energy_le {H esc : ℝ} (hH : 0 ≤ H) (hesc : 0 < esc) :
    H * (1 - Dense.cutoff (4*H/esc^2))^2 ≤ esc^2/2 := by
  by_cases h : esc^2/2 ≤ H
  · have hc : Dense.cutoff (4*H/esc^2) = 1 :=
      Dense.cutoff_of_two_le ((le_div_iff₀ (sq_pos_of_pos hesc)).mpr (by linarith))
    rw [hc]
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    positivity
  · have hc0 := Dense.cutoff_nonneg (4*H/esc^2)
    have hc1 := Dense.cutoff_le_one (4*H/esc^2)
    have hs : (1 - Dense.cutoff (4*H/esc^2))^2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hs hH).trans (by linarith)

theorem energy_nonneg {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) : 0 ≤ energy S t x :=
  mul_nonneg (mul_nonneg ht.le (likelihoodRatio_pos hm hN S ht x).le) (sq_nonneg _)

theorem oracle_error_eq {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t0 t : ℝ} (ht0 : 0 < t0) (htt0 : t0 ≤ t) (esc : ℝ) (x : Euc m) :
    oracle S t0 esc t x - exactScore (empiricalPrior S) t x =
      (Dense.cutoff (4*energy S t x/esc^2)-1) • scoreDifference S t x := by
  have ht : 0 < t := ht0.trans_le htt0
  rw [oracle, ite_eq_left ht, timeMask_eq_one ht0 htt0, one_mul,
    referenceField, Dense.referenceField, ite_eq_left ht, scoreDifference_eq hm hN S ht x,
    sub_smul, one_smul]
  module

theorem weighted_oracle_error {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t0 t : ℝ} (ht0 : 0 < t0) (htt0 : t0 ≤ t) (esc : ℝ) (x : Euc m) :
    t * smoothedDensity (empiricalPrior S) t x *
      ‖oracle S t0 esc t x - exactScore (empiricalPrior S) t x‖^2 =
      referenceDensity m t x * energy S t x *
        (1-Dense.cutoff (4*energy S t x/esc^2))^2 := by
  have ht : 0 < t := ht0.trans_le htt0
  rw [oracle_error_eq hm hN S ht0 htt0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold energy likelihoodRatio
  field_simp [(Dense.referenceDensity_pos hm ht x).ne']
  ring

theorem weighted_oracle_error_le {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t0 t esc : ℝ} (ht0 : 0 < t0) (htt0 : t0 ≤ t) (hesc : 0 < esc) (x : Euc m) :
    t * smoothedDensity (empiricalPrior S) t x *
      ‖oracle S t0 esc t x - exactScore (empiricalPrior S) t x‖^2 ≤
      referenceDensity m t x * (esc^2/2) := by
  rw [weighted_oracle_error hm hN S ht0 htt0]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (suppressed_energy_le (energy_nonneg hm hN S (ht0.trans_le htt0) x) hesc)
    (Dense.referenceDensity_pos hm (ht0.trans_le htt0) x).le

/-- Every realized cloud obeys half the advertised normalized score budget. -/
theorem oracle_score_energy_le {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t0 t esc : ℝ} (ht0 : 0 < t0) (htt0 : t0 ≤ t) (hesc : 0 < esc) :
    ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal
      (‖oracle S t0 esc t x - exactScore (empiricalPrior S) t x‖^2)
      ∂smoothed (empiricalPrior S) t ≤ ENNReal.ofReal (esc^2/2) := by
  have ht : 0 < t := ht0.trans_le htt0
  have := isProbabilityMeasure_empiricalPrior hN S
  have := Cloud.isProbabilityMeasure_reference hm
  have hq : Measurable (fun x : Euc m => (S, (t,x))) := by fun_prop
  have hs : Measurable (oracle S t0 esc t) := (measurable_oracle hm N t0 esc).comp hq
  have he : Measurable (exactScore (empiricalPrior S) t) := by
    have hmean := (measurable_empiricalMean m N).comp hq
    have hform : exactScore (empiricalPrior S) t =
        fun x => t⁻¹ • (empiricalMean S t x-x) := by
      funext x
      rw [Dense.PhysicalChannel.exactScore_eq _ (memLp_id_empiricalPrior hN S) ht,
        posteriorMean_empiricalPrior hN S ht x]
    rw [hform]
    exact (hmean.sub measurable_id).const_smul (t⁻¹ : ℝ)
  have hd : Measurable (fun x : Euc m => ENNReal.ofReal
      (smoothedDensity (empiricalPrior S) t x)) :=
    ((Dense.PhysicalChannel.measurable_smoothedDensity (empiricalPrior S)).comp
      (show Measurable (fun x : Euc m => (t,x)) from by fun_prop)).ennreal_ofReal
  have herr : Measurable (fun x : Euc m => ENNReal.ofReal
      (‖oracle S t0 esc t x - exactScore (empiricalPrior S) t x‖^2)) :=
    ((hs.sub he).norm.pow_const 2).ennreal_ofReal
  rw [Dense.PhysicalChannel.smoothed_eq_withDensity _ ht,
    lintegral_withDensity_eq_lintegral_mul volume hd herr,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (referenceDensity m t x * (esc^2/2)) ∂volume := by
      apply lintegral_mono
      intro x
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le,
        ← ENNReal.ofReal_mul (mul_nonneg ht.le (empiricalDensity_pos hN S ht x).le)]
      exact ENNReal.ofReal_le_ofReal (weighted_oracle_error_le hm hN S ht0 htt0 hesc x)
    _ = ENNReal.ofReal (esc^2/2) := by
      simp_rw [ENNReal.ofReal_mul (Dense.referenceDensity_pos hm ht _).le]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      change (∫⁻ x, ENNReal.ofReal (smoothedDensity (Cloud.reference m) t x) ∂volume) * _ = _
      rw [Dense.PhysicalChannel.lintegral_smoothedDensity _ ht, one_mul]

end
end DiffusionLower.SquareRoot
