import DiffusionLower.SquareRoot.RevisedPointwise
import DiffusionLower.SquareRoot.RevisedEmpiricalPosterior

/-! The current Appendix O oracle, with the cutoff on the actual mixture
score correction and no time mask. All positive noise variances are covered.
-/

noncomputable section
open MeasureTheory

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised

/-- The literal score estimate in `eq:xp-pointwise-oracle`. -/
def pointwiseOracle {m N : ℕ} (S : Cloud m N) (esc : ℝ) : Field m := fun t x =>
  if 0 < t then referenceField m t x +
    Dense.cutoff (2 * t * ‖mixtureCorrection S t x‖ ^ 2 / esc ^ 2) •
      mixtureCorrection S t x
  else 0

/-- Joint measurability includes the codebook, variance, and query point. -/
theorem measurable_pointwiseOracle {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (esc : ℝ) :
    Measurable (fun p : Cloud m N × Query m => pointwiseOracle p.1 esc p.2.1 p.2.2) := by
  have hΔ := measurable_mixtureCorrection hm N
  have hρ : Measurable (fun p : Cloud m N × Query m => referenceField m p.2.1 p.2.2) :=
    (measurable_referenceField hm).comp measurable_snd
  have ht : Measurable (fun p : Cloud m N × Query m => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hc : Measurable (fun p : Cloud m N × Query m =>
      Dense.cutoff (2 * p.2.1 * ‖mixtureCorrection p.1 p.2.1 p.2.2‖ ^ 2 / esc ^ 2)) :=
    Dense.contDiff_cutoff.continuous.measurable.comp
    (((measurable_const.mul ht).mul (hΔ.norm.pow_const 2)).div_const (esc ^ 2))
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (hρ.add (hc.smul hΔ)) measurable_const

/-- Every realized cloud satisfies the pointwise normalized score promise
at every positive noise variance. -/
theorem pointwiseOracle_score_error {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t esc : ℝ} (ht : 0 < t) (he : 0 < esc) (x : Euc m) :
    Real.sqrt t * ‖pointwiseOracle S esc t x - exactScore (mixturePrior S) t x‖ ≤ esc := by
  rw [exactScore_mixturePrior hm hN S ht]
  unfold pointwiseOracle
  rw [ite_eq_left ht, add_sub_add_left_eq_sub]
  let Δ := mixtureCorrection S t x
  let c := Dense.cutoff (2 * t * ‖Δ‖ ^ 2 / esc ^ 2)
  have hc0 : 0 ≤ c := Dense.cutoff_nonneg _
  have hc1 : c ≤ 1 := Dense.cutoff_le_one _
  change Real.sqrt t * ‖c • Δ - Δ‖ ≤ esc
  by_cases hlarge : esc ^ 2 ≤ t * ‖Δ‖ ^ 2
  · have hc : c = 1 := Dense.cutoff_of_two_le
      ((le_div_iff₀ (sq_pos_of_pos he)).2 (by nlinarith))
    simp only [hc, one_smul, sub_self, norm_zero, mul_zero]
    exact he.le
  · have hnorm : ‖c • Δ - Δ‖ ≤ ‖Δ‖ := by
      rw [show c • Δ - Δ = (c - 1) • Δ by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg Δ) (by linarith)
    apply (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg t)).trans
    apply (sq_le_sq₀ (by positivity) he.le).mp
    rw [mul_pow, Real.sq_sqrt ht.le]
    exact (le_of_not_ge hlarge)

/-- A differing reply requires the true mixture correction to cross the
lower endpoint of the cutoff transition. -/
theorem pointwiseOracle_diff_requires_energy {m N : ℕ} (S : Cloud m N)
    {t esc : ℝ} (ht : 0 < t) (he : 0 < esc) (x : Euc m)
    (hdiff : pointwiseOracle S esc t x ≠ referenceField m t x) :
    esc ^ 2 / 2 < t * ‖mixtureCorrection S t x‖ ^ 2 := by
  by_contra h
  have hc : Dense.cutoff (2 * t * ‖mixtureCorrection S t x‖ ^ 2 / esc ^ 2) = 0 :=
    Dense.cutoff_of_le_one ((div_le_iff₀ (sq_pos_of_pos he)).2 (by linarith))
  exact hdiff (by simp only [pointwiseOracle, ite_eq_left ht, hc, zero_smul, add_zero])

/-- The centered empirical importance average in noise-standard-deviation
units. The existing `centeredAverage` uses units `2 sqrt(m)` instead. -/
def noiseCenteredAverage {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) : Euc m :=
  (2 * Real.sqrt m / Real.sqrt t) • centeredAverage S t x

/-- The public half of the mixture supplies the `1` in the denominator.
This identity holds for arbitrarily small positive noise variances. -/
theorem normalized_mixtureCorrection_identity {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    Real.sqrt t • mixtureCorrection S t x =
      (1 + likelihoodRatio S t x)⁻¹ • noiseCenteredAverage S t x := by
  have hF := likelihoodRatio_pos hm hN S ht x
  have hsum : 1 + likelihoodRatio S t x ≠ 0 := by positivity
  have hs := Real.sqrt_pos.mpr ht
  rw [mixtureCorrection, scoreDifference_eq_centeredAverage hm hN S ht,
    noiseCenteredAverage, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hF.ne', hsum, ht.ne', hs.ne']
  nlinarith [Real.sq_sqrt ht.le]

/-- A differing oracle reply forces a substantial actual centered empirical
average, with threshold independent of dimension and of the noise variance. -/
theorem pointwiseOracle_diff_requires_average {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t esc : ℝ} (ht : 0 < t) (he : 0 < esc) (x : Euc m)
    (hdiff : pointwiseOracle S esc t x ≠ referenceField m t x) :
    esc / Real.sqrt 2 < ‖noiseCenteredAverage S t x‖ := by
  have hF := likelihoodRatio_pos hm hN S ht x
  have hd : 0 ≤ (1 + likelihoodRatio S t x)⁻¹ := by positivity
  have hd1 : (1 + likelihoodRatio S t x)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by linarith)
  have hnorm : Real.sqrt t * ‖mixtureCorrection S t x‖ ≤
      ‖noiseCenteredAverage S t x‖ := by
    have h := congrArg norm (normalized_mixtureCorrection_identity hm hN S ht x)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hd] at h
    rw [h]
    exact mul_le_of_le_one_left (norm_nonneg _) hd1
  have hnorm2 := sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt t * ‖mixtureCorrection S t x‖)
    (norm_nonneg (noiseCenteredAverage S t x))
  have hh := hnorm2.mpr hnorm
  rw [mul_pow, Real.sq_sqrt ht.le] at hh
  have hcut := pointwiseOracle_diff_requires_energy S ht he x hdiff
  apply (sq_lt_sq₀ (by positivity : 0 ≤ esc / Real.sqrt 2)
    (norm_nonneg (noiseCenteredAverage S t x))).mp
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact hcut.trans_le hh

end DiffusionLower.CurrentManuscript
