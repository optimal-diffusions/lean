import DiffusionLower.SquareRoot.RevisedOracle

/-!
# Actual sparse oracle: exact mixture score and the pointwise promise

The half-public target gives the posterior correction F/(1+F), and makes
pointwise (not merely mean-square) accuracy possible.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.SquareRoot.Revised
variable {m N : ℕ}

theorem smoothedDensity_mixturePrior (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    smoothedDensity (mixturePrior S) t x =
      (1/2) * (referenceDensity m t x + smoothedDensity (empiricalPrior S) t x) := by
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let := isProbabilityMeasure_empiricalPrior hN S
  change (∫ y, gaussianKernel m t (x-y) ∂mixturePrior S) = _
  rw [integral_mixturePrior S _
    (Dense.PhysicalChannel.integrable_gaussianKernel _ ht x)
    (Dense.PhysicalChannel.integrable_gaussianKernel _ ht x)]
  rfl

theorem posteriorMean_mixturePrior (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    Dense.PhysicalChannel.posteriorMean (mixturePrior S) t x =
      (1+likelihoodRatio S t x)⁻¹ • referenceMean m t x +
        (likelihoodRatio S t x/(1+likelihoodRatio S t x)) • empiricalMean S t x := by
  let g := referenceDensity m t x
  let p := smoothedDensity (empiricalPrior S) t x
  let R := DiffusionLower.Cloud.Revised.reference m
  let Wg := ∫ y, gaussianKernel m t (x-y) • y ∂R
  let Wp := ∫ y, gaussianKernel m t (x-y) • y ∂empiricalPrior S
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let := isProbabilityMeasure_empiricalPrior hN S
  let := isProbabilityMeasure_mixturePrior hm hN S
  have hgp : 0 < g := DiffusionLower.Cloud.Revised.referenceDensity_pos hm ht x
  have hpp : 0 < p := empiricalDensity_pos hN S ht x
  have hsum : g + p ≠ 0 := by positivity
  have hratio : 1 + p/g ≠ 0 := by positivity
  have h₁ : referenceMean m t x = g⁻¹ • Wg :=
    Dense.posteriorMean_eq_weighted_integral R (DiffusionLower.Cloud.Revised.memLp_reference hm) ht x
  have h₂ : empiricalMean S t x = p⁻¹ • Wp := by
    rw [← posteriorMean_empiricalPrior hN S ht]
    exact Dense.posteriorMean_eq_weighted_integral _ (memLp_id_empiricalPrior hN S) ht x
  have hmass : smoothedDensity (mixturePrior S) t x = (1/2) * (g+p) :=
    smoothedDensity_mixturePrior hm hN S ht x
  have hI : (∫ y, gaussianKernel m t (x-y) • y ∂mixturePrior S) = (1/2:ℝ) • (Wg+Wp) :=
    integral_mixturePrior S _
      (Dense.integrable_gaussianKernel_smul_id R (DiffusionLower.Cloud.Revised.memLp_reference hm) ht x)
      (Dense.integrable_gaussianKernel_smul_id _ (memLp_id_empiricalPrior hN S) ht x)
  rw [Dense.posteriorMean_eq_weighted_integral _ (memLp_mixturePrior hm hN S) ht,
    hmass,hI,h₁,h₂]
  change ((1/2)*(g+p))⁻¹ • ((1/2:ℝ) • (Wg+Wp)) =
    (1+p/g)⁻¹ • (g⁻¹ • Wg) + ((p/g)/(1+p/g)) • (p⁻¹ • Wp)
  rw [smul_smul, smul_add, smul_smul, smul_smul]
  have ha : ((1/2)*(g+p))⁻¹*(1/2) = (1+p/g)⁻¹*g⁻¹ := by
    field_simp [hsum,hratio,hgp.ne']
  have hb : ((1/2)*(g+p))⁻¹*(1/2) = (p/g)/(1+p/g)*p⁻¹ := by
    field_simp [hsum,hratio,hgp.ne',hpp.ne']
  rw [← ha, ← hb]

/-- Equation (3.15), in the genuine half-reference mixture. -/
theorem exactScore_mixturePrior (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    exactScore (mixturePrior S) t x = referenceField m t x + mixtureCorrection S t x := by
  let := isProbabilityMeasure_mixturePrior hm hN S
  rw [Dense.PhysicalChannel.exactScore_eq _ (memLp_mixturePrior hm hN S) ht,
    posteriorMean_mixturePrior hm hN S ht]
  unfold referenceField mixtureCorrection scoreDifference
  rw [ite_eq_left ht]
  have hF := likelihoodRatio_pos hm hN S ht x
  have he : (1+likelihoodRatio S t x)⁻¹ =
      1-likelihoodRatio S t x/(1+likelihoodRatio S t x) := by
    field_simp
    ring
  rw [he]
  module

private theorem quartic_mask_bound {a : ℝ} (ha : 0 ≤ a) :
    a/(1+a)^2 ≤ 1/4 := by
  apply (div_le_iff₀ (show 0 < (1+a)^2 by positivity)).2
  nlinarith [sq_nonneg (a-1)]

theorem energy_nonneg (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) : 0 ≤ energy S t x :=
  mul_nonneg (mul_nonneg ht.le (likelihoodRatio_pos hm hN S ht x).le) (sq_nonneg _)

theorem normalized_mixtureCorrection_le_quarter (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    t*‖mixtureCorrection S t x‖^2 ≤ energy S t x/4 := by
  let F := likelihoodRatio S t x
  have hF : 0 < F := likelihoodRatio_pos hm hN S ht x
  have hpos : 0 < 1+F := by positivity
  have hmul := mul_le_mul_of_nonneg_right (quartic_mask_bound hF.le)
    (show 0 ≤ t*F*‖scoreDifference S t x‖^2 by positivity)
  unfold mixtureCorrection energy
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hF.le hpos.le)]
  change t*((F/(1+F))*‖scoreDifference S t x‖)^2 ≤ t*F*‖scoreDifference S t x‖^2/4
  calc
    _ = (F/(1+F)^2) * (t*F*‖scoreDifference S t x‖^2) := by
      field_simp [hpos.ne']
    _ ≤ _ := by linarith

/-- Every realized cloud obeys the revised pointwise score bound at each x.
This is stronger than the admissibility MSE in Assumption 2.2. -/
theorem raw_oracle_pointwise (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t esc : ℝ} (ht : 1 ≤ t) (he : 0 < esc) (x : Euc m) :
    Real.sqrt t * ‖oracle S esc t x - exactScore (mixturePrior S) t x‖ ≤ esc := by
  have ht0 : 0 < t := by linarith
  rw [exactScore_mixturePrior hm hN S ht0]
  unfold oracle
  rw [ite_eq_left ht0, timeMask_eq_one ht, one_mul, add_sub_add_left_eq_sub]
  let H := energy S t x
  let c := Dense.cutoff (4*H/esc^2)
  have hc : 0 ≤ c ∧ c ≤ 1 := ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩
  by_cases hH : esc^2/2 ≤ H
  · have hc1 : c = 1 :=
      Dense.cutoff_of_two_le ((le_div_iff₀ (sq_pos_of_pos he)).2 (by linarith))
    change Real.sqrt t * ‖c • mixtureCorrection S t x - mixtureCorrection S t x‖ ≤ esc
    simp [hc1, he.le]
  · have hH' : H ≤ esc^2/2 := le_of_not_ge hH
    change Real.sqrt t * ‖c • mixtureCorrection S t x - mixtureCorrection S t x‖ ≤ esc
    rw [show c • mixtureCorrection S t x - mixtureCorrection S t x =
      (c-1) • mixtureCorrection S t x by rw [sub_smul,one_smul]]
    have hnorm : ‖(c-1) • mixtureCorrection S t x‖ ≤ ‖mixtureCorrection S t x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hc.2)]
      simp only [neg_sub]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hc.1])
    apply (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans
    apply (sq_le_sq₀ (by positivity) he.le).mp
    rw [mul_pow, Real.sq_sqrt ht0.le]
    have hp := normalized_mixtureCorrection_le_quarter hm hN S ht0 x
    change t * ‖mixtureCorrection S t x‖^2 ≤ H/4 at hp
    nlinarith [sq_nonneg esc, hH']

end DiffusionLower.SquareRoot.Revised
