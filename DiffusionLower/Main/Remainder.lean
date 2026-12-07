import DiffusionLower.Ambiguity.Necessity
import DiffusionLower.Dense.Calibration

/-!
# Removing the dense exponential remainder

This module proves the scalar bridge used in the M6.1 part of `thm:explicit`.
Every constant is absolute. The small-accuracy branch uses the exact source
ambiguity scale, retaining its exponential cap precisely when `D < d`.
-/

namespace DiffusionLower.Explicit

/-- The linear fraction of intrinsic dimension supplied by the ambiguity scale. -/
noncomputable def bridgeSlope : ℝ := min 1 (Dense.remainderRate / 2)

/-- The absolute dimension cutoff also absorbs the leading coefficient four. -/
noncomputable def dimensionThreshold : ℝ :=
  max Dense.dimensionThreshold (2 * Real.log 4 / Dense.remainderRate)

/-- A common absolute accuracy cutoff for the ambiguity and dense constructions. -/
noncomputable def accuracyCutoff : ℝ :=
  min Dense.accuracyCutoff Ambiguity.necessaryAccuracyThreshold

/-- The already proved ambiguity coefficient. -/
noncomputable def scoreCoefficient : ℝ := Ambiguity.necessaryScoreCoefficient

/-- An absolute bound on the dimension/score/accuracy ratio in the small branch. -/
noncomputable def ratioBound : ℝ := max 1 (scoreCoefficient ^ 2 / bridgeSlope)

/-- A single count coefficient for the large- and small-accuracy branches. -/
noncomputable def queryConstant : ℝ := min (Dense.queryConstant / 2) (1 / (8 * ratioBound))

theorem bridgeSlope_pos : 0 < bridgeSlope :=
  lt_min (by norm_num) (div_pos Dense.remainderRate_pos (by norm_num))

theorem bridgeSlope_le_one : bridgeSlope ≤ 1 := min_le_left _ _

theorem bridgeSlope_le_rate_half : bridgeSlope ≤ Dense.remainderRate / 2 := min_le_right _ _

theorem dimensionThreshold_ge_dense : Dense.dimensionThreshold ≤ dimensionThreshold := le_max_left _ _

theorem dimensionThreshold_ge_two : 2 ≤ dimensionThreshold :=
  Dense.dimensionThreshold_ge_two.trans dimensionThreshold_ge_dense

theorem dimensionThreshold_pos : 0 < dimensionThreshold := by
  linarith [dimensionThreshold_ge_two]

theorem accuracyCutoff_pos : 0 < accuracyCutoff :=
  lt_min Dense.accuracyCutoff_pos Ambiguity.necessaryAccuracyThreshold_pos

theorem accuracyCutoff_le_dense : accuracyCutoff ≤ Dense.accuracyCutoff := min_le_left _ _

theorem accuracyCutoff_le_ambiguity : accuracyCutoff ≤ Ambiguity.necessaryAccuracyThreshold :=
  min_le_right _ _

theorem accuracyCutoff_le_sixteenth : accuracyCutoff ≤ 1 / 16 :=
  accuracyCutoff_le_dense.trans Dense.accuracyCutoff_le_firstQuery

theorem scoreCoefficient_pos : 0 < scoreCoefficient := Ambiguity.necessaryScoreCoefficient_pos

theorem ratioBound_ge_one : 1 ≤ ratioBound := le_max_left _ _

theorem ratioBound_pos : 0 < ratioBound := by linarith [ratioBound_ge_one]

theorem ratioBound_ge_ratio : scoreCoefficient ^ 2 / bridgeSlope ≤ ratioBound := le_max_right _ _

theorem queryConstant_pos : 0 < queryConstant :=
  lt_min (div_pos Dense.queryConstant_pos (by norm_num)) (by
    exact one_div_pos.mpr (mul_pos (by norm_num) ratioBound_pos))

theorem queryConstant_le_dense_half : queryConstant ≤ Dense.queryConstant / 2 := min_le_left _ _

theorem queryConstant_le_reciprocal : queryConstant ≤ 1 / (8 * ratioBound) := min_le_right _ _

/-- Below the actual dense remainder, both entries of the capped ambiguity
scale dominate a fixed positive multiple of intrinsic dimension. -/
theorem ambiguityScale_lower_of_sq_lt_remainder {d : ℕ} {D δ eps : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (heps : 0 < eps)
    (hrem : eps ^ 2 < Dense.remainder D) :
    bridgeSlope * D ≤ Ambiguity.ambiguityScale d D δ (eps ^ 2) := by
  have hD2 : 2 ≤ D := dimensionThreshold_ge_two.trans hD
  have hD0 : 0 ≤ D := by linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hδd : δ ≤ d := hδ1.trans hd1
  have he2 : 0 < eps ^ 2 := sq_pos_of_pos heps
  have hrate : 2 * Real.log 4 ≤ Dense.remainderRate * D := by
    have hthreshold : 2 * Real.log 4 / Dense.remainderRate ≤ D :=
      (le_max_right _ _).trans hD
    have h := (div_le_iff₀ Dense.remainderRate_pos).mp hthreshold
    nlinarith
  have hlog : Real.log (eps ^ 2) < Real.log 4 - Dense.remainderRate * D := by
    have h := Real.log_lt_log he2 hrem
    rw [Dense.remainder, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  have hlogInv : Dense.remainderRate * D - Real.log 4 < Real.log (1 / eps ^ 2) := by
    rw [one_div, Real.log_inv]
    linarith
  have hratio : 1 / eps ^ 2 ≤ (d : ℝ) / (δ * eps ^ 2) := by
    apply (div_le_div_iff₀ he2 (mul_pos hδ he2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hδd he2.le]
  have hlogRatio := Real.log_le_log (div_pos (by norm_num : (0 : ℝ) < 1) he2) hratio
  have hslope : bridgeSlope * D ≤ Dense.remainderRate * D / 2 := by
    have h := mul_le_mul_of_nonneg_right bridgeSlope_le_rate_half hD0
    nlinarith
  have hlogLower : bridgeSlope * D ≤ Real.log ((d : ℝ) / (δ * eps ^ 2)) := by
    linarith
  have hexpLower : bridgeSlope * D ≤ Real.exp D := by
    have h := mul_le_mul_of_nonneg_right bridgeSlope_le_one hD0
    linarith [Real.add_one_le_exp D]
  unfold Ambiguity.ambiguityScale
  split_ifs
  · exact le_min hexpLower hlogLower
  · exact hlogLower

/-- Squaring the necessary score-accuracy bound is legitimate because every
quantity cleared from a denominator is proved strictly positive. -/
theorem dimension_score_ratio_le {D H eps esc : ℝ}
    (hHlower : bridgeSlope * D ≤ H) (hH : 0 < H) (_hD : 0 < D)
    (heps : 0 < eps) (hesc : 0 ≤ esc)
    (hscore : esc ≤ scoreCoefficient * eps / Real.sqrt H) :
    D * esc ^ 2 / eps ^ 2 ≤ scoreCoefficient ^ 2 / bridgeSlope := by
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  have hs := (le_div_iff₀ hsH).mp hscore
  have hsq : (esc * Real.sqrt H) ^ 2 ≤ (scoreCoefficient * eps) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity [scoreCoefficient_pos])).mpr hs
  rw [mul_pow, mul_pow, Real.sq_sqrt hH.le] at hsq
  have hlower := mul_le_mul_of_nonneg_right hHlower (sq_nonneg esc)
  have hprod : bridgeSlope * (D * esc ^ 2) ≤ scoreCoefficient ^ 2 * eps ^ 2 := by
    nlinarith
  apply (le_div_iff₀ bridgeSlope_pos).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos heps)).mpr
  nlinarith

/-- The small-accuracy real coefficient fits below the actual first-query
constant. This includes a zero score tolerance. -/
theorem small_remainder_count_bound {d : ℕ} {D δ eps esc : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (heps : 0 < eps)
    (hrem : eps ^ 2 < Dense.remainder D) (hesc : 0 ≤ esc)
    (hscore : esc ≤ scoreCoefficient * eps /
      Real.sqrt (Ambiguity.ambiguityScale d D δ (eps ^ 2))) :
    queryConstant * max 1 (D * esc ^ 2 / eps ^ 2) ≤ 1 / 8 := by
  have hDpos : 0 < D := dimensionThreshold_pos.trans_le hD
  have hHlower := ambiguityScale_lower_of_sq_lt_remainder hD hDd hδ hδ1 heps hrem
  have hH : 0 < Ambiguity.ambiguityScale d D δ (eps ^ 2) :=
    (mul_pos bridgeSlope_pos hDpos).trans_le hHlower
  have hratio := dimension_score_ratio_le hHlower hH hDpos heps hesc hscore
  have hmax : max 1 (D * esc ^ 2 / eps ^ 2) ≤ ratioBound :=
    max_le ratioBound_ge_one (hratio.trans ratioBound_ge_ratio)
  have hproduct : queryConstant * ratioBound ≤ 1 / 8 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) ratioBound_pos)).mp
      queryConstant_le_reciprocal
    nlinarith
  exact (mul_le_mul_of_nonneg_left hmax queryConstant_pos.le).trans hproduct

end DiffusionLower.Explicit
