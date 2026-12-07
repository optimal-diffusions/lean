import DiffusionLower.Ambiguity.Main

/-!
# Necessary score accuracy at a prescribed KL accuracy

Source: `eq:rare-necessary`. The rare mass is proportional to the target
KL accuracy; the argument uses the actual uniform-risk theorem in both
orientations and retains the extra rare-mass logarithm.
-/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.Ambiguity

/-- One absolute rare-mass multiplier, fixed before all problem parameters. -/
noncomputable def necessaryRareMultiplier : ℝ := max 2 (2 / rareRiskConstant)

/-- The absolute coefficient in the necessary score-accuracy bound. -/
noncomputable def rareNecessaryScoreCoefficient : ℝ := Real.sqrt (2 / rareRiskConstant)

theorem necessaryRareMultiplier_ge_two : 2 ≤ necessaryRareMultiplier := le_max_left _ _

theorem necessaryRareMultiplier_risk : 1 < rareRiskConstant * necessaryRareMultiplier := by
  have hc := rareRiskConstant_pos
  have hK : 2 / rareRiskConstant ≤ necessaryRareMultiplier := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_left hK hc.le
  have heq : rareRiskConstant * (2 / rareRiskConstant) = 2 := by field_simp
  linarith

theorem rareNecessaryScoreCoefficient_pos : 0 < rareNecessaryScoreCoefficient := by
  unfold rareNecessaryScoreCoefficient
  exact Real.sqrt_pos.mpr (div_pos (by norm_num) rareRiskConstant_pos)

/-- A positive absolute accuracy threshold simultaneously makes the chosen
rare mass admissible and supplies the logarithmic comparison margin. -/
noncomputable def rareNecessaryAccuracyThreshold : ℝ := Classical.choose
  (exists_rare_accuracy_threshold
    (show 1 ≤ necessaryRareMultiplier by linarith [necessaryRareMultiplier_ge_two]) rareMassThreshold_pos)

theorem rareNecessaryAccuracyThreshold_pos : 0 < rareNecessaryAccuracyThreshold :=
  (Classical.choose_spec (exists_rare_accuracy_threshold
    (show 1 ≤ necessaryRareMultiplier by linarith [necessaryRareMultiplier_ge_two]) rareMassThreshold_pos)).1

theorem rareNecessaryAccuracyThreshold_spec {d : ℕ} {δ ε : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε0 : ε ≤ rareNecessaryAccuracyThreshold) :
    necessaryRareMultiplier * ε ^ 2 ≤ rareMassThreshold ∧
      2 * Real.log necessaryRareMultiplier ≤ Real.log (d / (δ * ε ^ 2)) :=
  (Classical.choose_spec (exists_rare_accuracy_threshold
    (show 1 ≤ necessaryRareMultiplier by linarith [necessaryRareMultiplier_ge_two]) rareMassThreshold_pos)).2
    d δ ε hd hδ hδ1 hε hε0

/-- In the rare-mass accuracy range, the source accuracy ambiguity parameter
is strictly positive, including the ambient-cap boundary d=1,delta=1. -/
theorem rare_accuracy_ambiguityScale_pos {d : ℕ} {D δ ε : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε0 : ε ≤ rareNecessaryAccuracyThreshold) : 0 < ambiguityScale d D δ (ε ^ 2) := by
  have hmargin := (rareNecessaryAccuracyThreshold_spec hd hδ hδ1 hε hε0).2
  have hlogK : 0 < Real.log necessaryRareMultiplier :=
    Real.log_pos (by linarith [necessaryRareMultiplier_ge_two])
  have hlog : 0 < Real.log (d / (δ * ε ^ 2)) := by linarith
  unfold ambiguityScale
  split_ifs
  · exact lt_min (Real.exp_pos D) hlog
  · exact hlog

/-- Necessary score accuracy for either fixed KL orientation, using the
actual rare-target common-score construction at mass K*epsilon². -/
theorem rare_necessary_score_accuracy_of_uniform_risk {d : ℕ} {D δ esc ε : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    (hd : 0 < d) (hD : 1 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 ≤ esc) (hcase : D = d ∨ Real.log 3 ≤ D)
    (hε : 0 < ε) (hε0 : ε ≤ rareNecessaryAccuracyThreshold)
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (haccuracy : uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (ε ^ 2) ∨
      uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (ε ^ 2)) :
    esc ≤ rareNecessaryScoreCoefficient * ε / Real.sqrt (ambiguityScale d D δ (ε ^ 2)) := by
  have hK : 1 ≤ necessaryRareMultiplier := by linarith [necessaryRareMultiplier_ge_two]
  have hKpos : 0 < necessaryRareMultiplier := by linarith
  have hβ : 0 < necessaryRareMultiplier * ε ^ 2 := mul_pos hKpos (sq_pos_of_pos hε)
  obtain ⟨hβ0, hmargin⟩ := rareNecessaryAccuracyThreshold_spec hd hδ hδ1 hε hε0
  have hlower := rare_ambiguity_uniform_risks hd hD hDd hδ hδ1 hβ hβ0 he hcase A μ
  have hENN : ENNReal.ofReal (rareRiskConstant * min (necessaryRareMultiplier * ε ^ 2)
      (esc ^ 2 * ambiguityScale d D δ (necessaryRareMultiplier * ε ^ 2))) ≤ ENNReal.ofReal (ε ^ 2) := by
    rcases haccuracy with hF | hR
    · exact hlower.1.trans hF
    · exact hlower.2.trans hR
  have hreal := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp hENN
  have hscale := ambiguityScale_scaled_mass_ge_half (D := D) hd hδ hε hK hmargin
  exact necessary_score_accuracy rareRiskConstant_pos necessaryRareMultiplier_risk hε he
    (rare_accuracy_ambiguityScale_pos hd hδ hδ1 hε hε0) hscale hreal

/-- One absolute coefficient covering both intrinsic-dimension branches. -/
noncomputable def necessaryScoreCoefficient : ℝ := max rareNecessaryScoreCoefficient
  (Real.sqrt (3 / (ambiguityRiskConstant * Real.log 2)))

/-- One positive absolute accuracy threshold for the public all-dimension bound. -/
noncomputable def necessaryAccuracyThreshold : ℝ := min rareNecessaryAccuracyThreshold
  (Real.sqrt (ambiguityRiskConstant / 2))

theorem necessaryScoreCoefficient_pos : 0 < necessaryScoreCoefficient :=
  rareNecessaryScoreCoefficient_pos.trans_le (le_max_left _ _)

theorem necessaryAccuracyThreshold_pos : 0 < necessaryAccuracyThreshold := by
  apply lt_min rareNecessaryAccuracyThreshold_pos
  exact Real.sqrt_pos.mpr (div_pos ambiguityRiskConstant_pos (by norm_num))

theorem necessaryAccuracyThreshold_le_rare : necessaryAccuracyThreshold ≤ rareNecessaryAccuracyThreshold :=
  min_le_left _ _

/-- Strict positivity of the source accuracy scale in the final all-dimension range. -/
theorem accuracy_ambiguityScale_pos {d : ℕ} {D δ ε : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε0 : ε ≤ necessaryAccuracyThreshold) : 0 < ambiguityScale d D δ (ε ^ 2) :=
  rare_accuracy_ambiguityScale_pos hd hδ hδ1 hε (hε0.trans necessaryAccuracyThreshold_le_rare)

/-- Every admissible intrinsic bound has at least the absolute logarithmic
scale log(2) in the fixed-mass obstruction. -/
theorem log_two_le_tvAmbiguityScale {d : ℕ} {D δ : ℝ}
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log 2 ≤ tvAmbiguityScale d D δ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hratio : 1 ≤ (d : ℝ) / δ := (le_div_iff₀ hδ).2 (by linarith)
  have hlog : Real.log 2 ≤ Real.log (1 + d / δ) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hcap : Real.log 2 ≤ Real.exp D := hlog1.trans
    ((Real.one_le_exp_iff).2 (by linarith))
  unfold tvAmbiguityScale
  split_ifs
  · exact le_min hcap hlog
  · exact hlog

/-- The final public necessary score bound covers every intrinsic dimension
1<=D<=d and either fixed actual KL orientation. -/
theorem necessary_score_accuracy_of_uniform_risk {d : ℕ} {D δ esc ε : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    (hd : 0 < d) (hD : 1 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 ≤ esc) (hε : 0 < ε) (hε0 : ε ≤ necessaryAccuracyThreshold)
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (haccuracy : uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (ε ^ 2) ∨
      uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (ε ^ 2)) :
    esc ≤ necessaryScoreCoefficient * ε / Real.sqrt (ambiguityScale d D δ (ε ^ 2)) := by
  have hH := accuracy_ambiguityScale_pos (D := D) hd hδ hδ1 hε hε0
  have hsH : 0 < Real.sqrt (ambiguityScale d D δ (ε ^ 2)) := Real.sqrt_pos.mpr hH
  by_cases hcase : D = d ∨ Real.log 3 ≤ D
  · have h := rare_necessary_score_accuracy_of_uniform_risk hd hD hDd hδ hδ1 he hcase
      hε (hε0.trans necessaryAccuracyThreshold_le_rare) A μ haccuracy
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le) hsH.le)
  · have hlt : D < d := lt_of_le_of_ne hDd (fun h => hcase (Or.inl h))
    have hDlog : D < Real.log 3 := by
      by_contra h
      exact hcase (Or.inr (le_of_not_gt h))
    have hH3 : ambiguityScale d D δ (ε ^ 2) ≤ 3 := by
      rw [ambiguityScale, ite_eq_left hlt]
      exact (min_le_left _ _).trans ((Real.exp_le_exp.mpr hDlog.le).trans_eq
        (Real.exp_log (by norm_num : (0 : ℝ) < 3)))
    have hc := ambiguityRiskConstant_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hHamb := log_two_le_tvAmbiguityScale hd hD hδ hδ1
    have hεroot : ε ≤ Real.sqrt (ambiguityRiskConstant / 2) := hε0.trans (min_le_right _ _)
    have hεsq : ε ^ 2 ≤ ambiguityRiskConstant / 2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ ambiguityRiskConstant / 2 by positivity),
        Real.sqrt_nonneg (ambiguityRiskConstant / 2)]
    have hlower := ambiguity_uniform_risks hd hD hDd hδ hδ1 he A μ
    have hENN : ENNReal.ofReal (ambiguityRiskConstant * min 1
        (esc ^ 2 * tvAmbiguityScale d D δ)) ≤ ENNReal.ofReal (ε ^ 2) := by
      rcases haccuracy with hF | hR
      · exact hlower.1.trans hF
      · exact hlower.2.trans hR
    have hrisk := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp hENN
    have hbranch : ambiguityRiskConstant * (esc ^ 2 * tvAmbiguityScale d D δ) ≤ ε ^ 2 := by
      by_cases hsmall : esc ^ 2 * tvAmbiguityScale d D δ ≤ 1
      · rwa [min_eq_right hsmall] at hrisk
      · rw [min_eq_left (le_of_not_ge hsmall)] at hrisk
        linarith
    have hbase : ambiguityRiskConstant * esc ^ 2 * Real.log 2 ≤ ε ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hHamb (mul_nonneg hc.le (sq_nonneg esc))]
    have hprod : esc ^ 2 * ambiguityScale d D δ (ε ^ 2) ≤
        (3 / (ambiguityRiskConstant * Real.log 2)) * ε ^ 2 := by
      have hdpos : 0 < ambiguityRiskConstant * Real.log 2 := mul_pos hc hlog2
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hdpos).2
      have hHmul := mul_le_mul_of_nonneg_left hH3 (sq_nonneg esc)
      have hmul := mul_le_mul_of_nonneg_right hHmul hdpos.le
      nlinarith
    have hsmall : esc ≤ Real.sqrt (3 / (ambiguityRiskConstant * Real.log 2)) * ε /
        Real.sqrt (ambiguityScale d D δ (ε ^ 2)) := by
      apply (le_div_iff₀ hsH).2
      apply (sq_le_sq₀ (mul_nonneg he hsH.le) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hH.le,
        Real.sq_sqrt (show 0 ≤ 3 / (ambiguityRiskConstant * Real.log 2) by positivity)]
      exact hprod
    exact hsmall.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le) hsH.le)

end DiffusionLower.Ambiguity
