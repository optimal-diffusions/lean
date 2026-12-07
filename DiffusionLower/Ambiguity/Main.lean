import DiffusionLower.Ambiguity.Calibration
import DiffusionLower.Ambiguity.CommonOracle
import DiffusionLower.Ambiguity.WithinPair
import DiffusionLower.Ambiguity.SinglePairSeparation
import DiffusionLower.Ambiguity.ScoreCost

/-!
# Common-score witnesses and the source ambiguity conclusions

The witness retains the stronger guarantee at every positive variance, even
though the model's Input requests only variances at least delta.  Both priors
and the supplied field below are always projected from the actual Inputs.
-/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.Ambiguity

/-- The source score promise at every positive noise variance. -/
def PositiveScoreBound {d : ℕ} (π : Measure (Euc d)) (s : Field d) (esc : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ENNReal.ofReal t *
    ∫⁻ x, ENNReal.ofReal (‖s t x - exactScore π t x‖ ^ 2) ∂smoothed π t ≤
      ENNReal.ofReal (esc ^ 2)

/-- Actual admissible inputs with one field, including the source's finite
line support and its literal midpoint-score interpretation. -/
structure CommonScorePair (d : ℕ) (D δ esc : ℝ) where
  plus : Input d D δ esc
  minus : Input d D δ esc
  same_field : plus.field = minus.field
  positive_plus : PositiveScoreBound plus.prior plus.field esc
  positive_minus : PositiveScoreBound minus.prior minus.field esc
  finite_plus : plus.prior.support.Finite
  finite_minus : minus.prior.support.Finite
  line_support : ∃ hd : 0 < d,
    plus.prior.support ⊆ Set.range (line hd) ∧ minus.prior.support ⊆ Set.range (line hd)
  midpoint_score : ∀ t : ℝ, 0 < t → ∀ x : Euc d,
    plus.field t x = exactScore
      ((1 / 2 : ℝ≥0∞) • plus.prior + (1 / 2 : ℝ≥0∞) • minus.prior) t x

/-- Restrict the stronger positive-time promise to the model's advertised
range. This constructor introduces no new oracle or admissibility notion. -/
def inputOfPositiveScoreBound {d : ℕ} {D δ esc : ℝ} (hδ : 0 < δ)
    (π : Measure (Euc d)) (s : Field d) (hπ : IsAdmissiblePrior d D δ π)
    (hm : Measurable s.onQueries) (hs : PositiveScoreBound π s esc) : Input d D δ esc where
  prior := π
  field := s
  prior_ok := hπ
  field_ok := ⟨hm, fun t ht => hs t (hδ.trans_le ht)⟩

 theorem prior_support_on_line {d n : ℕ} (hd : 0 < d) (R : ℝ)
    (radii : Fin n → ℝ) (β α : ℝ) :
    (prior hd R radii β α).support ⊆ Set.range (line hd) := by
  intro x hx
  obtain ⟨i,hi⟩ := support_prior_subset hd R radii β α hx
  refine ⟨scalarLocation R radii i, ?_⟩
  rw [← location_eq_line_scalar]
  exact hi

/-- The rare-mass threshold is fixed at the absolute source spacing 128,
before any problem parameter or algorithm is supplied. -/
noncomputable def rareMassThreshold : ℝ :=
  Classical.choose (exists_uniform_admissibility (by norm_num : (1 : ℝ) ≤ 128))

 theorem rareMassThreshold_pos : 0 < rareMassThreshold :=
  (Classical.choose_spec (exists_uniform_admissibility (by norm_num : (1 : ℝ) ≤ 128))).1

 theorem rareMassThreshold_le_half : rareMassThreshold ≤ 1 / 2 :=
  (Classical.choose_spec (exists_uniform_admissibility (by norm_num : (1 : ℝ) ≤ 128))).2.1

 theorem rarePrior_admissible {d : ℕ} (hd : 0 < d) {D δ β α : ℝ}
    (hD : 1 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 < β) (hβ0 : β ≤ rareMassThreshold) (hα : |α| ≤ 1)
    (hcase : D = d ∨ Real.log 3 ≤ D) :
    IsAdmissiblePrior d D δ (rarePrior hd 128 D δ β α) :=
  (Classical.choose_spec (exists_uniform_admissibility (by norm_num : (1 : ℝ) ≤ 128))).2.2
    d hd D δ β α hD hDd hδ hδ1 hβ hβ0 hα hcase

/-- An absolute bias coefficient selected before the problem parameters. -/
noncomputable def scoreBiasCoefficient : ℝ :=
  Classical.choose (exists_calibration_coefficient scoreEnergyConstant_pos.le)

 theorem scoreBiasCoefficient_pos : 0 < scoreBiasCoefficient :=
  (Classical.choose_spec (exists_calibration_coefficient scoreEnergyConstant_pos.le)).1

 theorem scoreBiasCoefficient_le_half : scoreBiasCoefficient ≤ 1 / 2 :=
  (Classical.choose_spec (exists_calibration_coefficient scoreEnergyConstant_pos.le)).2.1

 theorem scoreBiasCoefficient_energy : scoreEnergyConstant * scoreBiasCoefficient ^ 2 ≤ 1 :=
  (Classical.choose_spec (exists_calibration_coefficient scoreEnergyConstant_pos.le)).2.2

noncomputable def rareRiskConstant : ℝ := scoreBiasCoefficient ^ 2 / 4096

 theorem rareRiskConstant_pos : 0 < rareRiskConstant := by
  have := scoreBiasCoefficient_pos
  unfold rareRiskConstant
  positivity

 theorem rareRiskConstant_le_one : rareRiskConstant ≤ 1 := by
  have hp := scoreBiasCoefficient_pos
  have hh := scoreBiasCoefficient_le_half
  unfold rareRiskConstant
  nlinarith

noncomputable def rarePairBias (d : ℕ) (D δ β esc : ℝ) : ℝ :=
  calibratedTilt scoreBiasCoefficient esc (pairCount (1 / 16) (ambiguityScale d D δ β)) β

 theorem rarePairBias_nonneg {d : ℕ} {D δ β esc : ℝ} (he : 0 ≤ esc) :
    0 ≤ rarePairBias d D δ β esc := calibratedTilt_nonneg scoreBiasCoefficient_pos.le he

 theorem rarePairBias_abs_le_half {d : ℕ} {D δ β esc : ℝ} (he : 0 ≤ esc) :
    |rarePairBias d D δ β esc| ≤ 1 / 2 := by
  rw [abs_of_nonneg (rarePairBias_nonneg he)]
  exact calibratedTilt_le_half scoreBiasCoefficient_pos.le scoreBiasCoefficient_le_half

/-- The actual calibrated source priors, with the actual midpoint field and
all positive-time score guarantees discharged by the proved energy theorem. -/
noncomputable def rareCommonScorePair {d : ℕ} (hd : 0 < d) {D δ β esc : ℝ}
    (hD : 1 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 < β) (hβ0 : β ≤ rareMassThreshold) (he : 0 ≤ esc)
    (hcase : D = d ∨ Real.log 3 ≤ D) : CommonScorePair d D δ esc := by
  let n := pairCount (1 / 16) (ambiguityScale d D δ β)
  have hn : 0 < n := pairCount_pos _ _
  let α := rarePairBias d D δ β esc
  have ha0 : 0 ≤ α := rarePairBias_nonneg he
  have ha : |α| ≤ 1 / 2 := rarePairBias_abs_le_half he
  have ha1 : |α| ≤ 1 := ha.trans (by norm_num)
  have hβ1 : β ≤ 1 := hβ0.trans (rareMassThreshold_le_half.trans (by norm_num))
  let s := rarePairScoreField hd hn 128 δ β hβ.le hβ1
  have hbudget : scoreEnergyConstant * α ^ 2 * β / n ≤ esc ^ 2 :=
    calibratedTilt_score_budget scoreEnergyConstant_pos.le scoreBiasCoefficient_energy he
      (by exact_mod_cast hn) hβ
  have hplus : PositiveScoreBound (rarePrior hd 128 D δ β α) s esc := by
    intro t ht
    exact (rare_pair_score_loss_le hd hn (by norm_num : (128 : ℝ) ≤ 128)
      hδ hβ hβ1 ht α ha).trans (ENNReal.ofReal_le_ofReal hbudget)
  have hminus : PositiveScoreBound (rarePrior hd 128 D δ β (-α)) s esc := by
    intro t ht
    have h := rare_pair_score_loss_le hd hn (by norm_num : (128 : ℝ) ≤ 128)
      hδ hβ hβ1 ht (-α) (by simpa using ha)
    exact h.trans (ENNReal.ofReal_le_ofReal (by simpa only [neg_sq] using hbudget))
  let I := inputOfPositiveScoreBound hδ (rarePrior hd 128 D δ β α) s
    (rarePrior_admissible hd hD hDd hδ hδ1 hβ hβ0 ha1 hcase)
    (measurable_rarePairScoreField hd hn 128 δ β hβ.le hβ1) hplus
  let J := inputOfPositiveScoreBound hδ (rarePrior hd 128 D δ β (-α)) s
    (rarePrior_admissible hd hD hDd hδ hδ1 hβ hβ0 (by simpa using ha1) hcase)
    (measurable_rarePairScoreField hd hn 128 δ β hβ.le hβ1) hminus
  refine ⟨I,J,rfl,hplus,hminus,finite_support_prior hd _ _ β α,
    finite_support_prior hd _ _ β (-α), ⟨hd,prior_support_on_line hd _ _ β α,
      prior_support_on_line hd _ _ β (-α)⟩,?_⟩
  intro t ht x
  change s t x = exactScore
    ((1 / 2 : ℝ≥0∞) • prior hd (centerSpacing 128 n δ β) (fun j : Fin n => pairRadius δ j.val) β α +
      (1 / 2 : ℝ≥0∞) • prior hd (centerSpacing 128 n δ β) (fun j : Fin n => pairRadius δ j.val) β (-α)) t x
  rw [prior_midpoint hd _ _ hβ.le hβ1 ha1]
  exact rarePairScoreField_eq_exactScore hd hn 128 δ β hβ.le hβ1 ht x

 theorem rareCommonScorePair_hellinger {d : ℕ} (hd : 0 < d) {D δ β esc : ℝ}
    (hD : 1 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 < β) (hβ0 : β ≤ rareMassThreshold) (he : 0 ≤ esc)
    (hcase : D = d ∨ Real.log 3 ≤ D) :
    let P := rareCommonScorePair hd hD hDd hδ hδ1 hβ hβ0 he hcase
    rarePairBias d D δ β esc ^ 2 * β / 32 ≤ SqrtDiffusion.squaredHellinger P.plus.target P.minus.target := by
  dsimp only
  exact source_rare_target_hellinger hd (pairCount_pos _ _) (by norm_num : (4 : ℝ) ≤ 128)
    hβ (hβ0.trans (rareMassThreshold_le_half.trans (by norm_num)))
    (rarePairBias_nonneg he) ((rarePairBias_abs_le_half he).trans (by norm_num)) hδ

 theorem rareCommonScorePair_tv {d : ℕ} (hd : 0 < d) {D δ β esc : ℝ}
    (hD : 1 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 < β) (hβ0 : β ≤ rareMassThreshold) (he : 0 ≤ esc)
    (hcase : D = d ∨ Real.log 3 ≤ D) :
    let P := rareCommonScorePair hd hD hDd hδ hδ1 hβ hβ0 he hcase
    rarePairBias d D δ β esc * β / 4 ≤ SqrtDiffusion.totalVariationDistance P.plus.target P.minus.target := by
  dsimp only
  exact source_rare_target_tv hd (pairCount_pos _ _) (by norm_num : (4 : ℝ) ≤ 128)
    hβ (hβ0.trans (rareMassThreshold_le_half.trans (by norm_num)))
    (rarePairBias_nonneg he) ((rarePairBias_abs_le_half he).trans (by norm_num)) hδ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The source rare-component obstruction, in both actual extended KL risks.
The constants are absolute and there is no small-score or finite-risk premise. -/
 theorem rare_ambiguity_uniform_risks {d : ℕ} (hd : 0 < d) {D δ β esc : ℝ}
    (hD : 1 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 < β) (hβ0 : β ≤ rareMassThreshold) (he : 0 ≤ esc)
    (hcase : D = d ∨ Real.log 3 ≤ D)
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (rareRiskConstant * min β (esc ^ 2 * ambiguityScale d D δ β)) ≤
      uniformForwardKL A μ D δ esc ∧
    ENNReal.ofReal (rareRiskConstant * min β (esc ^ 2 * ambiguityScale d D δ β)) ≤
      uniformReverseKL A μ D δ esc := by
  let P := rareCommonScorePair hd hD hDd hδ hδ1 hβ hβ0 he hcase
  have hβ1 : β ≤ 1 := hβ0.trans (rareMassThreshold_le_half.trans (by norm_num))
  have hH := ambiguityScale_nonneg (D := D) hd hδ hδ1 hβ hβ1
  have hn : ambiguityScale d D δ β / 32 ≤ (pairCount (1 / 16) (ambiguityScale d D δ β) : ℝ) := by
    have h := half_mul_le_pairCount (1 / 16) (ambiguityScale d D δ β)
    nlinarith
  have hmass := calibratedTilt_mass_lower (k := scoreBiasCoefficient) he hH hn hβ
  have hsep := rareCommonScorePair_hellinger hd hD hDd hδ hδ1 hβ hβ0 he hcase
  have hlower : rareRiskConstant * min β (esc ^ 2 * ambiguityScale d D δ β) ≤
      SqrtDiffusion.squaredHellinger P.plus.target P.minus.target / 4 := by
    change (scoreBiasCoefficient ^ 2 / 4096) * min β (esc ^ 2 * ambiguityScale d D δ β) ≤ _
    change (scoreBiasCoefficient ^ 2 / 32) * min β (esc ^ 2 * ambiguityScale d D δ β) ≤
      rarePairBias d D δ β esc ^ 2 * β at hmass
    nlinarith
  have horacle : P.plus.oracle = P.minus.oracle := congrArg (fun s : Field d => s.onQueries) P.same_field
  exact ⟨(ENNReal.ofReal_le_ofReal hlower).trans (hellinger_le_uniformForwardKL A μ P.plus P.minus horacle),
    (ENNReal.ofReal_le_ofReal hlower).trans (hellinger_le_uniformReverseKL A μ P.plus P.minus horacle)⟩

noncomputable def singlePairBias (esc : ℝ) : ℝ := scoreBiasCoefficient * min 1 esc

 theorem singlePairBias_nonneg {esc : ℝ} (he : 0 ≤ esc) : 0 ≤ singlePairBias esc := by
  unfold singlePairBias
  exact mul_nonneg scoreBiasCoefficient_pos.le (le_min (by norm_num) he)

 theorem singlePairBias_abs_le_half {esc : ℝ} (he : 0 ≤ esc) : |singlePairBias esc| ≤ 1 / 2 := by
  rw [abs_of_nonneg (singlePairBias_nonneg he)]
  have h := calibratedTilt_le_half (esc := esc) (n := 1) (β := 1)
    scoreBiasCoefficient_pos.le scoreBiasCoefficient_le_half
  simpa [calibratedTilt, singlePairBias] using h

/-- The actual no-background pair handles the small intrinsic-dimension branch. -/
noncomputable def singleCommonScorePair {d : ℕ} (hd : 0 < d) {D δ esc : ℝ}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδd : δ ≤ d) (he : 0 ≤ esc) : CommonScorePair d D δ esc := by
  let α := singlePairBias esc
  let s := singlePairScoreField hd δ
  have ha : |α| ≤ 1 / 2 := singlePairBias_abs_le_half he
  have ha1 : |α| ≤ 1 := ha.trans (by norm_num)
  have hbudget : scoreEnergyConstant * α ^ 2 ≤ esc ^ 2 := by
    have h := calibratedTilt_score_budget (n := 1) (β := 1)
      scoreEnergyConstant_pos.le scoreBiasCoefficient_energy he (by norm_num) (by norm_num)
    simpa [calibratedTilt, α, singlePairBias] using h
  have hplus : PositiveScoreBound (singlePairPrior hd δ α) s esc := by
    intro t ht
    exact (single_pair_score_loss_le hd hδ ht α ha).trans (ENNReal.ofReal_le_ofReal hbudget)
  have hminus : PositiveScoreBound (singlePairPrior hd δ (-α)) s esc := by
    intro t ht
    exact (single_pair_score_loss_le hd hδ ht (-α) (by simpa using ha)).trans
      (ENNReal.ofReal_le_ofReal (by simpa only [neg_sq] using hbudget))
  let I := inputOfPositiveScoreBound hδ (singlePairPrior hd δ α) s
    (singlePairPrior_admissible hd hD hδ hδd ha1) (measurable_singlePairScoreField hd δ) hplus
  let J := inputOfPositiveScoreBound hδ (singlePairPrior hd δ (-α)) s
    (singlePairPrior_admissible hd hD hδ hδd (by simpa using ha1))
    (measurable_singlePairScoreField hd δ) hminus
  refine ⟨I,J,rfl,hplus,hminus,finite_support_prior hd _ _ 1 α,
    finite_support_prior hd _ _ 1 (-α), ⟨hd,prior_support_on_line hd _ _ 1 α,
      prior_support_on_line hd _ _ 1 (-α)⟩,?_⟩
  intro t ht x
  change s t x = exactScore
    ((1 / 2 : ℝ≥0∞) • prior hd 0 (fun _ : Fin 1 => Real.sqrt δ) 1 α +
      (1 / 2 : ℝ≥0∞) • prior hd 0 (fun _ : Fin 1 => Real.sqrt δ) 1 (-α)) t x
  rw [prior_midpoint hd _ _ (by norm_num : (0 : ℝ) ≤ 1) le_rfl ha1]
  exact singlePairScoreField_eq_exactScore hd δ ht x

 theorem singleCommonScorePair_tv {d : ℕ} (hd : 0 < d) {D δ esc : ℝ}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδd : δ ≤ d) (he : 0 ≤ esc) :
    let P := singleCommonScorePair hd hD hδ hδd he
    singlePairBias esc / 4 ≤ SqrtDiffusion.totalVariationDistance P.plus.target P.minus.target := by
  dsimp only
  exact singlePair_target_tv hd (singlePairBias_nonneg he)
    ((singlePairBias_abs_le_half he).trans (by norm_num)) hδ

noncomputable def rareTVConstant : ℝ :=
  scoreBiasCoefficient * rareMassThreshold / 4 * min 1 (Real.sqrt (1 / (32 * rareMassThreshold)))
noncomputable def singleTVConstant : ℝ := scoreBiasCoefficient / (4 * Real.sqrt 3)
noncomputable def pairedTVConstant : ℝ := min rareTVConstant singleTVConstant
noncomputable def ambiguityRiskConstant : ℝ := pairedTVConstant ^ 2 / 4

 theorem rareTVConstant_pos : 0 < rareTVConstant := by
  have hk := scoreBiasCoefficient_pos
  have hb := rareMassThreshold_pos
  unfold rareTVConstant
  positivity

 theorem singleTVConstant_pos : 0 < singleTVConstant := by
  have hk := scoreBiasCoefficient_pos
  unfold singleTVConstant
  positivity

 theorem pairedTVConstant_pos : 0 < pairedTVConstant := lt_min rareTVConstant_pos singleTVConstant_pos

 theorem ambiguityRiskConstant_pos : 0 < ambiguityRiskConstant := by
  have h := pairedTVConstant_pos
  unfold ambiguityRiskConstant
  positivity

/-- All source dimensions admit actual finite-support inputs on one line
with one measurable midpoint score and the stated terminal TV obstruction. -/
 theorem paired_targets {d : ℕ} (hd : 0 < d) {D δ esc : ℝ}
    (hD : 1 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) :
    ∃ P : CommonScorePair d D δ esc,
      pairedTVConstant * min 1 (esc * Real.sqrt (tvAmbiguityScale d D δ)) ≤
        SqrtDiffusion.totalVariationDistance P.plus.target P.minus.target := by
  have hH := tvAmbiguityScale_pos (D := D) hd hδ
  have hmin : 0 ≤ min 1 (esc * Real.sqrt (tvAmbiguityScale d D δ)) := by positivity
  by_cases hcase : D = d ∨ Real.log 3 ≤ D
  · let P := rareCommonScorePair hd hD hDd hδ hδ1 rareMassThreshold_pos le_rfl he hcase
    refine ⟨P,?_⟩
    have hcomp := (fixed_mass_scale_comparison (D := D) hd hδ hδ1
      rareMassThreshold_pos rareMassThreshold_le_half).1
    have hc := half_mul_le_pairCount (1 / 16) (ambiguityScale d D δ rareMassThreshold)
    have hn : tvAmbiguityScale d D δ / 32 ≤
        (pairCount (1 / 16) (ambiguityScale d D δ rareMassThreshold) : ℝ) := by nlinarith
    have hcal := rare_tv_calibration_lower scoreBiasCoefficient_pos.le he hH.le hn rareMassThreshold_pos
    change rareTVConstant * min 1 (esc * Real.sqrt (tvAmbiguityScale d D δ)) ≤
      rarePairBias d D δ rareMassThreshold esc * rareMassThreshold / 4 at hcal
    have hsep := rareCommonScorePair_tv hd hD hDd hδ hδ1 rareMassThreshold_pos le_rfl he hcase
    exact (mul_le_mul_of_nonneg_right (min_le_left rareTVConstant singleTVConstant) hmin).trans (hcal.trans hsep)
  · have hlt : D < d := lt_of_le_of_ne hDd (fun heq => hcase (Or.inl heq))
    have hD3 : D ≤ Real.log 3 := by
      by_contra h
      exact hcase (Or.inr (le_of_lt (lt_of_not_ge h)))
    have hδd : δ ≤ d := hδ1.trans (by exact_mod_cast hd)
    let P := singleCommonScorePair hd hD hδ hδd he
    refine ⟨P,?_⟩
    have hcal := single_tv_calibration_lower scoreBiasCoefficient_pos.le he
      (tvAmbiguityScale_le_three hlt hD3 (δ := δ))
    change singleTVConstant * min 1 (esc * Real.sqrt (tvAmbiguityScale d D δ)) ≤
      singlePairBias esc / 4 at hcal
    have hsep := singleCommonScorePair_tv hd hD hδ hδd he
    exact (mul_le_mul_of_nonneg_right (min_le_right rareTVConstant singleTVConstant) hmin).trans (hcal.trans hsep)

/-- The fixed-mass common-score obstruction in both actual KL orientations,
including the small intrinsic-dimension branch. -/
 theorem ambiguity_uniform_risks {d : ℕ} (hd : 0 < d) {D δ esc : ℝ}
    (hD : 1 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc)
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (ambiguityRiskConstant * min 1 (esc ^ 2 * tvAmbiguityScale d D δ)) ≤
      uniformForwardKL A μ D δ esc ∧
    ENNReal.ofReal (ambiguityRiskConstant * min 1 (esc ^ 2 * tvAmbiguityScale d D δ)) ≤
      uniformReverseKL A μ D δ esc := by
  obtain ⟨P,hsep⟩ := paired_targets hd hD hDd hδ hδ1 he
  have hH := tvAmbiguityScale_pos (D := D) hd hδ
  have hsq := pow_le_pow_left₀
    (mul_nonneg pairedTVConstant_pos.le (by positivity : 0 ≤ min 1 (esc * Real.sqrt (tvAmbiguityScale d D δ)))) hsep 2
  rw [mul_pow, min_sqrt_sq he hH.le] at hsq
  have hlower : ambiguityRiskConstant * min 1 (esc ^ 2 * tvAmbiguityScale d D δ) ≤
      SqrtDiffusion.totalVariationDistance P.plus.target P.minus.target ^ 2 / 4 := by
    unfold ambiguityRiskConstant
    nlinarith
  have horacle : P.plus.oracle = P.minus.oracle := congrArg (fun s : Field d => s.onQueries) P.same_field
  exact ⟨(ENNReal.ofReal_le_ofReal hlower).trans (tv_sq_le_uniformForwardKL A μ P.plus P.minus horacle),
    (ENNReal.ofReal_le_ofReal hlower).trans (tv_sq_le_uniformReverseKL A μ P.plus P.minus horacle)⟩

end DiffusionLower.Ambiguity
