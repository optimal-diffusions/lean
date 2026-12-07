import DiffusionLower.Dense.PrivateWitness
import DiffusionLower.Dense.Visibility
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Absolute dense parameters and the actual exponential remainder

All constants are fixed numbers or choices from proved absolute Visibility
thresholds. The floor comparison and each local-error comparison are proved,
not premises on a hypothetical family.
-/

namespace DiffusionLower.Dense
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- One fixed source terminal local variance. -/
def terminalVariance : ℝ := 1/1024

theorem terminalVariance_pos : 0 < terminalVariance := by norm_num [terminalVariance]
theorem terminalVariance_le_one : terminalVariance ≤ 1 := by norm_num [terminalVariance]

/-- The source linear dimension coefficient `t0/9`. -/
def dimensionScale : ℝ := terminalVariance/9

theorem dimensionScale_pos : 0 < dimensionScale := by norm_num [dimensionScale, terminalVariance]
theorem dimensionScale_le_one : dimensionScale ≤ 1 := by norm_num [dimensionScale, terminalVariance]

/-- The literal source floor at the chosen absolute terminal variance. -/
noncomputable def localDimension (D : ℝ) : ℕ := ⌊terminalVariance*D/9⌋₊

/-- The actual base in the fixed-output private-hit bound. -/
noncomputable def privateHitBase : ℝ := 32*Real.exp 1*terminalVariance

theorem privateHitBase_pos : 0 < privateHitBase := by
  unfold privateHitBase terminalVariance
  positivity

theorem privateHitBase_lt_one : privateHitBase < 1 := by
  have h := Real.exp_one_lt_three
  unfold privateHitBase terminalVariance
  nlinarith

/-- One remainder exponent simultaneously covers atom loss, private hits, and
source lower book mass. Each factor is the actual floor loss for that error. -/
noncomputable def remainderRate : ℝ :=
  min (witnessTailRate*dimensionScale/2)
    (min ((-Real.log privateHitBase)*dimensionScale/4) (Real.log 2*dimensionScale/8))

theorem remainderRate_pos : 0 < remainderRate := by
  have hw := witnessTailRate_pos
  have hα := dimensionScale_pos
  have hb : 0 < -Real.log privateHitBase := neg_pos.mpr
    (Real.log_neg privateHitBase_pos privateHitBase_lt_one)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold remainderRate
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- The unified source remainder, with explicit absolute leading coefficient4. -/
noncomputable def remainder (D : ℝ) : ℝ := 4*Real.exp (-remainderRate*D)

theorem remainder_pos (D : ℝ) : 0 < remainder D := by unfold remainder; positivity

/-- The actual floor is bounded above by its unrounded real value. -/
theorem localDimension_le_scaled {D : ℝ} (hD : 0 ≤ D) :
    (localDimension D : ℝ) ≤ dimensionScale*D := by
  have ht := terminalVariance_pos
  have hnonneg : 0 ≤ terminalVariance*D/9 := by positivity
  simpa only [localDimension, dimensionScale, div_mul_eq_mul_div] using Nat.floor_le hnonneg

theorem localDimension_le {D : ℝ} (hD : 0 ≤ D) : (localDimension D : ℝ) ≤ D :=
  (localDimension_le_scaled hD).trans (by nlinarith [dimensionScale_le_one])

/-- Losing at most one in the actual floor loses at most a factor two. -/
theorem scaled_le_two_localDimension {D : ℝ} (hD : 18/terminalVariance ≤ D) :
    dimensionScale*D/2 ≤ (localDimension D : ℝ) := by
  have ht := terminalVariance_pos
  have hr : 2 ≤ dimensionScale*D := by
    have h := (div_le_iff₀ ht).1 hD
    unfold dimensionScale
    nlinarith
  have hfloor := Nat.lt_floor_add_one (terminalVariance*D/9)
  change terminalVariance*D/9 < (localDimension D : ℝ)+1 at hfloor
  unfold dimensionScale at *
  nlinarith

/-- The actual local space fits in every ambient dimension allowed by the source. -/
theorem localDimension_le_ambient {d : ℕ} {D : ℝ} (hD : 0 ≤ D) (hDd : D ≤ d) :
    localDimension D ≤ d := by
  exact_mod_cast (localDimension_le hD).trans hDd

/-- An explicit large-dimensional threshold supplies any prescribed finite count. -/
theorem le_localDimension {n : ℕ} {D : ℝ}
    (hD : 18*((n : ℝ)+1)/terminalVariance ≤ D) : n ≤ localDimension D := by
  have ht := terminalVariance_pos
  have hmul := (div_le_iff₀ ht).1 hD
  have hnonneg : 0 ≤ terminalVariance*D/9 := by nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  apply (Nat.le_floor_iff hnonneg).2
  nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]

/-- The atom-hit Gaussian tail is dominated by the actual unified remainder. -/
theorem witness_tail_le_remainder {D : ℝ} (hD : 18/terminalVariance ≤ D) :
    Real.exp (-witnessTailRate*(localDimension D : ℝ)) ≤ remainder D := by
  have hD0 : 0 ≤ D := (div_nonneg (by norm_num) terminalVariance_pos.le).trans hD
  have hr : remainderRate ≤ witnessTailRate*dimensionScale/2 := min_le_left _ _
  have h1 := mul_le_mul_of_nonneg_right hr hD0
  have h2 := mul_le_mul_of_nonneg_left (scaled_le_two_localDimension hD) witnessTailRate_pos.le
  have he : -witnessTailRate*(localDimension D : ℝ) ≤ -remainderRate*D := by nlinarith
  have h := Real.exp_le_exp.mpr he
  unfold remainder
  nlinarith [Real.exp_pos (-remainderRate*D)]

/-- The actual `4*b^(m/2)` fixed-output hit estimate has this same remainder. -/
theorem private_hit_le_remainder {D : ℝ} (hD : 18/terminalVariance ≤ D) :
    4*privateHitBase^((localDimension D : ℝ)/2) ≤ remainder D := by
  have hD0 : 0 ≤ D := (div_nonneg (by norm_num) terminalVariance_pos.le).trans hD
  have hb : 0 < -Real.log privateHitBase := neg_pos.mpr
    (Real.log_neg privateHitBase_pos privateHitBase_lt_one)
  have hr : remainderRate ≤ (-Real.log privateHitBase)*dimensionScale/4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h1 := mul_le_mul_of_nonneg_right hr hD0
  have h2 := mul_le_mul_of_nonneg_left (scaled_le_two_localDimension hD) (div_nonneg hb.le (by norm_num : (0:ℝ)≤2))
  rw [Real.rpow_def_of_pos privateHitBase_pos]
  unfold remainder
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num : (0:ℝ)≤4)
  nlinarith

/-- The lower book-mass cutoff is proved below the actual unified remainder. -/
theorem mass_cutoff_le_remainder {D : ℝ} (hD : 18/terminalVariance ≤ D) :
    (2 : ℝ)^(-(localDimension D : ℝ)/4) ≤ remainder D := by
  have hD0 : 0 ≤ D := (div_nonneg (by norm_num) terminalVariance_pos.le).trans hD
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : remainderRate ≤ Real.log 2*dimensionScale/8 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h1 := mul_le_mul_of_nonneg_right hr hD0
  have h2 := mul_le_mul_of_nonneg_left (scaled_le_two_localDimension hD)
    (div_nonneg hlog.le (by norm_num : (0:ℝ)≤4))
  have he : Real.log 2*(-(localDimension D : ℝ)/4) ≤ -remainderRate*D := by nlinarith
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.exp_le_exp.mpr he
  unfold remainder
  nlinarith [Real.exp_pos (-remainderRate*D)]

/-- The actual unified remainder tends to zero at large intrinsic dimension. -/
theorem remainder_tendsto_zero : Tendsto remainder atTop (𝓝 0) := by
  have hlin : Tendsto (fun D : ℝ => remainderRate*D) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos remainderRate_pos).2 tendsto_id
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (4 : ℝ)) atTop (𝓝 4)).mul
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin)
  change Tendsto (fun D : ℝ => 4 * Real.exp (-remainderRate * D)) atTop (𝓝 0)
  simpa only [mul_zero, Function.comp_apply, neg_mul] using h

/-- A single actual Visibility threshold is chosen from the proved numerical
exponential-domination theorem, with the fixed absolute variance and budget. -/
def visibilityDimension : ℕ :=
  Classical.choose (exists_dense_size_condition terminalVariance_pos visibilityBudgetConstant_pos)

theorem visibilityDimension_pos : 1 ≤ visibilityDimension :=
  (Classical.choose_spec (exists_dense_size_condition terminalVariance_pos
    visibilityBudgetConstant_pos)).1

theorem visibilityDimension_spec {m : ℕ} (hm : visibilityDimension ≤ m)
    {A0 beta : ℝ} (hA : visibilityBudgetConstant ≤ A0)
    (hbeta : (2 : ℝ)^(-(m : ℝ)/4) ≤ beta) :
    16*(216/terminalVariance)^2*(m : ℝ)^2 ≤ A0^2*beta^2*(2 : ℝ)^m :=
  (Classical.choose_spec (exists_dense_size_condition terminalVariance_pos
    visibilityBudgetConstant_pos)).2 m hm A0 beta hA hbeta

/-- Every source domain requirement holds above one proved absolute real
threshold, with no numerical dimension certificate left to be supplied. -/
theorem exists_parameter_dimension_threshold :
    ∃ D0 : ℝ, 2 ≤ D0 ∧ ∀ D : ℝ, D0 ≤ D →
      18/terminalVariance ≤ D ∧ visibilityDimension ≤ localDimension D ∧
        remainder D ≤ 1/256 := by
  have he : ∀ᶠ D : ℝ in atTop, remainder D < 1/256 :=
    remainder_tendsto_zero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ)<1/256))
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  let D0 := max 2 (max R (18*((visibilityDimension : ℝ)+1)/terminalVariance))
  refine ⟨D0, le_max_left _ _, fun D hD => ?_⟩
  have hbase : 18*((visibilityDimension : ℝ)+1)/terminalVariance ≤ D :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hD)
  have hlarge : 18/terminalVariance ≤ D := by
    apply le_trans ?_ hbase
    apply div_le_div_of_nonneg_right ?_ terminalVariance_pos.le
    nlinarith [(show (0 : ℝ) ≤ visibilityDimension from Nat.cast_nonneg _)]
  refine ⟨hlarge, le_localDimension hbase, (hR D ?_).le⟩
  exact (le_max_left _ _).trans ((le_max_right _ _).trans hD)

/-- The final absolute intrinsic-dimension cutoff. -/
def dimensionThreshold : ℝ := Classical.choose exists_parameter_dimension_threshold

theorem dimensionThreshold_ge_two : 2 ≤ dimensionThreshold :=
  (Classical.choose_spec exists_parameter_dimension_threshold).1

theorem dimensionThreshold_spec {D : ℝ} (hD : dimensionThreshold ≤ D) :
    18/terminalVariance ≤ D ∧ visibilityDimension ≤ localDimension D ∧
      remainder D ≤ 1/256 :=
  (Classical.choose_spec exists_parameter_dimension_threshold).2 D hD

theorem dimension_pos_of_threshold {D : ℝ} (hD : dimensionThreshold ≤ D) : 0 < D := by
  linarith [dimensionThreshold_ge_two]

theorem localDimension_pos_of_threshold {D : ℝ} (hD : dimensionThreshold ≤ D) :
    1 ≤ localDimension D := visibilityDimension_pos.trans (dimensionThreshold_spec hD).2.1

theorem localDimension_le_ambient_of_threshold {d : ℕ} {D : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) : localDimension D ≤ d :=
  localDimension_le_ambient (dimension_pos_of_threshold hD).le hDd

/-- The actual calibrated source accuracy cutoff agrees with FirstQuery's API. -/
def accuracyCutoff : ℝ := 1/16

theorem accuracyCutoff_pos : 0 < accuracyCutoff := by norm_num [accuracyCutoff]
theorem accuracyCutoff_le_firstQuery : accuracyCutoff ≤ 1/16 := le_rfl

/-- The fixed source mass calibration, including its actual remainder. -/
def calibratedMass (D eps : ℝ) : ℝ := 32*(eps^2+remainder D)

theorem calibratedMass_pos (D eps : ℝ) : 0 < calibratedMass D eps := by
  unfold calibratedMass
  nlinarith [remainder_pos D, sq_nonneg eps]

theorem remainder_le_calibratedMass_div (D eps : ℝ) :
    remainder D ≤ calibratedMass D eps/32 := by
  unfold calibratedMass
  nlinarith [sq_nonneg eps]

theorem calibratedMass_le_quarter {D eps : ℝ} (hD : dimensionThreshold ≤ D)
    (heps0 : 0 ≤ eps) (heps : eps ≤ accuracyCutoff) : calibratedMass D eps ≤ 1/4 := by
  have hd := (dimensionThreshold_spec hD).2.2
  have he : eps^2 ≤ (1/16 : ℝ)^2 :=
    (sq_le_sq₀ heps0 (by norm_num : (0 : ℝ)≤1/16)).mpr heps
  unfold calibratedMass
  nlinarith

theorem mass_cutoff_le_calibratedMass {D : ℝ} (hD : dimensionThreshold ≤ D) (eps : ℝ) :
    (2 : ℝ)^(-(localDimension D : ℝ)/4) ≤ calibratedMass D eps := by
  apply (mass_cutoff_le_remainder (dimensionThreshold_spec hD).1).trans
  have h := remainder_le_calibratedMass_div D eps
  have hp := calibratedMass_pos D eps
  linarith

/-- The source score-factor conversion follows from the actual floor loss2. -/
def scoreConstant : ℝ := 36*visibilityBudgetConstant/terminalVariance

theorem scoreConstant_pos : 0 < scoreConstant := by
  have hA := visibilityBudgetConstant_pos
  unfold scoreConstant
  exact div_pos (mul_pos (by norm_num) hA) terminalVariance_pos

theorem score_ratio_le {D : ℝ} (hD : dimensionThreshold ≤ D) :
    2*visibilityBudgetConstant/(localDimension D : ℝ) ≤ scoreConstant/D := by
  have hD0 := dimension_pos_of_threshold hD
  have hmNat := localDimension_pos_of_threshold hD
  have hm : (0 : ℝ) < localDimension D := by
    exact_mod_cast (show 0 < localDimension D by omega)
  have hlower := scaled_le_two_localDimension (dimensionThreshold_spec hD).1
  have hA := visibilityBudgetConstant_pos
  unfold scoreConstant dimensionScale at *
  apply (div_le_div_iff₀ hm hD0).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ terminalVariance_pos).2
  nlinarith

/-- The actual calibrated masses automatically meet the proved Visibility
numerical size condition at the fixed chosen budget. -/
theorem calibrated_visibility_size_condition {D : ℝ} (hD : dimensionThreshold ≤ D) (eps : ℝ) :
    16*(216/terminalVariance)^2*(localDimension D : ℝ)^2 ≤
      visibilityBudgetConstant^2*(calibratedMass D eps)^2*(2 : ℝ)^(localDimension D) :=
  visibilityDimension_spec (dimensionThreshold_spec hD).2.1 le_rfl
    (mass_cutoff_le_calibratedMass hD eps)

end
end DiffusionLower.Dense
