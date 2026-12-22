import DiffusionLower.CurrentManuscript.PreprocessingSpatial
import DiffusionLower.Revision20261203.PreprocessingLabeledTrueSmooth

/-! Current all-time hard inputs for the calibrated retained labeled experiment. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised
set_option maxHeartbeats 2400000

theorem current_labeled_calibrated_inputs {m r : ℕ} {u esc : ℝ}
    (H : LabeledModerateFiniteBounds m r u (esc/8))
    (hm4 : 4≤m) (hr : 128≤r) (hD : 8*Real.log 2≤κ*(m:ℝ))
    (hdecay : 128*(m:ℝ)^2*(2:ℝ)^(-3*(m:ℝ)/16)≤1)
    (hβ0 : (2:ℝ)^(-(cloudCount κ m:ℝ)/4)≤labeledModerateMass u)
    (hK : 1≤calibratedModerateK m u (esc/8))
    (c : CalibratedLabel m → Euc r) (hC : CalibratedLabeledCenterGeometry m r c) :
    ∀ᵐ books ∂calibratedModerateBooks m u, ∃ W : Input (r+m) ((r+m:ℕ):ℝ) 1 esc,
      W.prior=ambientLabeledDensePrior c books (labeledModerateMass u) ∧
      W.field=fixedGateDenseRawField c books labeledAbsT (labeledModerateMass u)
        (calibratedModerateK m u (esc/8)) (calibratedModerateE m u (esc/8)) ∧
      W∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) 1 esc labeledBothScoreC ∧
      IsSmoothField (r+m) W.field ∧ IsSmoothField (r+m) (exactScore W.prior) := by
  let β := labeledModerateMass u
  let K := calibratedModerateK m u (esc/8)
  let E := calibratedModerateE m u (esc/8)
  let Z := ENNReal.ofReal (β^2*Real.exp (-labeledAbsB*m/4))
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.mp H.positiveL
  let τ := retainedBookLaw (bookLaw m (cloudCount κ m))
    (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB)
  let _ := isProbabilityMeasure_bookLaw H.positiveM (cloudCount κ m)
  let _ := retainedBookLaw_probability (bookLaw m (cloudCount κ m))
    (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB)
    (ne_of_gt (lt_of_lt_of_le (by norm_num) H.retained)) (measure_ne_top _ _)
  have hRetain : MeasurableSet (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB) :=
    measurableSet_le (denseBookHighEnergy_measurable H.positiveM H.positiveMass.le
      (H.massCap.trans (by norm_num)) labeledAbsT_pos) measurable_const
  have hOn : ∀ᵐ B ∂τ, B∈denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB :=
    retainedBookLaw_on_event _ hRetain
  have hAll : ∀ᵐ books ∂calibratedModerateBooks m u, ∀ i : CalibratedLabel m,
      denseBookHighEnergy labeledAbsT β (books i)≤Z := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : CalibratedLabel m => τ) (i := i)).eventually hOn
  filter_upwards [hAll] with books hKeep
  have hK0 : 0<K := zero_lt_one.trans_le hK
  have hE : 0<E := by
    dsimp [E,calibratedModerateE]
    exact Dense.budget_pos H.positiveM A₀_pos H.positiveMass hK0
  have hOld := labeledModerate_early_late_risk H.positiveM labeledAbsT_pos A₀_pos H.positiveMass H.early H.late
  change max (labeledEarlyUniformError m (labeledPublicSize m) ((r:ℝ)/4) (Real.sqrt r) labeledAbsT E)
    (2*(ENNReal.ofReal ((Real.sqrt r)^2/(2*labeledAbsT))*Z+2*Z))≤ENNReal.ofReal ((esc/8)^2) at hOld
  let X := labeledEarlyUniformError m (labeledPublicSize m) ((r:ℝ)/4) (Real.sqrt r) labeledAbsT E
  let Y := 2*(ENNReal.ofReal ((Real.sqrt r)^2/(2*labeledAbsT))*Z+2*Z)
  have hRisk : max (9*X) Y≤ENNReal.ofReal (esc^2) := by
    have hh : max (9*X) Y≤9*max X Y := max_le (mul_le_mul' le_rfl (le_max_left _ _))
      ((le_mul_of_one_le_left bot_le (by norm_num : (1:ℝ≥0∞)≤9)).trans
        (mul_le_mul' (le_rfl : (9:ℝ≥0∞)≤9) (le_max_right X Y)))
    apply hh.trans ((mul_le_mul' (le_rfl : (9:ℝ≥0∞)≤9) hOld).trans _)
    rw [show (9:ℝ≥0∞)=ENNReal.ofReal 9 by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg esc])
  have hLocal (i : CalibratedLabel m) (t : ℝ) (ht : 0<t) : ENNReal.ofReal t*
      (∫⁻ x, ENNReal.ofReal (‖oracle (books i) β K E t x-exactScore (prior (books i) β) t x‖^2)
      ∂smoothed (prior (books i) β) t)≤ENNReal.ofReal (17*E) :=
    current_preprocessing_dense_local_energy hm4 hD hdecay (books i) H.positiveMass H.massCap hβ0 hK le_rfl ht
  have ha : (32:ℝ)≤(r:ℝ)/4 := by
    have hrR : (128:ℝ)≤r := by exact_mod_cast hr
    linarith
  have hRisk' : max (9*labeledEarlyUniformError m (Fintype.card (CalibratedLabel m)) ((r:ℝ)/4)
      (Real.sqrt r) labeledAbsT E) Y≤ENNReal.ofReal (esc^2) := by simpa only [Fintype.card_fin] using hRisk
  let W := current_labeled_unit_input c books H.positiveM H.positiveClouds H.positiveMass.le H.massCap
    labeledAbsT_ge_one ha hK0 hE (fun j => (hC.norm j).le) hC.diameter hC.separation
    (by simpa only [Fintype.card_fin] using H.gate) ENNReal.ofReal_ne_top hKeep hLocal hRisk'
  have hTime : AllTimeScoreError W := current_labeled_raw_score_risk c books H.positiveM H.positiveClouds
    H.positiveMass.le H.massCap labeledAbsT_ge_one ha hK0 hE (fun j => (hC.norm j).le) hC.diameter hC.separation
    (by simpa only [Fintype.card_fin] using H.gate) ENNReal.ofReal_ne_top hKeep hLocal hRisk'
  refine ⟨W,rfl,rfl,⟨hTime,?_⟩,?_,?_⟩
  · exact current_labeled_allTime_paired H.positiveM H.positiveClouds books c H.positiveMass.le H.massCap hK0
      labeledAbsT_ge_one (fun j => (hC.norm j).le) hC.diameter
  · exact fixedGateDenseRawField_smooth H.positiveM H.positiveClouds c books labeledAbsT_pos
      H.positiveMass.le H.massCap K E
  · exact exactScore_joint_smooth_of_bounded_prior W.prior (actual_labeled_dense_full_radius c books H.positiveM
      H.positiveClouds H.positiveMass.le (H.massCap.trans (by norm_num)) (fun j => (hC.norm j).le))

end DiffusionLower.CurrentManuscript
