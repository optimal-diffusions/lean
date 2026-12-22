import DiffusionLower.Revision20261203.PreprocessingLabeledCalibratedBounds
import DiffusionLower.Revision20261203.PreprocessingLabeledPhysicalEndpoint

/-! Plug the simultaneous absolute parameters into the actual
retained-family input theorem; no rescaled or nominal target replaces
the original model's prior or score field. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ContDiff

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2400000

open Dense.Revised (κ kappa_pos cloudCount A₀)

abbrev CalibratedLabel (m : ℕ) := Fin (labeledPublicSize m)
def calibratedModerateK (m : ℕ) (u esc : ℝ) : ℝ :=
  labeledModerateK m A₀ (labeledModerateMass u) esc
def calibratedModerateE (m : ℕ) (u esc : ℝ) : ℝ :=
  Dense.Revised.budget m A₀ (labeledModerateMass u) (calibratedModerateK m u esc)

def calibratedModerateBooks (m : ℕ) (u : ℝ) :
    Measure (CalibratedLabel m → Dense.Revised.Book m (cloudCount κ m)) :=
  Measure.pi (fun _ : CalibratedLabel m =>
    retainedBookLaw (Dense.Revised.bookLaw m (cloudCount κ m))
      (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT (labeledModerateMass u) labeledAbsB))

theorem calibratedModerateBooks_probability {m r : ℕ} {u esc : ℝ}
    (H : LabeledModerateFiniteBounds m r u esc) :
    IsProbabilityMeasure (calibratedModerateBooks m u) := by
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw H.positiveM (cloudCount κ m)
  let _ := retainedBookLaw_probability (Dense.Revised.bookLaw m (cloudCount κ m))
    (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT (labeledModerateMass u) labeledAbsB)
    (ne_of_gt (lt_of_lt_of_le (by norm_num) H.retained)) (measure_ne_top _ _)
  exact Measure.pi.instIsProbabilityMeasure _

structure CalibratedLabeledCenterGeometry (m r : ℕ) (c : CalibratedLabel m → Euc r) : Prop where
  norm : ∀ i, ‖c i‖=sqrt r/2
  diameter : ∀ i j, ‖c i-c j‖≤sqrt r
  separation : ∀ j i, i≠j → (r:ℝ)/4≤‖c i-c j‖^2

theorem calibratedLabeledCenterGeometry_exists {m r : ℕ} {u esc : ℝ}
    (H : LabeledModerateFiniteBounds m r u esc) :
    ∃ c : CalibratedLabel m → Euc r, CalibratedLabeledCenterGeometry m r c := by
  obtain ⟨c,_,hn,hd,hs⟩ := labeled_half_cube_centers H.positiveR H.packing
  exact ⟨c,hn,hd,fun j i hij => hs i j hij⟩

theorem labeled_calibrated_admissible_retained_experiment {m r : ℕ} {u esc δ : ℝ}
    (H : LabeledModerateFiniteBounds m r u esc)
    (c : CalibratedLabel m → Euc r) (hC : CalibratedLabeledCenterGeometry m r c)
    (hδ : 0<δ) (hδ1 : δ≤1) (hK : 1≤calibratedModerateK m u esc) :
    ∀ᵐ books ∂calibratedModerateBooks m u, ∃ W : Input (r+m) (r+m) δ esc,
      W.prior=Cloud.dilate (sqrt δ) (ambientLabeledDensePrior c books (labeledModerateMass u)) ∧
      W.field=Cloud.dilateField (sqrt δ) (fixedGateDenseRawField c books labeledAbsT (labeledModerateMass u)
        (calibratedModerateK m u esc) (calibratedModerateE m u esc)) ∧
      IsSmoothField (r+m) W.field := by
  let β := labeledModerateMass u
  let K := calibratedModerateK m u esc
  let E := calibratedModerateE m u esc
  have hK0 : 0<K := zero_lt_one.trans_le hK
  have hE : 0<E := by
    unfold E calibratedModerateE
    exact Dense.budget_pos H.positiveM Dense.Revised.A₀_pos H.positiveMass hK0
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.1 H.positiveL
  have h := retained_iid_actual_labeled_input c H.positiveM H.positiveClouds hδ hδ1 H.positiveMass
    H.massCap labeledAbsT_pos (by positivity [H.positiveR] : (0:ℝ)<(r:ℝ)/4) hK0 hE
    (fun j => (hC.norm j).le) hC.diameter hC.separation
    (by simpa only [Fintype.card_fin] using H.gate) H.retained
    (by
      rw [Fintype.card_fin]
      exact labeledModerate_early_late_risk H.positiveM labeledAbsT_pos Dense.Revised.A₀_pos
        H.positiveMass H.early H.late)
  change ∀ᵐ books ∂calibratedModerateBooks m u, _ at h
  filter_upwards [h] with books ⟨W,hP,hF⟩
  refine ⟨W,hP,hF,?_⟩
  rw [hF]
  exact Cloud.Revised.smooth_dilate hδ _
    (fixedGateDenseRawField_smooth H.positiveM H.positiveClouds c books labeledAbsT_pos
      H.positiveMass.le H.massCap K E)

theorem calibratedModerateK_rate_parameter {m : ℕ} {u esc : ℝ} (hu : 0<u) :
    labeledModerateMass u*calibratedModerateK m u esc/576 =
      (m:ℝ)*esc^2/(147456*A₀*u) := by
  unfold labeledModerateMass calibratedModerateK labeledModerateK
  rw [labeledModerateMass]
  field_simp [hu.ne',Dense.Revised.A₀_pos.ne']
  ring

theorem calibratedModerateK_small_signal_bound {m : ℕ} {u esc : ℝ}
    (hu : 0<u) (hu1 : u≤1/64) (hK : calibratedModerateK m u esc<1) :
    (m:ℝ)*esc^2/u≤128*A₀ := by
  have hβ : 0<labeledModerateMass u := by unfold labeledModerateMass; positivity
  have hD : 0<8*A₀*(labeledModerateMass u)^2 := by positivity [Dense.Revised.A₀_pos]
  have h := (div_lt_iff₀ hD).1 hK
  rw [one_mul,labeledModerateMass] at h
  apply (div_le_iff₀ hu).2
  have H := mul_le_mul_of_nonneg_right hu1 (mul_nonneg Dense.Revised.A₀_pos.le hu.le)
  nlinarith only [h,H]

end
end DiffusionLower.Revision20261203
