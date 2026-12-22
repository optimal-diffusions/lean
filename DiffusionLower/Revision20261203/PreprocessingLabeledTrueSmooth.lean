import DiffusionLower.Revision20261203.PreprocessingLabeledCalibratedBoth
import DiffusionLower.Revision20261203.PreprocessingExactCompactSmooth

/-! The actual labeled family can be chosen with both scores jointly
smooth in variance and position, in addition to the quantitative
shared spatial modulus. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 950000
variable {m r : ℕ}

theorem actual_labeled_calibrated_both_scores_jointly_smooth {u esc δ : ℝ}
    (H : LabeledModerateFiniteBounds m r u esc)
    (c : CalibratedLabel m → Euc r) (hC : CalibratedLabeledCenterGeometry m r c)
    (hδ : 0<δ) (hδ1 : δ≤1) (hK : 1≤calibratedModerateK m u esc) :
    ∀ᵐ books ∂calibratedModerateBooks m u, ∃ W : Input (r+m) (r+m) δ esc,
      W.prior=Cloud.dilate (sqrt δ) (ambientLabeledDensePrior c books (labeledModerateMass u)) ∧
      W.field=Cloud.dilateField (sqrt δ)
        (fixedGateDenseRawField c books labeledAbsT (labeledModerateMass u)
          (calibratedModerateK m u esc) (calibratedModerateE m u esc)) ∧
      W∈revisedBothScoresClass (r+m) (r+m) δ esc labeledBothScoreC ∧
      IsSmoothField (r+m) (exactScore W.prior) := by
  filter_upwards [actual_labeled_calibrated_both_scores_regular H c hC hδ hδ1 hK] with b ⟨W,hP,hF,hClass⟩
  refine ⟨W,hP,hF,hClass,?_⟩
  refine exactScore_joint_smooth_of_bounded_prior W.prior (R:=sqrt δ*sqrt ((r+m:ℕ):ℝ)) ?_
  rw [hP]
  let f : Euc (r+m) → Euc (r+m) := fun x => sqrt δ • x
  have hf : Measurable f := by fun_prop
  change ∀ᵐ x ∂(ambientLabeledDensePrior c b (labeledModerateMass u)).map f,
    ‖x‖≤sqrt δ*sqrt ((r+m:ℕ):ℝ)
  rw [ae_map_iff hf.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
  have hb := actual_labeled_dense_full_radius c b H.positiveM H.positiveClouds H.positiveMass.le
    (H.massCap.trans (by norm_num)) (fun j => (hC.norm j).le)
  refine hb.mono (fun x hx => ?_)
  change ‖sqrt δ • x‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hx (sqrt_nonneg _)

end
end DiffusionLower.Revision20261203
