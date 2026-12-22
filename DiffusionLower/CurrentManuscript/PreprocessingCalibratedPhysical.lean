import DiffusionLower.CurrentManuscript.PreprocessingCalibratedInputs
import DiffusionLower.CurrentManuscript.Dilation

/-! Physical current preprocessing witnesses with exact normalized error and both spatial moduli. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised

theorem current_labeled_calibrated_physical_inputs {m r : ℕ} {u esc δ : ℝ}
    (H : LabeledModerateFiniteBounds m r u (esc/8))
    (hm4 : 4≤m) (hr : 128≤r) (hD : 8*Real.log 2≤κ*(m:ℝ))
    (hdecay : 128*(m:ℝ)^2*(2:ℝ)^(-3*(m:ℝ)/16)≤1)
    (hβ0 : (2:ℝ)^(-(cloudCount κ m:ℝ)/4)≤labeledModerateMass u)
    (hK : 1≤calibratedModerateK m u (esc/8)) (hδ : 0<δ) (hδ' : δ≤1)
    (c : CalibratedLabel m → Euc r) (hC : CalibratedLabeledCenterGeometry m r c) :
    ∀ᵐ books ∂calibratedModerateBooks m u, ∃ W : Input (r+m) ((r+m:ℕ):ℝ) δ esc,
      W.prior=Cloud.dilate (Real.sqrt δ) (ambientLabeledDensePrior c books (labeledModerateMass u)) ∧
      W.field=Cloud.dilateField (Real.sqrt δ) (fixedGateDenseRawField c books labeledAbsT (labeledModerateMass u)
        (calibratedModerateK m u (esc/8)) (calibratedModerateE m u (esc/8))) ∧
      W∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc labeledBothScoreC ∧
      IsSmoothField (r+m) (exactScore W.prior) := by
  filter_upwards [current_labeled_calibrated_inputs H hm4 hr hD hdecay hβ0 hK c hC] with
    books ⟨U,hP,hF,hClass,_hS,_hTrue⟩
  let hd : 1≤r+m := by omega
  let W := unitDilationInput hd hδ hδ' U
  have hWP : W.prior=Cloud.dilate (Real.sqrt δ) (ambientLabeledDensePrior c books (labeledModerateMass u)) := by
    change Cloud.dilate (Real.sqrt δ) U.prior=_
    rw [hP]
  refine ⟨W,hWP,?_,unitDilationInput_allTimeBoth hd hδ hδ' U hClass,?_⟩
  · change Cloud.dilateField (Real.sqrt δ) U.field=_
    rw [hF]
  · apply exactScore_joint_smooth_of_bounded_prior W.prior (R := Real.sqrt δ*Real.sqrt ((r+m:ℕ):ℝ))
    rw [hWP]
    let f : Euc (r+m) → Euc (r+m) := fun x => Real.sqrt δ • x
    have hf : Measurable f := by fun_prop
    change ∀ᵐ x ∂(ambientLabeledDensePrior c books (labeledModerateMass u)).map f,
      ‖x‖≤Real.sqrt δ*Real.sqrt ((r+m:ℕ):ℝ)
    rw [ae_map_iff hf.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
    filter_upwards [actual_labeled_dense_full_radius c books H.positiveM H.positiveClouds
      H.positiveMass.le (H.massCap.trans (by norm_num)) (fun j => (hC.norm j).le)] with x hx
    change ‖Real.sqrt δ • x‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)

end DiffusionLower.CurrentManuscript
