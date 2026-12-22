import DiffusionLower.CurrentManuscript.PreprocessingProposition

/-! Universal properties of every retained instance, including those in a probability-zero fiber. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised

theorem current_preprocessing_retained_instance {m r : ℕ}
    (hm128 : 128≤m) (hMr : m≤r) (hRm : r≤m+1)
    (H : LabeledModerateFiniteBounds m r (1/64) (exp (-labeledAbsRate*(r+m:ℕ))))
    (hσ : exp (-labeledAbsRate*(r+m:ℕ))≤1/64) (hD : 8*log 2≤κ*(m:ℝ))
    (hdecay : 128*(m:ℝ)^2*(2:ℝ)^(-3*(m:ℝ)/16)≤1)
    (c : CalibratedLabel m → Euc r) (hC : CalibratedLabeledCenterGeometry m r c)
    {β K : ℝ} (hβ0 : (2:ℝ)^(-(cloudCount κ m:ℝ)/4)≤β) (hβ' : β≤1/2) (hK : 1≤K)
    (books : CalibratedLabel m → Book m (cloudCount κ m))
    (hKeep : ∀ i, denseBookHighEnergy labeledAbsT β (books i)≤ENNReal.ofReal (β^2*exp (-labeledAbsB*m/4))) :
    let E := budget m A₀ β K
    let ω := exp (-currentPreprocessingTailRate*m)
    (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂ambientLabeledDensePrior c books β)≤((r+m:ℕ):ℝ≥0∞) ∧
    (∀ᵐ y ∂ambientLabeledDensePrior c books β, ‖y‖≤sqrt ((r+m:ℕ):ℝ)) ∧
    IsSmoothField (r+m) (exactScore (ambientLabeledDensePrior c books β)) ∧
    IsSmoothField (r+m) (fixedGateDenseRawField c books labeledAbsT β K E) ∧
    AllTimePairedLipschitz (r+m) 1 labeledBothScoreC (exactScore (ambientLabeledDensePrior c books β))
      (fixedGateDenseRawField c books labeledAbsT β K E) ∧
    (∀ t, 0<t → ENNReal.ofReal t*(∫⁻ y, ENNReal.ofReal
      (‖fixedGateDenseRawField c books labeledAbsT β K E t y-exactScore (ambientLabeledDensePrior c books β) t y‖^2)
      ∂smoothed (ambientLabeledDensePrior c books β) t)≤ENNReal.ofReal (2*(17*E)+ω)) ∧
    ∀ seen : Finset (CalibratedLabel m),
      β*(1-ω)*(1-(seen.card:ℝ)/labeledPublicSize m)≤
        (smoothed (ambientLabeledDensePrior c books β) 1).real (denseUnseenTest c books (Finset.univ \ seen)) := by
  intro E ω
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.mp H.positiveL
  have hmpos : 0<m := by omega
  have hm4 : 4≤m := by omega
  have hm1 : 1≤m := by omega
  have hM : 1≤cloudCount κ m := cloudCount_pos kappa_pos hD
  have hβ : 0<β := (by positivity : (0:ℝ)<(2:ℝ)^(-(cloudCount κ m:ℝ)/4)).trans_le hβ0
  have hK0 : 0<K := zero_lt_one.trans_le hK
  have hE : 0<E := Dense.budget_pos hmpos A₀_pos hβ hK0
  have hExp := current_preprocessing_exponential_bounds hm1 hMr hRm H hσ
  change _≤ω ∧ _≤ω ∧ ω≤1 at hExp
  let _ : IsProbabilityMeasure (ambientLabeledDensePrior c books β) := ambientLabeledPrior_probability c
    (fun i => prior (books i) β) (fun i => isProbabilityMeasure_prior hmpos hM (books i) hβ.le (by linarith))
  have hNorm := actual_labeled_dense_full_radius c books hmpos hM hβ.le (by linarith) (fun j => (hC.norm j).le)
  have hMoment : (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂ambientLabeledDensePrior c books β)≤((r+m:ℕ):ℝ≥0∞) := by
    have hsq : ∀ᵐ y ∂ambientLabeledDensePrior c books β, ‖y‖^2≤((r+m:ℕ):ℝ) := by
      filter_upwards [hNorm] with y hy
      simpa only [Real.sq_sqrt (Nat.cast_nonneg (r+m))] using
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hy
    calc
      _ ≤ ∫⁻ _ : Euc (r+m), ENNReal.ofReal ((r+m:ℕ):ℝ) ∂ambientLabeledDensePrior c books β :=
        lintegral_mono_ae (hsq.mono fun _ h => ENNReal.ofReal_le_ofReal h)
      _ = _ := by
        simp only [lintegral_const,measure_univ,mul_one]
        simpa only [Nat.cast_add] using (ENNReal.ofReal_natCast (r+m))
  refine ⟨hMoment,hNorm,exactScore_joint_smooth_of_bounded_prior _ hNorm,
    fixedGateDenseRawField_smooth hmpos hM c books labeledAbsT_pos hβ.le hβ' K E,
    current_labeled_allTime_paired hmpos hM books c hβ.le hβ' hK0 labeledAbsT_ge_one
      (fun j => (hC.norm j).le) hC.diameter,?_,?_⟩
  · intro t ht
    have hLocal (i : CalibratedLabel m) (s : ℝ) (hs : 0<s) :=
      current_preprocessing_dense_local_energy hm4 hD hdecay (books i) hβ hβ' hβ0 hK le_rfl hs
    have ha : (32:ℝ)≤(r:ℝ)/4 := by
      have hr : (128:ℝ)≤r := by exact_mod_cast (hm128.trans hMr)
      linarith
    have hRisk := current_labeled_uniform_remainder hMr hRm hβ.le hβ' hE.le H hσ
    have hrem : exp (-labeledAbsRate*m)≤ω := by
      apply exp_le_exp.mpr
      dsimp [currentPreprocessingTailRate]
      nlinarith [labeledAbsRate_pos]
    have heq (y : Euc (r+m)) : fixedGateDenseRawField c books labeledAbsT β K E t y=
        actualLabeledDenseField books c labeledAbsT β K E concreteLabeledSpatialGate (concreteLabeledTimeGate labeledAbsT) t y :=
      actualLabeledDenseBorel_eq_at hmpos books c labeledAbsT β K E concreteLabeledSpatialGate
        (concreteLabeledTimeGate labeledAbsT) ht y
    simp_rw [heq]
    apply (current_labeled_all_variance_score_bound hmpos hM books c hβ.le hβ' hK0 hE labeledAbsT_ge_one ha
      (sqrt_nonneg r) (by positivity) (fun j => (hC.norm j).le) hC.diameter hC.separation
      (by simpa only [Fintype.card_fin] using H.gate) concreteLabeledSpatialGate (concreteLabeledTimeGate labeledAbsT)
      concreteLabeledSpatialGate_smooth.continuous.measurable (concreteLabeledTimeGate_smooth labeledAbsT).continuous.measurable
      (fun _ => concreteLabeledSpatialGate_zero) (fun _ => concreteLabeledSpatialGate_one) concreteLabeledSpatialGate_unit
      (concreteLabeledTimeGate_unit labeledAbsT) (fun _ => concreteLabeledTimeGate_one labeledAbsT_pos)
      (fun _ => concreteLabeledTimeGate_zero labeledAbsT_pos) ENNReal.ofReal_ne_top hKeep hLocal ht).trans
    apply (show _≤ENNReal.ofReal (34*E+exp (-labeledAbsRate*m)) by simpa only [Fintype.card_fin] using hRisk).trans
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro seen
    have hω' : (Fintype.card (CalibratedLabel m):ℝ)*exp (-((r:ℝ)/4)/32)+exp (-(m:ℝ)/20)≤ω := by
      simpa only [Fintype.card_fin] using hExp.1
    simpa only [Fintype.card_fin] using current_dense_labeled_unseen_mass c books seen hmpos hM
      (div_pos (by exact_mod_cast H.positiveR : (0:ℝ)<r) (by norm_num)) hβ.le
      (by linarith : β≤1) hC.separation hω' hExp.2.2

end DiffusionLower.CurrentManuscript
