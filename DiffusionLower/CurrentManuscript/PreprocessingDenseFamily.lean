import DiffusionLower.CurrentManuscript.PreprocessingTargetMass
import DiffusionLower.CurrentManuscript.PreprocessingSpatial
import DiffusionLower.CurrentManuscript.PreprocessingDenseExposure

/-! The uncalibrated current preprocessing dense family: arbitrary admissible beta and K. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised

def currentPreprocessingBooks (m : ℕ) (β : ℝ) :
    Measure (CalibratedLabel m → Book m (cloudCount κ m)) :=
  Measure.pi (fun _ : CalibratedLabel m => retainedBookLaw (bookLaw m (cloudCount κ m))
    (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB))

theorem current_preprocessing_dense_family :
    ∃ m₀ : ℕ, 128≤m₀ ∧ ∀ m≥m₀, ∀ r : ℕ, m≤r → r≤m+1 →
      ∃ c : CalibratedLabel m → Euc r, CalibratedLabeledCenterGeometry m r c ∧
      ∀ (β K : ℝ), (2:ℝ)^(-(cloudCount κ m:ℝ)/4)≤β → β≤1/2 → 1≤K →
      let E := budget m A₀ β K
      let P := currentPreprocessingBooks m β
      let ω := exp (-currentPreprocessingTailRate*m)
      IsProbabilityMeasure P ∧
      (∀ᵐ books ∂P,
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
            (smoothed (ambientLabeledDensePrior c books β) 1).real (denseUnseenTest c books (Finset.univ \ seen))) ∧
      ∀ (seen : Finset (CalibratedLabel m)) (y : Euc (r+m)),
        P {books | y∈denseUnseenTest c books (Finset.univ \ seen)}≤ENNReal.ofReal ω := by
  obtain ⟨m₀,hm₀,hDim⟩ := current_preprocessing_dimension_threshold
  refine ⟨m₀,hm₀,?_⟩
  intro m hm r hMr hRm
  obtain ⟨H,hσ,hD,hsize,hdecay,hTail⟩ := hDim m hm r hMr hRm
  have hm128 := hm₀.trans hm
  have hm4 : 4≤m := by omega
  have hmpos : 0<m := by omega
  have hm1 : 1≤m := by omega
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.mp H.positiveL
  obtain ⟨c,hC⟩ := calibratedLabeledCenterGeometry_exists H
  refine ⟨c,hC,?_⟩
  intro β K hβ0 hβ' hK E P ω
  have hβ : 0<β := (by positivity : (0:ℝ)<(2:ℝ)^(-(cloudCount κ m:ℝ)/4)).trans_le hβ0
  have hK0 : 0<K := zero_lt_one.trans_le hK
  have hE : 0<E := Dense.budget_pos hmpos A₀_pos hβ hK0
  have hM : 1≤cloudCount κ m := cloudCount_pos kappa_pos hD
  let τ := retainedBookLaw (bookLaw m (cloudCount κ m))
    (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB)
  let _ := isProbabilityMeasure_bookLaw hmpos (cloudCount κ m)
  have hMass := labeled_calibrated_private_book_retention hmpos hD hβ (by linarith : β≤1) hTail
  let _ := retainedBookLaw_probability (bookLaw m (cloudCount κ m))
    (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB)
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hMass)) (measure_ne_top _ _)
  let _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hExp := current_preprocessing_exponential_bounds hm1 hMr hRm H hσ
  change _≤ω ∧ _≤ω ∧ ω≤1 at hExp
  have hMeas : MeasurableSet (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB) :=
    measurableSet_le (denseBookHighEnergy_measurable hmpos hβ.le (by linarith : β≤1) labeledAbsT_pos) measurable_const
  have hOn : ∀ᵐ B ∂τ, B∈denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB :=
    retainedBookLaw_on_event _ hMeas
  have hAll : ∀ᵐ books ∂P, ∀ i : CalibratedLabel m,
      denseBookHighEnergy labeledAbsT β (books i)≤ENNReal.ofReal (β^2*exp (-labeledAbsB*m/4)) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : CalibratedLabel m => τ) (i := i)).eventually hOn
  refine ⟨inferInstance,?_,?_⟩
  · filter_upwards [hAll] with books hKeep
    let _ : IsProbabilityMeasure (ambientLabeledDensePrior c books β) := ambientLabeledPrior_probability c
      (fun i => prior (books i) β) (fun i => isProbabilityMeasure_prior hmpos hM (books i) hβ.le (by linarith))
    have hNorm := actual_labeled_dense_full_radius c books hmpos hM hβ.le (by linarith) (fun j => (hC.norm j).le)
    refine ⟨hNorm,exactScore_joint_smooth_of_bounded_prior _ hNorm,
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
  · intro seen y
    exact (iid_retained_denseUnseenTest_blind c (Finset.univ \ seen) hmpos H.card hMass y).trans
      (ENNReal.ofReal_le_ofReal hExp.2.1)

end DiffusionLower.CurrentManuscript
