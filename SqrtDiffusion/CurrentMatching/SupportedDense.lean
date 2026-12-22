import SqrtDiffusion.CurrentMatching.SupportedWindow
import DiffusionLower.CurrentManuscript.DenseQuery
import DiffusionLower.Main.RevisedPaddingWitnesses

/-! Dense proofs restricted to their actual bounded-support witnesses. -/
noncomputable section
open MeasureTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Dense.Revised
set_option maxHeartbeats 1600000

theorem constant_query_hellinger_ball {d : ℕ} {δ esc C : ℝ} (hd : 0 < d) (hD : 1 ≤ (d:ℝ))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω]
    (Alg : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc))
    (hClass : (allTimeBothScoresClass d d δ esc C ∩ {I | RevisedPadding.fitsBall I}) ⊆ S)
    (hTerm : positiveTerminatesOn Alg μ S) (hAcc : positiveSquaredHellingerOn Alg μ S ≤ (1/8)^2) :
    ENNReal.ofReal (1/4) ≤ positiveCountOn Alg μ S := by
  apply constant_query_hellinger_of_sign_inputs hd hD hδ hδ1 Alg μ S _ hTerm hAcc
  intro b
  exact hClass ⟨literalSignInput_allTimeBoth hd hD hδ hδ1 he hC b,
    RevisedPadding.fits_literalSign hd hδ hδ1 b⟩

theorem supported_dense_unit_query_charge {d : ℕ} (hd : 4 ≤ d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hsize : 16*(24*cloudRatio)^2*(d:ℝ)^2 ≤ A₀^2*Real.exp (κ*(d:ℝ)/16))
    (hdecay : 128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ 1)
    {β K A esc eps L : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K)
    (hA : A₀ ≤ A) (he : 0 ≤ esc) (hScore : 17*A*β^2*K/d ≤ esc^2)
    (hL : max 4 currentDenseSpatialConstant ≤ L)
    (hmiss : Real.exp (-recognitionMissRate*d) ≤ 1/2)
    (hhit : 2*Real.exp (-(Cloud.Revised.falseHitRate-κ)*d) ≤ β/16)
    (hEps : eps^2 < β/8)
    {Ω : Type*} [MeasurableSpace Ω]
    (Alg : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d 1 esc))
    (hClass : (allTimeBothScoresClass d d 1 esc L ∩ {I | RevisedPadding.fitsBall I}) ⊆ S)
    (hTerm : positiveTerminatesOn Alg μ S)
    (hAcc : positiveSquaredHellingerOn Alg μ S ≤ eps^2) :
    ENNReal.ofReal (β*K/100) ≤ positiveCountOn Alg μ S := by
  have hdp : 0 < d := by omega
  have hM := cloudCount_pos kappa_pos hD
  let := isProbabilityMeasure_bookLaw hdp (cloudCount κ d)
  let I : Book d (cloudCount κ d) → S := fun B =>
    ⟨currentDenseInput hd hD hdecay B hβ hβ' hβ0 hK hA hScore,
      hClass ⟨currentDenseInput_both hd hD hdecay B hβ hβ' hβ0 hK hA hScore
        ((le_max_right _ _).trans hL),currentDenseInput_fitsBall hd hD hdecay B hβ hβ' hβ0 hK hA hScore⟩⟩
  let J : S := ⟨currentReferenceInput (by omega) he,
    hClass ⟨currentReferenceInput_both (by omega) he ((le_max_left _ _).trans hL),
      currentReferenceInput_fitsBall (by omega) he⟩⟩
  have hI : Measurable (fun p : Book d (cloudCount κ d) × PositiveQuery d =>
      (I p.1).val.positiveOracle p.2) :=
    (measurable_oracle hdp hM hβ.le hβ' K (budget d A β K)).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  let W : Book d (cloudCount κ d) → Set (PositiveQuery d) := fun B =>
    {q | q.val ∈ revealingSet B β K (budget d A β K)}
  have hW : MeasurableSet {p : Book d (cloudCount κ d) × PositiveQuery d | p.2 ∈ W p.1} := by
    dsimp only [W]
    have hm : Measurable (fun p : Book d (cloudCount κ d) × PositiveQuery d => (p.1, p.2.val)) :=
      measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
    have hg : MeasurableSet {p : Book d (cloudCount κ d) × Query d |
        p.2 ∈ revealingSet p.1 β K (budget d A β K)} :=
      measurableSet_joint_revealingSet hdp β K (budget d A β K)
    exact MeasurableSet.preimage (f := fun p : Book d (cloudCount κ d) × PositiveQuery d =>
      (p.1, p.2.val)) hg hm
  have hΓ : MeasurableSet {p : Book d (cloudCount κ d) × Euc d | p.2 ∈ recognition 1 p.1} :=
    Cloud.Revised.measurableSet_joint_word_recognition 1
  have hagree (B : Book d (cloudCount κ d)) (q : PositiveQuery d) (hq : q ∉ W B) :
      (I B).val.positiveOracle q = J.val.positiveOracle q := by
    change oracle B β K (budget d A β K) q.val.1 q.val.2 =
      SquareRoot.Revised.referenceField d q.val.1 q.val.2
    rw [SquareRoot.Revised.referenceField_eq hdp q.property]
    exact oracle_eq_reference_of_not_mem hdp hM B hβ.le hβ'
      (zero_lt_one.trans_le hK) (by unfold budget; positivity [A₀_pos.trans_le hA]) q.property q.val.2 hq
  have hρ (q : PositiveQuery d) : bookLaw d (cloudCount κ d) {B | q ∈ W B} ≤
      ENNReal.ofReal (3/K) :=
    dense_visibility_calibrated hdp hD hsize hβ hβ' hβ0 hK q.property hA q.val.2
  have hu (x : Euc d) : bookLaw d (cloudCount κ d) {B | x ∈ recognition 1 B} ≤
      ENNReal.ofReal (β/16) := by
    have hh := (Cloud.Revised.fixed_output_recognition_exponential hdp 1 κ
      (wordIndex_card_le_exp kappa_pos hD) x).trans hhit
    rw [← ENNReal.ofReal_toReal (measure_ne_top (bookLaw d (cloudCount κ d)) _)]
    exact ENNReal.ofReal_le_ofReal hh
  by_contra hn
  have hcount : positiveCountOn Alg μ S ≤ ENNReal.ofReal (β*K/100) := (lt_of_not_ge hn).le
  have hcap : ENNReal.ofReal (3/K)*Alg.expectedCount J.val.positiveOracle μ +
      ENNReal.ofReal (β/16) ≤ ENNReal.ofReal (β/8) := by
    calc
      _ ≤ ENNReal.ofReal (3/K)*ENNReal.ofReal (β*K/100) + ENNReal.ofReal (β/16) := by
        gcongr
        exact (positive_expectedCount_le_countOn Alg μ S J).trans hcount
      _ = ENNReal.ofReal ((3/K)*(β*K/100)+β/16) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hK0 : K ≠ 0 := ne_of_gt (zero_lt_one.trans_le hK)
        field_simp
        nlinarith)
  obtain ⟨B, hΓB, _, hout⟩ := Alg.exists_small_output_mass J.val.measurable_positiveOracle
    hI hW hΓ hagree hρ hu (hTerm J) (show 0 ≤ β/8 by positivity) hcap
  let := isProbabilityMeasure_prior hdp hM B hβ.le (show β ≤ 1 by linarith)
  let := isProbabilityMeasure_smoothed (prior B β) 1
  have hmass : β/2 ≤ (I B).val.target.real (recognition 1 B) := by
    have h := dense_terminal_mass_sharp hdp hM B hβ.le (by linarith)
    have hp : 0 ≤ β*(1-Real.exp (-recognitionMissRate*d)) := by nlinarith [Real.exp_pos (-recognitionMissRate*d)]
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
    rw [ENNReal.toReal_ofReal hp] at hh
    change β/2 ≤ (smoothed (prior B β) 1).real (recognition 1 B)
    exact (show β/2 ≤ β*(1-Real.exp (-recognitionMissRate*d)) by nlinarith).trans hh
  change (positiveOutput Alg μ (I B).val).real (recognition 1 B) ≤ β/8 at hout
  have hgap := (Dense.RevisedCalibration.half_eighth_root_gap hβ.le hmass hout).trans
    (ConditionalHellinger.event_root_gap_le (I B).val.target (positiveOutput Alg μ (I B).val) hΓB)
  have hsmall := hgap.trans ((positive_squaredHellinger_le_on Alg μ S (I B)).trans hAcc)
  exact (not_le_of_gt hEps) hsmall

end DiffusionLower.CurrentManuscript
