import DiffusionLower.CurrentManuscript.TailPairRisks
import DiffusionLower.CurrentManuscript.TailModerateEvents

/-! The literal quarter-tail pair rules out error 1/10 when J≥100. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

theorem exists_current_tail_moderate_pair {d : ℕ} (hd : 1 ≤ d) {δ R esc : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R) (hR : R ≤ Real.sqrt d)
    (hJ : 100 ≤ Real.log (R/(Real.sqrt δ/4)))
    (hScore : 5/(4*Real.log (R/(Real.sqrt δ/4))) ≤ esc^2) :
    ∃ W : CurrentTailPair d δ esc (1/4) 1,
      (89:ℝ)/400 ≤ W.Q.target.real W.event-W.P.target.real W.event := by
  let J := Real.log (R/(Real.sqrt δ/4))
  let v := J*Real.sqrt δ
  change 100 ≤ J at hJ
  have hR' : R ≤ Real.sqrt ((d:ℝ)/(4*(1/4))) := by simpa using hR
  have hJ' : 1 ≤ J := by linarith
  have hScore0 : 5*(0:ℝ)^2*((1/4)/J) ≤ esc^2 := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] using sq_nonneg esc
  have hScore1 : 5*(1:ℝ)^2*((1/4)/J) ≤ esc^2 := by convert hScore using 1; ring
  let P := currentTailInput hd hδ hδ' haR (by norm_num : (0:ℝ)<1/4) (by norm_num) hR' hJ'
    (show (0:ℝ) ≤ 0 by rfl) (by norm_num) hScore0
  let Q := currentTailInput hd hδ hδ' haR (by norm_num : (0:ℝ)<1/4) (by norm_num) hR' hJ'
    (show (0:ℝ) ≤ 1 by norm_num) (by norm_num) hScore1
  let E := tailHalfspace hd v
  obtain ⟨hBg,hTail⟩ := current_tail_moderate_threshold_bounds hδ haR hJ
  let bg := (scalarObservation (tailCoreLaw (Real.sqrt δ/4) R (Real.sqrt δ/8)) δ).real (Ici v)
  let z := (scalarObservation (tailReciprocalLaw (Real.sqrt δ/4) R) δ).real (Ici v)
  change bg ≤ 1/100 at hBg
  change 9/10 ≤ z at hTail
  let := isProbabilityMeasure_tailReciprocalLaw (a := Real.sqrt δ/4) (by positivity) haR
  let := isProbabilityMeasure_scalarObservation (tailReciprocalLaw (Real.sqrt δ/4) R) δ
  have hz1 : z ≤ 1 := measureReal_le_one
  have hbg0 : 0 ≤ bg := measureReal_nonneg
  have hp : P.target.real E=(3/4)*bg+(1/4)*z := by
    change (smoothed (currentTailPrior hd δ R (1/4) (1+0)) δ).real E=_
    rw [add_zero,currentTailPrior_target_event hd hδ haR (by norm_num) (by norm_num)
      (by norm_num : (1:ℝ) ≤ 1) (by norm_num)]
    ring
  have hq : Q.target.real E=(1/2)*bg+(1/2)*z := by
    change (smoothed (currentTailPrior hd δ R (1/4) (1+1)) δ).real E=_
    rw [currentTailPrior_target_event hd hδ haR (by norm_num) (by norm_num)
      (by norm_num : (1:ℝ) ≤ 1+1) (by norm_num)]
    ring
  have hgap : (89:ℝ)/400 ≤ Q.target.real E-P.target.real E := by rw [hp,hq]; linarith
  have hqSmall : Q.target.real E ≤ 3*(1/4) := by rw [hq]; linarith
  let W : CurrentTailPair d δ esc (1/4) 1 := ⟨P,Q,rfl,
    currentTailInput_allTime hd hδ hδ' haR _ _ _ _ _ _ _,
    currentTailInput_allTime hd hδ hδ' haR _ _ _ _ _ _ _,E,measurableSet_tailHalfspace _ _,hqSmall,by linarith⟩
  exact ⟨W,hgap⟩

theorem necessary_accuracy_moderate_log {d : ℕ} (hd : 1 ≤ d) {δ R esc : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R) (hR : R ≤ Real.sqrt d)
    (hJ : 100 ≤ Real.log (R/(Real.sqrt δ/4)))
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hClass : allTimeScoreClass d d δ esc ⊆ S)
    (hacc : positiveTVOn A μ S ≤ 1/10) :
    esc^2 < 5/(4*Real.log (R/(Real.sqrt δ/4))) := by
  by_contra hn
  obtain ⟨W,hgap⟩ := exists_current_tail_moderate_pair hd hδ hδ' haR hR hJ (le_of_not_gt hn)
  have h1 := SqrtDiffusion.abs_measureReal_sub_le_totalVariationDistance W.P.target (positiveOutput A μ W.P)
    W.event W.event_measurable
  have h2 := SqrtDiffusion.abs_measureReal_sub_le_totalVariationDistance W.Q.target (positiveOutput A μ W.Q)
    W.event W.event_measurable
  have hp := (positive_tv_le_on A μ S ⟨W.P,hClass W.allTimeP⟩).trans hacc
  have hq := (positive_tv_le_on A μ S ⟨W.Q,hClass W.allTimeQ⟩).trans hacc
  have hp' := h1.trans hp
  have hq' := h2.trans hq
  rw [abs_le] at hp' hq'
  have he := congrArg (fun ν : Measure (Euc d) => ν.real W.event) (W.positive_output_eq A μ)
  linarith [hp'.1,hq'.2]

end DiffusionLower.CurrentManuscript
