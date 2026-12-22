import DiffusionLower.CurrentManuscript.TailEstimatorPair

/-! Tail witnesses with both true and estimated spatial bounds for a shortened logarithmic span. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

def currentTailPairedPair {d : ℕ} (hd : 1 ≤ d) {δ R β h esc : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2)
    (hβsmall : β ≤ Real.exp (-64)) (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4)))
    (hJd : Real.log (R/(Real.sqrt δ/4)) ≤ d) :
    {W : CurrentTailPair d δ esc β h //
      W.P ∈ allTimeBothScoresClass d d δ esc 258 ∧ W.Q ∈ allTimeBothScoresClass d d δ esc 258} := by
  let v := 8*Real.sqrt δ*Real.log (1/β)
  have hScore0 : 5*(0:ℝ)^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2 := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] using sq_nonneg esc
  let P := currentTailInput hd hδ hδ' haR hβ hβ' hR hJ (show (0:ℝ) ≤ 0 by rfl) (by norm_num) hScore0
  let Q := currentTailInput hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore
  have hb := current_tail_small_threshold_bounds hδ haR hβ hβsmall hspan
  have hg := current_tail_event_gap hd hδ haR hβ hβ' hh hh' hb.1 hb.2
  let W : CurrentTailPair d δ esc β h := ⟨P,Q,rfl,
    currentTailInput_allTime hd hδ hδ' haR hβ hβ' hR hJ (show (0:ℝ) ≤ 0 by rfl) (by norm_num) hScore0,
    currentTailInput_allTime hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore,tailHalfspace hd v,
    measurableSet_tailHalfspace hd v,hg.1,by
      simpa only [P,Q,currentTailInput,Input.target,add_zero] using hg.2⟩
  exact ⟨W,currentTailInput_both hd hδ hδ' haR hβ hβ' hR hJ
    (show (0:ℝ) ≤ 0 by rfl) (by norm_num) hScore0 hspan hJd,
    currentTailInput_both hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore hspan hJd⟩

theorem necessary_accuracy_paired_hellinger_of_tail {d : ℕ} (hd : 1 ≤ d) {δ R β h esc ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hβsmall : β ≤ Real.exp (-64)) (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4)))
    (hJd : Real.log (R/(Real.sqrt δ/4)) ≤ d) (hε : 0 ≤ ε) (hseparate : 3072*ε^2 < h^2*β)
    (S : Set (Input d d δ esc)) (hClass : allTimeBothScoresClass d d δ esc 258 ⊆ S)
    (hG : PairHellingerGuarantee S ε) :
    esc^2 < 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) := by
  by_contra hn
  let V := currentTailPairedPair hd hδ hδ' haR hβ hβ' hR hJ hh hh' (le_of_not_gt hn) hβsmall hspan hJd
  let W := V.val
  have hmem := V.property
  have hc := PairHellingerGuarantee.tail_relation S hG W hβ hh hε (hClass hmem.1) (hClass hmem.2)
  exact (not_le_of_gt hseparate) hc

end DiffusionLower.CurrentManuscript
