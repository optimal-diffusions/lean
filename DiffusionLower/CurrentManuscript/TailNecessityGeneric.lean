import DiffusionLower.CurrentManuscript.TailParameters
import DiffusionLower.CurrentManuscript.TailPairRisks

/-! Necessary score tolerances from the actual common-field pair, before choosing the scales. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

theorem necessary_accuracy_hellinger_of_tail {d : ℕ} (hd : 1 ≤ d) {δ R β h esc ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hβsmall : β ≤ Real.exp (-64)) (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4)))
    (hε : 0 ≤ ε) (hseparate : 3072*ε^2 < h^2*β)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hClass : allTimeScoreClass d d δ esc ⊆ S)
    (hacc : positiveSquaredHellingerOn A μ S ≤ ε^2) :
    esc^2 < 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) := by
  by_contra hn
  let W := currentTailPair hd hδ hδ' haR hβ hβ' hR hJ hh hh' (le_of_not_gt hn) hβsmall hspan
  have hh := W.positive_hellinger_relation hβ hh hε A μ S (hClass W.allTimeP) (hClass W.allTimeQ) hacc
  exact (not_le_of_gt hseparate) hh

theorem necessary_accuracy_tv_of_tail {d : ℕ} (hd : 1 ≤ d) {δ R β h esc ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hβsmall : β ≤ Real.exp (-64)) (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4)))
    (hseparate : 16*ε < h*β)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hClass : allTimeScoreClass d d δ esc ⊆ S)
    (hacc : positiveTVOn A μ S ≤ ε) :
    esc^2 < 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) := by
  by_contra hn
  let W := currentTailPair hd hδ hδ' haR hβ hβ' hR hJ hh hh' (le_of_not_gt hn) hβsmall hspan
  have hh := W.positive_tv_relation A μ S (hClass W.allTimeP) (hClass W.allTimeQ) hacc
  exact (not_le_of_gt hseparate) hh

end DiffusionLower.CurrentManuscript
