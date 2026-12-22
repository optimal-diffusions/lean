import DiffusionLower.CurrentManuscript.TailPriorProperties
import DiffusionLower.CurrentManuscript.Classes

/-! Current all-time tail inputs with one literal common approximate score. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

def currentTailInput {d : ℕ} (hd : 1 ≤ d) {δ R β h esc : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2) : Input d d δ esc where
  prior := currentTailPrior hd δ R β (1+h)
  field := currentTailOracle hd δ R β
  prior_ok := currentTailPrior_admissible hd hδ hδ' haR hβ hβ' hR hJ
    (by linarith) (by linarith)
  field_ok := ⟨currentTailOracle_measurable hd hδ haR hβ hβ', fun t ht =>
    (currentTailOracle_common_energy hd hδ haR hβ hβ' (hδ.trans_le ht) hh hh').trans
      (ENNReal.ofReal_le_ofReal hScore)⟩

theorem currentTailInput_allTime {d : ℕ} (hd : 1 ≤ d) {δ R β h esc : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2) :
    AllTimeScoreError (currentTailInput hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore) := by
  intro t ht
  exact (currentTailOracle_common_energy hd hδ haR hβ hβ' ht hh hh').trans
    (ENNReal.ofReal_le_ofReal hScore)

theorem currentTailInput_both {d : ℕ} (hd : 1 ≤ d) {δ R β h esc : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2)
    (hlogβ : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4)))
    (hJd : Real.log (R/(Real.sqrt δ/4)) ≤ d) :
    currentTailInput hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore ∈
      allTimeBothScoresClass d d δ esc 258 := by
  refine ⟨currentTailInput_allTime hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore, ?_⟩
  intro t ht x y
  have hdreal : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hmin : min (t/δ) (Real.log (R/(Real.sqrt δ/4))) ≤ d := (min_le_right _ _).trans hJd
  have hcoef : 129/t*(1+min (t/δ) (Real.log (R/(Real.sqrt δ/4)))) ≤
      258*((d:ℝ)/t+(d:ℝ)*δ/t^2) := by
    calc
      _ ≤ 258*(d:ℝ)/t := by
        rw [div_mul_eq_mul_div]
        exact (div_le_div_iff_of_pos_right ht).mpr (by nlinarith)
      _ ≤ _ := by
        have hpos : 0 ≤ (d:ℝ)*δ/t^2 := by positivity
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpos) (by norm_num)
  constructor
  · exact (currentTailPrior_score_lipschitz hd hδ haR ht hJ hβ hβ' hlogβ
      (show 1 ≤ 1+h by linarith) (show 1+h ≤ 2 by linarith) x y).trans
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  · change ‖currentTailOracle hd δ R β t x-currentTailOracle hd δ R β t y‖ ≤ _
    rw [currentTailOracle_exact hd hδ haR hβ hβ' ht x,currentTailOracle_exact hd hδ haR hβ hβ' ht y]
    exact (currentTailPrior_score_lipschitz hd hδ haR ht hJ hβ hβ' hlogβ
      (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 2) x y).trans
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

theorem currentTailInput_same_oracle {d : ℕ} (hd : 1 ≤ d) {δ R β h esc : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2) :
    (currentTailInput hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore).field =
      currentTailOracle hd δ R β := rfl

end DiffusionLower.CurrentManuscript
