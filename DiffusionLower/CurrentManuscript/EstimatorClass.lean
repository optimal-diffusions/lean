import DiffusionLower.CurrentManuscript.SharpDilation
import DiffusionLower.CurrentManuscript.GaussianProjection

/-! Literal all-positive estimated-score regularity of (5309), independent of the paired restriction. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DiffusionLower.CurrentManuscript

def AllTimeEstimatorLipschitz (d : ℕ) (δ C : ℝ) (s : Field d) : Prop :=
  ∀ t, 0 < t → ∀ x y : Euc d,
    ‖s t x-s t y‖ ≤ C*((d:ℝ)/t+(d:ℝ)*δ/t^2+1/δ)*‖x-y‖

def allTimeEstimatorClass (d : ℕ) (D δ esc C : ℝ) : Set (Input d D δ esc) :=
  {I | AllTimeScoreError I ∧ IsSmoothField d I.field ∧ AllTimeEstimatorLipschitz d δ C I.field}

theorem currentTailInput_estimator {d : ℕ} (hd : 1 ≤ d) {δ R β h esc C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2)
    (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) (hC : 129 ≤ C) :
    currentTailInput hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore ∈ allTimeEstimatorClass d d δ esc C := by
  refine ⟨currentTailInput_allTime hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore,
    currentTailOracle_smooth hd hδ haR hβ hβ',?_⟩
  intro t ht x y
  apply (currentTailOracle_lipschitz_unrestricted hd hδ haR ht hJ hβ hβ' hspan x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdT : 1/t ≤ (d:ℝ)/t := div_le_div_of_nonneg_right hdR ht.le
  have hpos : 0 ≤ (d:ℝ)*δ/t^2 := by positivity
  have hsum : 0 ≤ (d:ℝ)/t+(d:ℝ)*δ/t^2+1/δ := by positivity
  calc
    _ = 129*(1/t+1/δ) := by ring
    _ ≤ 129*((d:ℝ)/t+(d:ℝ)*δ/t^2+1/δ) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hC hsum

end DiffusionLower.CurrentManuscript
