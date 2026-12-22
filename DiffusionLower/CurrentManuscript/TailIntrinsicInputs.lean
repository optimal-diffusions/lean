import DiffusionLower.CurrentManuscript.TailIntrinsicGeometry
import DiffusionLower.CurrentManuscript.EstimatorClass

/-! Literal intrinsic tail inputs retain the actual prior, full common field, and capped score regularity. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

def currentTailIntrinsicInput {d : ℕ} (hd : 1 ≤ d) {δ R β h esc k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2)
    (hk : 1 ≤ k) (hCover : 1+Real.log (1+R/Real.sqrt δ) ≤ k) : Input d k δ esc where
  prior := currentTailPrior hd δ R β (1+h)
  field := currentTailOracle hd δ R β
  prior_ok := currentTailPrior_intrinsic_admissible hd hδ hδ' haR hβ hβ' hR hJ
    (by linarith) (by linarith) hk hCover
  field_ok := (currentTailInput hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore).field_ok

theorem currentTailIntrinsicInput_allTime {d : ℕ} (hd : 1 ≤ d) {δ R β h esc k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2)
    (hk : 1 ≤ k) (hCover : 1+Real.log (1+R/Real.sqrt δ) ≤ k) :
    AllTimeScoreError (currentTailIntrinsicInput hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore hk hCover) :=
  currentTailInput_allTime hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore

def allTimeIntrinsicSpatialClass (d : ℕ) (k δ esc C : ℝ) : Set (Input d k δ esc) :=
  {I | AllTimeScoreError I ∧ IsSmoothField d (exactScore I.prior) ∧ IsSmoothField d I.field ∧
    ∀ t, 0 < t → ∀ x y : Euc d,
      ‖exactScore I.prior t x-exactScore I.prior t y‖ ≤ C*k/t*‖x-y‖ ∧
      ‖I.field t x-I.field t y‖ ≤ C*k/t*‖x-y‖}

theorem currentTailIntrinsicInput_spatial {d : ℕ} (hd : 1 ≤ d) {δ R β h esc k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2)
    (hk : 1 ≤ k) (hCover : 1+Real.log (1+R/Real.sqrt δ) ≤ k)
    (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4)))
    (hJk : Real.log (R/(Real.sqrt δ/4)) ≤ k) :
    currentTailIntrinsicInput hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore hk hCover ∈
      allTimeIntrinsicSpatialClass d k δ esc 258 := by
  refine ⟨currentTailIntrinsicInput_allTime hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore hk hCover,?_,?_,?_⟩
  · exact currentTailPrior_score_smooth hd hδ haR hβ.le hβ' (by linarith) (by linarith)
  · exact currentTailOracle_smooth hd hδ haR hβ hβ'
  · intro t ht x y
    have hcoef : 129/t*(1+min (t/δ) (Real.log (R/(Real.sqrt δ/4)))) ≤ 258*k/t := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff_of_pos_right ht).mpr
      have hhmin := (min_le_right (t/δ) (Real.log (R/(Real.sqrt δ/4)))).trans hJk
      linarith
    constructor
    · exact (currentTailPrior_score_lipschitz hd hδ haR ht hJ hβ hβ' hspan
        (by linarith : 1 ≤ 1+h) (by linarith : 1+h ≤ 2) x y).trans
        (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
    · exact (currentTailOracle_lipschitz hd hδ haR ht hJ hβ hβ' hspan x y).trans
        (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

end DiffusionLower.CurrentManuscript
