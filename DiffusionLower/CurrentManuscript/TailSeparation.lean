import DiffusionLower.CurrentManuscript.TailSmallEvents
import DiffusionLower.Revision20261203.FullFieldCommonOutput

/-! Standalone separation of the literal tail targets, independent of any score tolerance. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

theorem current_tail_target_probability {d : ℕ} (hd : 1 ≤ d) {δ R β w : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    IsProbabilityMeasure (smoothed (currentTailPrior hd δ R β w) δ) := by
  let := isProbabilityMeasure_currentTailPrior hd hδ haR hβ hβ' hw hw'
  exact isProbabilityMeasure_smoothed _ _

theorem current_tail_separation {d : ℕ} (hd : 1 ≤ d) {δ R β h : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hβsmall : β ≤ Real.exp (-64))
    (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) :
    let P := smoothed (currentTailPrior hd δ R β 1) δ
    let Q := smoothed (currentTailPrior hd δ R β (1+h)) δ
    let hP : IsProbabilityMeasure P := current_tail_target_probability hd hδ haR hβ.le hβ'
      (by norm_num) (by norm_num)
    let hQ : IsProbabilityMeasure Q := current_tail_target_probability hd hδ haR hβ.le hβ'
      (by linarith) (by linarith)
    h*β/8 ≤ @SqrtDiffusion.totalVariationDistance (Euc d) _ P Q hP hQ ∧
      h^2*β/768 ≤ @SqrtDiffusion.squaredHellinger (Euc d) _ P Q hP hQ ∧
      h*Real.sqrt β/32 ≤ Real.sqrt (@SqrtDiffusion.squaredHellinger (Euc d) _ P Q hP hQ) := by
  intro P Q hP hQ
  let := hP
  let := hQ
  let E := tailHalfspace hd (8*Real.sqrt δ*Real.log (1/β))
  have hE : MeasurableSet E := measurableSet_tailHalfspace _ _
  obtain ⟨hBg,hTail⟩ := current_tail_small_threshold_bounds hδ haR hβ hβsmall hspan
  obtain ⟨hq,hgap⟩ := current_tail_event_gap hd hδ haR hβ hβ' hh hh' hBg hTail
  have hg : (3*h/8)*β/3 ≤ Q.real E-P.real E := by convert hgap using 1; ring
  have hroot := Revision20261203.event_sqrt_gap_sq hβ (show 0 ≤ 3*h/8 by positivity)
    (show 0 ≤ P.real E from measureReal_nonneg) hq hg
  have hroot' : h^2*β/768 ≤ (Real.sqrt (P.real E)-Real.sqrt (Q.real E))^2 := by
    nlinarith [hroot]
  have hH := hroot'.trans (ConditionalHellinger.event_root_gap_le P Q hE)
  refine ⟨hgap.trans ?_,hH,?_⟩
  · have hh := SqrtDiffusion.abs_measureReal_sub_le_totalVariationDistance P Q E hE
    have he : Q.real E-P.real E ≤ |P.real E-Q.real E| := by
      simpa only [neg_sub] using neg_le_abs (P.real E-Q.real E)
    exact he.trans hh
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (SqrtDiffusion.squaredHellinger_nonneg _ _)]
    have hb : 0 ≤ h^2*β := by positivity
    have he : (h*Real.sqrt β/32)^2=h^2*β/1024 := by rw [div_pow,mul_pow,Real.sq_sqrt hβ.le]; norm_num
    rw [he]
    exact (by nlinarith : h^2*β/1024 ≤ h^2*β/768).trans hH

end DiffusionLower.CurrentManuscript
