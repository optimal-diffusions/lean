import DiffusionLower.CurrentManuscript.PreprocessingSharedField

/-! The literal current tail pair remains ambiguous after the genuine stored-data experiment. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
variable {d N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem current_tail_batch_paired_accuracy (hd : 1≤d) {δ R β h esc ε : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (haR : Real.sqrt δ/4<R) (hβ : 0<β) (hβ' : β≤1/4)
    (hR : R≤Real.sqrt ((d:ℝ)/(4*β))) (hJ : 1≤Real.log (R/(Real.sqrt δ/4)))
    (hh : 0≤h) (hh' : h≤1) (hβsmall : β≤Real.exp (-64))
    (hspan : -Real.log β≤2*Real.log (R/(Real.sqrt δ/4)))
    (hJd : Real.log (R/(Real.sqrt δ/4))≤d)
    (hN : (N:ℝ)*(h*β)≤1/2) (hε : 0≤ε) (hsep : 4*ε<h*Real.sqrt β/32)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (hAcc : ∀ I ∈ allTimeBothScoresClass d d δ esc 258,
      (∫ x, ambientConditionalLoss true A F fresh I x ∂originalTrainingLaw kind δ I.prior offline)≤ε) :
    esc^2<5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) := by
  by_contra hn
  let V := currentTailPairedPair hd hδ hδ' haR hβ hβ' hR hJ hh hh' (le_of_not_gt hn) hβsmall hspan hJd
  let W := V.val
  let C := (tailCoreLaw (Real.sqrt δ/4) R (Real.sqrt δ/8)).map (tailLine hd)
  let D := (tailReciprocalLaw (Real.sqrt δ/4) R).map (tailLine hd)
  let _ := isProbabilityMeasure_tailCoreLaw haR (by positivity : 0<Real.sqrt δ/8)
  let _ := isProbabilityMeasure_tailReciprocalLaw (a := Real.sqrt δ/4) (by positivity) haR
  let _ : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff (tailLine hd).continuous.measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure D := (Measure.isProbabilityMeasure_map_iff (tailLine hd).continuous.measurable.aemeasurable).mpr inferInstance
  have hpq : β≤(1+h)*β := by nlinarith [mul_nonneg hh hβ.le]
  have hq : (1+h)*β≤1 := by nlinarith [mul_le_mul_of_nonneg_right hh' hβ.le]
  have hN' : (N:ℝ)*((1+h)*β-β)≤1/2 := by convert hN using 1; ring
  have hP : W.P.prior=commonTrainingMixture C D β := by
    change currentTailPrior hd δ R β (1+0)=_
    rw [add_zero,currentTailPrior_common_training_mixture]
    simp only [one_mul]
    rfl
  have hQ : W.Q.prior=commonTrainingMixture C D ((1+h)*β) := by
    change currentTailPrior hd δ R β (1+h)=_
    exact currentTailPrior_common_training_mixture hd δ R β (1+h)
  let _ := isProbabilityMeasure_currentTailPrior hd hδ haR hβ.le hβ' (by norm_num : (1:ℝ)≤1+0) (by norm_num : (1:ℝ)+0≤2)
  let _ := isProbabilityMeasure_currentTailPrior hd hδ haR hβ.le hβ' (by linarith : 1≤1+h) (by linarith : 1+h≤2)
  let _ := isProbabilityMeasure_smoothed (currentTailPrior hd δ R β (1+0)) δ
  let _ := isProbabilityMeasure_smoothed (currentTailPrior hd δ R β (1+h)) δ
  have hTargets : h*Real.sqrt β/32≤Real.sqrt (squaredHellinger W.P.target W.Q.target) := by
    change h*Real.sqrt β/32≤Real.sqrt (squaredHellinger
      (smoothed (currentTailPrior hd δ R β (1+0)) δ) (smoothed (currentTailPrior hd δ R β (1+h)) δ))
    simpa only [add_zero] using (current_tail_separation hd hδ haR hβ hβ' hh hh' hβsmall hspan).2.2
  exact shared_field_batch_hellinger_incompatible A F kind offline fresh W.P W.Q W.same C D
    hβ.le hpq hq hN' hP hQ hε hsep hTargets (hAcc W.P V.property.1) (hAcc W.Q V.property.2)

end DiffusionLower.CurrentManuscript
