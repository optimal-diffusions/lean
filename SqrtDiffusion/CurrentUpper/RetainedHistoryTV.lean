import SqrtDiffusion.CurrentUpper.RetainedBadMass

/-! Exact full-history TV comparison with one auxiliary bad-history mass.
The sampler is unchanged on bad histories; no measurable coupling is used. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

private theorem tv_congr_measure (P Q P' Q' : Measure (RetainedHistory X U))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hP : P=P') (hQ : Q=Q') : totalVariationDistance P Q=totalVariationDistance P' Q':=by
  subst P'
  subst Q'
  rfl

theorem retainedCompletion_tv_le (A S : Kernel (X×U) X) [IsMarkovKernel A] [IsMarkovKernel S]
    (v : RetainedHistory X U × U) :
    totalVariationDistance (retainedCompletion A v) (retainedCompletion S v)≤
      totalVariationDistance (A (retainedCurrent v.1,v.2)) (S (retainedCurrent v.1,v.2)) := by
  have hm : Measurable (fun y : X => retainedPush (v,y)):=measurable_retainedPush.comp measurable_prodMk_left
  exact (tv_congr_measure _ _ _ _ (retainedCompletion_apply A v) (retainedCompletion_apply S v)).trans_le
    (totalVariationDistance_map_le _ _ _ hm)

theorem retainedHistory_tv_le (mu : Measure X) [IsProbabilityMeasure mu]
    (D : Kernel X U) [IsMarkovKernel D] (A S : Kernel (X×U) X) [IsMarkovKernel A] [IsMarkovKernel S]
    {good : Set (X×U)} (hg : MeasurableSet good) (pad : U×X) (n : ℕ)
    {epsilon : ℝ} (he : 0≤epsilon)
    (hTV : ∀ v∈good,totalVariationDistance (A v) (S v)≤epsilon) :
    totalVariationDistance
      ((mu.map (retainedStart pad)).bind
        ((decisionKernel (retainedDecision D) (retainedCompletion A))^n : Kernel (RetainedHistory X U) (RetainedHistory X U)))
      ((mu.map (retainedStart pad)).bind
        ((decisionKernel (retainedDecision D) (retainedCompletion S))^n : Kernel (RetainedHistory X U) (RetainedHistory X U)))≤
      (n:ℝ)*epsilon+
        ((mu.map (retainedStart pad)).bind
          ((decisionKernel (retainedDecision D) (retainedCompletion A))^n : Kernel (RetainedHistory X U) (RetainedHistory X U))).real
            {h | ¬RetainedAllGood good h} := by
  have : IsProbabilityMeasure (mu.map (retainedStart pad)):=
    (Measure.isProbabilityMeasure_map_iff (measurable_retainedStart pad).aemeasurable).mpr inferInstance
  have hlocal (v : RetainedHistory X U × U) (hv : v∈retainedGoodDecision good) :
      totalVariationDistance (retainedCompletion A v) (retainedCompletion S v)≤epsilon:=
    (retainedCompletion_tv_le A S v).trans (hTV (retainedCurrent v.1,v.2) hv)
  have H:=goodPrefixMeasure_tv (mu.map (retainedStart pad)) (retainedDecision D)
    (retainedCompletion A) (retainedCompletion S) (retainedGoodDecision_measurable hg) n he hlocal
  rw [retainedBad_mass mu D A hg pad n] at H
  exact H

end SqrtDiffusion.CurrentUpper
