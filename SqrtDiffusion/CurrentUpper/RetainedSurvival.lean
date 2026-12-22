import SqrtDiffusion.CurrentUpper.RetainedGoodHistory
import SqrtDiffusion.CurrentUpper.RetainedTransition

/-! The auxiliary surviving mass is exactly the probability that every
recorded decision was good. Its complement is one bad-history event. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

attribute [local instance] Classical.propDecidable

def retainedGoodDecision (good : Set (X×U)) : Set (RetainedHistory X U × U):=
  {v | (retainedCurrent v.1,v.2)∈good}

theorem retainedGoodDecision_measurable {good : Set (X×U)} (hg : MeasurableSet good) :
    MeasurableSet (retainedGoodDecision good):=
  hg.preimage ((measurable_retainedCurrent.comp measurable_fst).prodMk measurable_snd)

def retainedGoodTest {good : Set (X×U)} (hg : MeasurableSet good) : UnitTest (RetainedHistory X U) where
  value:={h | RetainedAllGood good h}.indicator (fun _ => 1)
  measurable:=measurable_const.indicator (retainedAllGood_measurable hg)
  nonneg h:=by by_cases hh : RetainedAllGood good h <;> simp [hh]
  le_one h:=by by_cases hh : RetainedAllGood good h <;> simp [hh]

theorem retainedSurvival_value (D : Kernel X U) [IsMarkovKernel D]
    (K : Kernel (X×U) X) [IsMarkovKernel K]
    {good : Set (X×U)} (hg : MeasurableSet good) (n : ℕ)
    (h : RetainedHistory X U) (hc : RetainedConsistent h) :
    decisionValue (retainedDecision D) (retainedCompletion K) n (retainedGoodTest hg) h=
      {h | RetainedAllGood good h}.indicator
        (fun h => goodDecisionValue (retainedDecision D) (retainedCompletion K)
          (retainedGoodDecision_measurable hg) n UnitTest.one h) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    let f:=goodDecisionValue (retainedDecision D) (retainedCompletion K)
      (retainedGoodDecision_measurable hg) n UnitTest.one
    have hinner (u : U) :
        (∫ y,decisionValue (retainedDecision D) (retainedCompletion K) n (retainedGoodTest hg)
          (retainedPush ((h,u),y)) ∂K (retainedCurrent h,u))=
        if RetainedAllGood good h ∧ (retainedCurrent h,u)∈good then
          ∫ y,f (retainedPush ((h,u),y)) ∂K (retainedCurrent h,u) else 0 := by
      have hr (y : X) : decisionValue (retainedDecision D) (retainedCompletion K) n (retainedGoodTest hg)
          (retainedPush ((h,u),y))=
          if RetainedAllGood good h ∧ (retainedCurrent h,u)∈good then f (retainedPush ((h,u),y)) else 0:=by
        rw [ih _ (retainedPush_consistent _)]
        change (if RetainedAllGood good (retainedPush ((h,u),y)) then f (retainedPush ((h,u),y)) else 0)=_
        rw [retainedAllGood_push good _ hc]
        split_ifs <;> rfl
      simp_rw [hr]
      by_cases hb : RetainedAllGood good h ∧ (retainedCurrent h,u)∈good
      · simp [hb]
      · simp [hb]
    change decisionStep (retainedDecision D) (retainedCompletion K)
      (decisionValue (retainedDecision D) (retainedCompletion K) n (retainedGoodTest hg)) h=_
    rw [retainedDecisionStep_apply]
    simp_rw [hinner]
    by_cases hh : RetainedAllGood good h
    · rw [indicator_of_mem hh]
      change (∫ u,if RetainedAllGood good h ∧ (retainedCurrent h,u)∈good then
          ∫ y,f (retainedPush ((h,u),y)) ∂K (retainedCurrent h,u) else 0 ∂D (retainedCurrent h))=
        ∫ u,(retainedGoodDecision good).indicator (fun v => ∫ y,f y ∂retainedCompletion K v) (h,u) ∂D (retainedCurrent h)
      apply integral_congr_ae
      exact .of_forall fun u => by
        change (if RetainedAllGood good h ∧ (retainedCurrent h,u)∈good then
            ∫ y,f (retainedPush ((h,u),y)) ∂K (retainedCurrent h,u) else 0)=
          (retainedGoodDecision good).indicator (fun v => ∫ y,f y ∂retainedCompletion K v) (h,u)
        by_cases hu : (retainedCurrent h,u)∈good
        · rw [ite_eq_left ⟨hh,hu⟩,indicator_of_mem (show (h,u)∈retainedGoodDecision good from hu)]
          rw [retainedCompletion_apply]
          have hm : Measurable (fun y : X => retainedPush ((h,u),y)):=measurable_retainedPush.comp measurable_prodMk_left
          exact (integral_map hm.aemeasurable f.measurable.aestronglyMeasurable).symm
        · rw [ite_eq_right (not_and_of_not_right _ hu),indicator_of_notMem (show (h,u)∉retainedGoodDecision good from hu)]
    · rw [indicator_of_notMem hh]
      simp only [hh,false_and,ite_false,integral_zero]

end SqrtDiffusion.CurrentUpper
