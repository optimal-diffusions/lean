import SqrtDiffusion.CurrentUpper.SourceAugmentedRows
import SqrtDiffusion.CurrentUpper.SourceGridBadUnion

/-! The literal four good tests are measurable from the augmented state,
selector bank and all candidate arrays. The terminal decision is good padding. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

abbrev AugmentedInput:=State (P.parameters.gridCount d) X ×
  SourceAugmentedNoise d (P.parameters.scaleCount d) (P.parameters.selectorCount d) (P.config.Jp*P.config.m)

def augmentedGood : Set P.AugmentedInput:=
  ⋂ s : Site (P.parameters.gridCount d),
    if hs : s.val<P.parameters.gridCount d then
      {v | v.1.1≠s ∨ (P.atSite s hs).Good (v.1.2,v.2)} else univ

theorem augmentedGood_measurable : MeasurableSet P.augmentedGood:=by
  apply MeasurableSet.iInter
  intro s
  split
  next hs =>
    exact ((measurableSet_singleton s).preimage measurable_fst.fst).compl.union
      ((P.atSite s hs).good_measurable.preimage (measurable_fst.snd.prodMk measurable_snd))
  next => exact MeasurableSet.univ

theorem augmentedGood_live (v : P.AugmentedInput) (hv : v.1.1.val<P.parameters.gridCount d) :
    v∈P.augmentedGood ↔ (P.atSite v.1.1 hv).Good (v.1.2,v.2) := by
  classical
  constructor
  · intro h
    have H:=mem_iInter.mp h v.1.1
    simp only [augmentedGood] at h
    simpa only [dite_eq_left hv,mem_ofPred_eq,ne_eq,not_true_eq_false,false_or] using H
  · intro h
    apply mem_iInter.mpr
    intro s
    split
    next hs =>
      by_cases he : v.1.1=s
      · subst s
        exact Or.inr h
      · exact Or.inl he
    next => exact mem_univ _

theorem augmentedGood_terminal (v : P.AugmentedInput) (hv : ¬v.1.1.val<P.parameters.gridCount d) :
    v∈P.augmentedGood:=by
  apply mem_iInter.mpr
  intro s
  split
  next hs =>
    apply Or.inl
    intro he
    exact hv (he ▸ hs)
  next => exact mem_univ _

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
