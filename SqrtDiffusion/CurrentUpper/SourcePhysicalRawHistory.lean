import SqrtDiffusion.CurrentUpper.SourceRetainGood
import SqrtDiffusion.CurrentUpper.SourceAugmentedGood
import SqrtDiffusion.CurrentUpper.SourceAugmentedHistory

/-! The literal physical path and site arrays give a full augmented history.
Every good-site array is tested before dropping any unused data. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

def physicalRawHistory (n : ℕ) (w : P.PhysicalSpace) :
    SourceFullHistory P.config d (P.parameters.gridCount d) (P.parameters.scaleCount d) (P.parameters.selectorCount d):=
  sourceRetainRecorded 0 n (siteIndexedRecorded (sourceRawDraw P.config P.score) 0
    (sourcePhysicalGrid P.config P.gridSetup.time prior P.hDprior P.moment P.heta.le w.1,w.2) n)

theorem physicalRawHistory_measurable (n : ℕ) : Measurable (P.physicalRawHistory n):=by
  apply (measurable_sourceRetainRecorded 0 n).comp
  exact (measurable_siteIndexedRecorded _ 0 (measurable_sourceRawDraw P.config P.gridSetup.time P.gridSetup.count P.score P.score_measurable) n).comp
    (((measurable_sourcePhysicalGrid P.config P.gridSetup.time prior P.hDprior P.moment P.heta.le).comp measurable_fst).prodMk measurable_snd)

set_option maxHeartbeats 800000 in
theorem physicalRawHistory_allGood (n : ℕ) (w : P.PhysicalSpace)
    (hw : w∉⋃ s,P.siteFailure s) : RetainedAllGood P.augmentedGood (P.physicalRawHistory n w):=by
  apply sourceRetainRecorded_site_good
  intro i _
  let v:=(sourcePhysicalGrid (N:=P.parameters.gridCount d) P.config P.gridSetup.time prior P.hDprior P.moment P.heta.le w.1,w.2)
  let dr:=sourceRawDraw (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d)
    (q:=P.parameters.selectorCount d) (NP:=P.config.Jp*P.config.m) P.config P.score
  let site:=siteIndexedRun dr 0 v i
  by_cases hs : site.val<P.parameters.gridCount d
  · have hsite : w∉P.siteFailure site:=fun h => hw (mem_iUnion.mpr ⟨site,h⟩)
    have hg : (P.atSite site hs).Good ((P.atSite site hs).physicalSiteData w):=by
      simpa only [siteFailure,dite_eq_left hs,mem_ofPred_eq,not_not] using hsite
    apply (P.augmentedGood_live _ hs).mpr
    have he : siteIndexedCurrent dr 0 v i=(site,(P.atSite site hs).physicalObservation w.1):=by
      apply Prod.ext
      · rfl
      · exact sourcePhysicalGrid_actual P.config P.gridSetup.time P.gridSetup.count prior P.hDprior P.moment P.heta.le w.1 site
    change (P.atSite site hs).Good ((siteIndexedCurrent dr 0 v i).2,
      (siteIndexedDraw dr 0 v site).2)
    rw [he]
    simpa only [siteIndexedDraw,ite_eq_left hs,dr,sourceRawDraw,v,physicalSiteData,atSite] using hg
  · exact P.augmentedGood_terminal _ hs

theorem physicalRawHistory_bad_le_union (n : ℕ) :
    (P.physicalLaw.map (P.physicalRawHistory n)).real {h | ¬RetainedAllGood P.augmentedGood h}≤
      P.physicalLaw.real (⋃ s,P.siteFailure s):=by
  have hm:=Measure.map_apply (μ:=P.physicalLaw) (P.physicalRawHistory_measurable n)
    (retainedAllGood_measurable P.augmentedGood_measurable).compl
  have he:=congrArg ENNReal.toReal hm
  change (P.physicalLaw.map (P.physicalRawHistory n)).real {h | ¬RetainedAllGood P.augmentedGood h}=
    P.physicalLaw.real {w | ¬RetainedAllGood P.augmentedGood (P.physicalRawHistory n w)} at he
  rw [he]
  refine measureReal_mono ?_ ?_
  · intro w hw
    by_contra h
    exact hw (P.physicalRawHistory_allGood n w h)
  · have : IsProbabilityMeasure P.physicalLaw:=by unfold physicalLaw; infer_instance
    exact measure_ne_top _ _

theorem physicalRawHistory_bad_union_bound (n : ℕ) :
    let ell:=P.parameters.ell d
    let J:=P.parameters.scaleCount d
    let N:=P.parameters.gridCount d
    let T:=P.config.b-P.config.a
    (P.physicalLaw.map (P.physicalRawHistory n)).real {h | ¬RetainedAllGood P.augmentedGood h}≤
      sourceSiteCoefficient S*(((N+1:ℕ):ℝ)*((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+
        ell^4*P.esc^2/P.eta*(((J+1:ℕ):ℝ)*T)):=
  (P.physicalRawHistory_bad_le_union n).trans P.all_sites_bad_union

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
