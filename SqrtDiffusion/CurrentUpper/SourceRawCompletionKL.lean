import SqrtDiffusion.CurrentUpper.SourceNativeKernelKL
import SqrtDiffusion.CurrentUpper.SourceRawAuxiliaryLaw
import SqrtDiffusion.CurrentUpper.SourceRawDecisionSupport

/-! Actual shared raw recording rows have the native conditional KL bound.
Only the selector's literal support is used, never oracle-accuracy gates. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
local notation "X" => EuclideanSpace ℝ (Fin d)

def SourceKernelFamily.atSite {P : SourceSiteProblem S d prior} (F : SourceKernelFamily P)
    (s : Site (P.parameters.gridCount d)) (hs : s.val<P.parameters.gridCount d) : SourceKernelFamily (P.atSite s hs):=
  ⟨F.meshPositive,F.meshDegree,F.auxiliary,F.markov,F.identifies⟩

namespace SourceSiteProblem
variable (P : SourceSiteProblem S d prior)

set_option maxHeartbeats 800000 in
theorem raw_completion_KL (F : SourceKernelFamily P) (i : ℕ) (h : P.ScoreRawHistory i)
    (a : Draw (P.parameters.scaleCount d) P.ScoreRawData)
    (hsel : (stateAt i h).1.val<P.parameters.gridCount d →
      a=sourceRawDraw P.config P.score (stateAt i h,a.2)) :
    klDiv (exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows i (h,a))
      (implComplete (sourceRawAuxiliaryFamily P.config P.score P.score_measurable F.auxiliary) i (h,a))≤
      ENNReal.ofReal (1/P.eta)*P.scoreObserved i (h,a):=by
  let x:=stateAt i h
  by_cases hx : x.1.val<P.parameters.gridCount d
  · let Q:=P.atSite x.1 hx
    let raw:=a.2
    let v : Q.Data:=(x.2,raw)
    let j:=Q.selectedLevel v
    have hj:=Q.selectedLevel_allowed v
    have ha : a=(j,raw):=by
      exact hsel hx
    have H:=Q.native_auxiliaryKernel_KL (F.atSite x.1 hx) j hj
      (x.2,SqrtDiffusion.Oracle.normalizedField P.score Q.time x.2,raw.2 j)
    have hclock : gridPhysicalStep (N:=P.parameters.gridCount d) P.config.a P.config.b j=
      P.config.stepAt (P.parameters.gridCount d) j:=rfl
    rw [ha]
    change klDiv (paddedCompletion (exactLookup (Ω:=P.ScoreRawData) P.nativeExactRows) (x,(j,raw)))
      (paddedCompletion (implementedLookup (sourceRawAuxiliaryFamily P.config P.score P.score_measurable F.auxiliary)) (x,(j,raw)))≤_
    rw [paddedCompletion_active _ _ hx,paddedCompletion_active _ _ hx,exactLookup_apply,implementedLookup_apply]
    have hm : Measurable (fun z : X => (nextSite x.1 j,z)):=measurable_prodMk_left
    have hmap:=klDiv_map_le (P.nativeExactRows (x.1,j) x.2)
      (F.auxiliary (x.1,j) (x.2,SqrtDiffusion.Oracle.normalizedField P.score Q.time x.2,raw.2 j)) hm
    have hscore : P.scoreObserved i (h,(j,raw))=
        rowScore (panelTrAll prior P.hDprior P.moment P.heta.le P.config.b)
          (posteriorScoreError prior (SqrtDiffusion.Oracle.normalizedField P.score))
          Q.time (Q.time+P.config.stepAt (P.parameters.gridCount d) j) x.2:=by
      exact (observedRowScore_admissible _ _ P.config.a P.config.b i (h,(j,raw)) hj.2).trans (by rw [hclock]; rfl)
    rw [hscore]
    exact hmap.trans H
  · have he : exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows i (h,a)=
        implComplete (sourceRawAuxiliaryFamily P.config P.score P.score_measurable F.auxiliary) i (h,a):=by
      change paddedCompletion _ (x,a)=paddedCompletion _ (x,a)
      rw [paddedCompletion_inactive _ _ hx,paddedCompletion_inactive _ _ hx]
    rw [he,klDiv_self]
    exact zero_le

set_option maxHeartbeats 800000 in
theorem raw_completion_KL_ae (F : SourceKernelFamily P) (i : ℕ) (h : P.ScoreRawHistory i) :
    ∀ᵐa ∂liftedRecording P.scoreRawRow.fst P.scoreRawRow.condKernel 0 i h,
      klDiv (exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows i (h,a))
        (implComplete (sourceRawAuxiliaryFamily P.config P.score P.score_measurable F.auxiliary) i (h,a))≤
        ENNReal.ofReal (1/P.eta)*P.scoreObserved i (h,a):=by
  by_cases hx : (stateAt i h).1.val<P.parameters.gridCount d
  · have H:=sourceRawRecording_selector_ae (J:=P.parameters.scaleCount d) (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
      P.score P.score_measurable (stateAt i h) hx
    filter_upwards [H] with a ha
    exact P.raw_completion_KL F i h a (fun _ => ha)
  · exact .of_forall fun a => P.raw_completion_KL F i h a (fun h => False.elim (hx h))

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
