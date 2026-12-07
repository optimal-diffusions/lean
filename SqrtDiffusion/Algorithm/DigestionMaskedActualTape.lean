import SqrtDiffusion.Algorithm.DigestionNativeGoodDecision
import SqrtDiffusion.Algorithm.NovemberGridActualPredictorTapeBudget

/-! The finite analytic tape is an exact crop of the executed infinite
Gaussian tape. A coordinate j is read at physical node j+1, only when live. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion

def cropLeft {V : Type} (n : ℕ) (g : ℕ → V) (i : Fin n) : V := g (i.val+1)

theorem cropLeft_preserving {V : Type} [MeasurableSpace V] (μ : Measure V)
    [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (cropLeft n)
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.pi (fun _ : Fin n => μ)) := by
  let I := Finset.Icc 1 n
  let e : I ≃ Fin n :=
    ⟨fun i => ⟨i.val-1,by have hp := Finset.mem_Icc.mp i.2; omega⟩,
      fun i => ⟨i.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,
      fun i => Subtype.ext (by
        have hp := Finset.mem_Icc.mp i.2
        change i.val-1+1 = i.val
        omega),
      fun i => Fin.ext (by
        change i.val+1-1 = i.val
        omega)⟩
  have hr : MeasurePreserving I.restrict (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.pi (fun _ : I => μ)) :=
    ⟨Finset.measurable_restrict I,Measure.infinitePi_map_restrict (fun _ : ℕ => μ)⟩
  have he := measurePreserving_arrowCongr' (fun _ : I => μ) (fun _ : Fin n => μ) e
    (MeasurableEquiv.refl V) (fun _ => MeasurePreserving.id μ)
  exact he.comp hr

variable {d N J : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def ProgramConfig.predictorData (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (score : ℝ → V → V) (addr : Addr N J) :
    FixedPredictorData V V c.r :=
  learnedTapeData (J:=c.Jp) (uniformClock c.a c.b addr.1) (c.stepAt N addr.2)
    c.eta c.Ca⁻¹ hm hr (Function.uncurry (Oracle.normalizedField score))

def ProgramConfig.predictorActualBad (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (addr : Addr N J)
    (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) : Set (V × RetainedVisitData d) :=
  (fun w => (w.1,cropLeft (fullHorizonPaidCount c.m c.Jp) w.2.2)) ⁻¹'
    MaskedPredictorData.badRun (c.predictorData hm hr score addr) prior cacheCut locCut scoreCut
      (fullHorizonPaidCount c.m c.Jp)

theorem ProgramConfig.predictorActualBad_measurable (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (addr : Addr N J)
    (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) :
    MeasurableSet (c.predictorActualBad hm hr prior score addr cacheCut locCut scoreCut) := by
  let m := fullHorizonPaidCount c.m c.Jp
  let data := c.predictorData hm hr score addr
  have hLearned := Oracle.measurable_normalizedField hs
  have hz : Measurable data.initial := measurable_id
  have hc : Measurable data.cache := hLearned.comp (measurable_const.prodMk measurable_id)
  have hq (t : ℝ) : Measurable (data.learned t) :=
    hLearned.comp (measurable_const.prodMk measurable_id)
  have hBad := MaskedPredictorData.measurableSet_badRun data prior hz hc hq cacheCut locCut scoreCut m
  exact hBad.preimage (measurable_fst.prodMk
    ((cropLeft_preserving (stdGaussian V) m).measurable.comp measurable_snd.snd))

theorem ProgramConfig.predictorActualBad_measure (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (addr : Addr N J)
    (Q : Measure V) [IsFiniteMeasure Q]
    (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) :
    let g := Measure.infinitePi (fun _ : ℕ => stdGaussian V)
    let data := c.predictorData hm hr score addr
    let toLabel := fun w : V × (ℕ → V) => (w.1,data.cache w.1,w.2)
    ((Q.prod g).map toLabel) (c.predictorActualBad hm hr prior score addr cacheCut locCut scoreCut) =
      (Q.prod (predictorTapeLaw c.m c.Jp))
        (MaskedPredictorData.badRun data prior cacheCut locCut scoreCut (fullHorizonPaidCount c.m c.Jp)) := by
  intro g data toLabel
  have hLearned := Oracle.measurable_normalizedField hs
  have hc : Measurable data.cache := hLearned.comp (measurable_const.prodMk measurable_id)
  have hq (t : ℝ) : Measurable (data.learned t) :=
    hLearned.comp (measurable_const.prodMk measurable_id)
  have hL : Measurable toLabel := measurable_fst.prodMk
    ((hc.comp measurable_fst).prodMk measurable_snd)
  have hBad := MaskedPredictorData.measurableSet_badRun data prior measurable_id hc hq
    cacheCut locCut scoreCut (fullHorizonPaidCount c.m c.Jp)
  have hp := (MeasurePreserving.id Q).prod
    (cropLeft_preserving (stdGaussian V) (fullHorizonPaidCount c.m c.Jp))
  rw [Measure.map_apply hL
    (c.predictorActualBad_measurable hm hr prior score hs addr cacheCut locCut scoreCut)]
  change (Q.prod g) _ = (Q.prod (Measure.pi fun _ : Fin (fullHorizonPaidCount c.m c.Jp) =>
    stdGaussian V)) _
  rw [← hp.map_eq,Measure.map_apply hp.measurable hBad]
  rfl

end SqrtDiffusion.Algorithm.Digestion
