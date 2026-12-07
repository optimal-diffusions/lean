import SqrtDiffusion.Algorithm.DigestionAddressedRow
import SqrtDiffusion.Algorithm.DigestionMaskedPredictorBounds

/-! A shared decision reads the actual anchor, selected address and predictor
seed before either endpoint is generated. A proof-only first-bad label may
be appended to this row; this never produces an additional score query. -/
noncomputable section
open MeasureTheory Set ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion

namespace MaskedPredictorData
variable {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι] {r : ℕ}
local notation "E" => EuclideanSpace ℝ ι

theorem measurableSet_badRun (d : FixedPredictorData X E r) (prior : Measure E)
    [IsProbabilityMeasure prior] (hz : Measurable d.initial) (hc : Measurable d.cache)
    (hq : ∀ t, Measurable (d.learned t))
    [Nonempty X] (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) (N : ℕ) :
    MeasurableSet (badRun d prior cacheCut locCut scoreCut N) := by
  let start := d.cacheStart prior cacheCut
  have hs : MeasurableSet start := d.measurableSet_cacheStart prior hz hc cacheCut
  let F := fun i : Fin N => bad d prior locCut scoreCut i.val
  change MeasurableSet (Prod.fst ⁻¹' startᶜ ∪
    (Prod.fst ⁻¹' start ∩ ⋃ i : Fin N, tapeFailure F i.val))
  apply (hs.compl.preimage measurable_fst).union
  apply (hs.preimage measurable_fst).inter
  apply MeasurableSet.iUnion
  intro i
  unfold tapeFailure
  rw [dite_eq_left i.isLt]
  exact (measurableSet_bad d prior hz hc hq locCut scoreCut i.val).preimage
    (measurePreserving_tapeNode (Measure.dirac (Classical.choice inferInstance : X)) (stdGaussian E) i).measurable

omit [MeasurableSpace X] in
theorem tests_of_notMem_badRun (d : FixedPredictorData X E r) (prior : Measure E)
    [IsProbabilityMeasure prior] (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞)
    {N : ℕ} (v : X × (Fin N → E)) (hv : v ∉ badRun d prior cacheCut locCut scoreCut N) :
    v.1 ∈ d.cacheStart prior cacheCut ∧
      ∀ i : Fin N, tapeNode i v ∉ bad d prior locCut scoreCut i.val := by
  classical
  have hc : v.1 ∈ d.cacheStart prior cacheCut := by
    by_contra hc
    exact hv (Or.inl hc)
  refine ⟨hc,?_⟩
  intro i hi
  apply hv
  refine Or.inr ⟨hc,Set.mem_iUnion.2 ⟨i,?_⟩⟩
  simpa only [tapeFailure,dite_eq_left i.isLt,mem_preimage] using hi

end MaskedPredictorData

section Actual
variable {d N J q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def ProgramConfig.nativeBadDecision (c : ProgramConfig) (prior : Measure V)
    [IsProbabilityMeasure prior] (score : ℝ → V → V)
    (rowGood : Site N → Level J → Set (V × RetainedVisitData d)) :
    Set (State N V × RawVisitSeed d q) :=
  {w | w.1.1.val < N ∧
    ((w.1.2,w.2.1) ∈ fixedBankBad (J:=J) prior c.a c.b c.precision c.sigma
      (Function.uncurry (Oracle.normalizedField score)) w.1.1 ∨
      (w.1.2,(c.draw (J:=J) score w).2) ∉ rowGood w.1.1 (c.draw (J:=J) score w).1)}

theorem ProgramConfig.nativeBadDecision_measurable
    (c : ProgramConfig) (prior : Measure V) [IsProbabilityMeasure prior]
    (hab : c.a < c.b) (hN : 0 < N)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (rowGood : Site N → Level J → Set (V × RetainedVisitData d))
    (hGood : ∀ s j, MeasurableSet (rowGood s j)) :
    MeasurableSet (c.nativeBadDecision (q:=q) prior score rowGood) := by
  let draw := c.draw (N:=N) (J:=J) (q:=q) score
  have hDraw : Measurable draw := c.draw_measurable hab hN score hs
  have hSite : Measurable (fun w : State N V × RawVisitSeed d q => w.1.1) :=
    measurable_fst.fst
  have hLive : MeasurableSet {w : State N V × RawVisitSeed d q | w.1.1.val < N} :=
    (MeasurableSet.of_discrete : MeasurableSet {s : Site N | s.val < N}).preimage hSite
  let oracle := Function.uncurry (Oracle.normalizedField score)
  have hBank : MeasurableSet {w : State N V × RawVisitSeed d q |
      (w.1.2,w.2.1) ∈ fixedBankBad (J:=J) prior c.a c.b c.precision c.sigma oracle w.1.1} := by
    rw [show {w : State N V × RawVisitSeed d q |
      (w.1.2,w.2.1) ∈ fixedBankBad (J:=J) prior c.a c.b c.precision c.sigma oracle w.1.1} =
      ⋃ s : Site N, ((fun w => w.1.1) ⁻¹' {s}) ∩
        ((fun w => (w.1.2,w.2.1)) ⁻¹'
          fixedBankBad (J:=J) prior c.a c.b c.precision c.sigma oracle s) by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
      exact ⟨fun h => ⟨w.1.1,rfl,h⟩,fun ⟨s,hs,hu⟩ => hs ▸ hu⟩]
    exact MeasurableSet.iUnion fun s => ((measurableSet_singleton s).preimage hSite).inter
      ((measurableSet_fixedBankBad prior c.a c.b c.precision c.sigma oracle
        (Oracle.measurable_normalizedField hs) s).preimage (measurable_fst.snd.prodMk measurable_snd.fst))
  have hRow : MeasurableSet {w : State N V × RawVisitSeed d q |
      (w.1.2,(draw w).2) ∈ rowGood w.1.1 (draw w).1} := by
    rw [show {w : State N V × RawVisitSeed d q | (w.1.2,(draw w).2) ∈ rowGood w.1.1 (draw w).1} =
      ⋃ s : Site N, ⋃ j : Level J, ((fun w => w.1.1) ⁻¹' {s}) ∩
        ((fun w => (draw w).1) ⁻¹' {j}) ∩ ((fun w => (w.1.2,(draw w).2)) ⁻¹' rowGood s j) by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
      exact ⟨fun h => ⟨w.1.1,(draw w).1,⟨rfl,rfl⟩,h⟩,
        fun ⟨s,j,⟨hs,hj⟩,hu⟩ => hs ▸ hj ▸ hu⟩]
    exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun j =>
      (((measurableSet_singleton s).preimage hSite).inter
        ((measurableSet_singleton j).preimage hDraw.fst)).inter
        ((hGood s j).preimage (measurable_fst.snd.prodMk hDraw.snd))
  exact hLive.inter (hBank.union hRow.compl)

end Actual
end SqrtDiffusion.Algorithm.Digestion
