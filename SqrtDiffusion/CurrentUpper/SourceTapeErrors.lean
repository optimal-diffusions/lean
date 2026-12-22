import SqrtDiffusion.CurrentUpper.SourceFirstFailure
import SqrtDiffusion.CurrentUpper.PredictorAccuracy
import SqrtDiffusion.Channel.Averaging

/-! Actual source node-error events on the chronological, startup-free tape.
All events used for independence are Borel numerical comparisons. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
variable {X : Type*} [MeasurableSpace X] {ι : Type} [Fintype ι] {r : ℕ}
local notation "E" => EuclideanSpace ℝ ι

/-- The actual rescaled returned value at the current physical source node. -/
def sourceTapeValue (mesh : NodalMesh r) (s a : ℝ) (z cache : X → E)
    (query : ℝ → E → E) (j : ℕ) (p : (X×(Fin j → E))×E) : E :=
  (nodeQueryScale a)⁻¹ • query (nodeQueryTime s (mesh.time (mesh.startup+j)) a)
    (nodeQueryPoint (mesh.time (mesh.startup+j)) a
      (sourceFiniteTapePosition mesh s a z cache query j p.1) (cache p.1.1) p.2)

def sourceTapeBad (prior : Measure E) [IsProbabilityMeasure prior]
    (mesh : NodalMesh r) (s a c ε : ℝ) (z cache : X → E) (query : ℝ → E → E)
    {N : ℕ} (i : Fin N) : Set ((X×(Fin i.val → E))×E) :=
  {p | 2*c*ε<‖sourceTapeValue mesh s a z cache query i.val p-
    SqrtDiffusion.Channel.posteriorMean prior (s+mesh.time (mesh.startup+i.val))
      (sourceFiniteTapePosition mesh s a z cache query i.val p.1)‖}

private theorem scale_measurable {Y : Type*} [MeasurableSpace Y] (a : ℝ) {f : Y → E} (hf : Measurable f) :
    Measurable (fun y => a • f y) := hf.const_smul a

theorem measurable_sourceTapeValue (mesh : NodalMesh r) (s a : ℝ) (z cache : X → E)
    (hz : Measurable z) (hc : Measurable cache) (query : ℝ → E → E)
    (hq : ∀ u,Measurable (query u)) (j : ℕ) :
    Measurable (sourceTapeValue mesh s a z cache query j) := by
  unfold sourceTapeValue
  apply scale_measurable
  apply (hq _).comp
  unfold nodeQueryPoint
  apply scale_measurable
  exact (((measurable_sourceFiniteTapePosition mesh s a z cache hz hc query hq j).comp measurable_fst).add
    (scale_measurable _ (hc.comp (measurable_fst.comp measurable_fst)))).add
    (scale_measurable _ measurable_snd)

theorem measurableSet_sourceTapeBad (prior : Measure E) [IsProbabilityMeasure prior]
    (mesh : NodalMesh r) (s a c ε : ℝ) (z cache : X → E) (hz : Measurable z) (hc : Measurable cache)
    (query : ℝ → E → E) (hq : ∀ u,Measurable (query u)) {N : ℕ} (i : Fin N) :
    MeasurableSet (sourceTapeBad prior mesh s a c ε z cache query i) := by
  apply measurableSet_lt measurable_const
  apply Measurable.norm
  apply (measurable_sourceTapeValue mesh s a z cache hz hc query hq i.val).sub
  exact (SqrtDiffusion.Channel.measurable_posteriorMean prior).comp
    (measurable_const.prodMk ((measurable_sourceFiniteTapePosition mesh s a z cache hz hc query hq i.val).comp measurable_fst))

omit [MeasurableSpace X] in
/-- Actual error event equals failure of the literal source node-accuracy
predicate on the full source program, before any probability estimate. -/
theorem sourceTapeBad_iff_not_accurate (prior : Measure E) [IsProbabilityMeasure prior]
    (mesh : NodalMesh r) (s a c ε : ℝ) (z cache : X → E) (query : ℝ → E → E)
    {N : ℕ} (i : Fin N) (p : X×(Fin N → E)) :
    p∈tapeFailure (sourceTapeBad prior mesh s a c ε z cache query) i.val ↔
      ¬sourceNodeAccurate mesh s c ε (z p.1) (cache p.1)
        (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
        (SqrtDiffusion.Channel.posteriorMean prior) (mesh.startup+i.val) := by
  simp only [tapeFailure,i.isLt,dite_true,Set.mem_preimage,sourceTapeBad,Set.mem_ofPred_eq,sourceTapeValue]
  rw [sourceFiniteTapePosition_eq_actual]
  simp only [sourceNodeAccurate,sourceGaussianValue,Nat.add_sub_cancel_left,sourceFiniteNoise,i.isLt,dite_true]
  change 2*c*ε<‖_‖ ↔ ¬‖_‖≤2*c*ε
  exact lt_iff_not_ge

/-- The anchor's actual numerical accuracy event on the initial state. -/
def sourceTapeStart (prior : Measure E) [IsProbabilityMeasure prior] (s c ε : ℝ)
    (z cache : X → E) : Set X :=
  {x | ‖cache x-SqrtDiffusion.Channel.posteriorMean prior s (z x)‖≤c*ε}

theorem measurableSet_sourceTapeStart (prior : Measure E) [IsProbabilityMeasure prior]
    (s c ε : ℝ) (z cache : X → E) (hz : Measurable z) (hc : Measurable cache) :
    MeasurableSet (sourceTapeStart prior s c ε z cache) :=
  measurableSet_le (hc.sub ((SqrtDiffusion.Channel.measurable_posteriorMean prior).comp
    (measurable_const.prodMk hz))).norm measurable_const

omit [MeasurableSpace X] in
/-- Earlier finite tape successes imply exactly source accuracy before the
current physical node, with no accuracy test at that node. -/
theorem sourceTape_preceding_accurate (prior : Measure E) [IsProbabilityMeasure prior]
    (mesh : NodalMesh r) (s a c ε : ℝ) (z cache : X → E) (query : ℝ → E → E)
    {N : ℕ} (i : Fin N) (p : X×(Fin N → E))
    (hp : p∈precedingSuccess (Prod.fst ⁻¹' sourceTapeStart prior s c ε z cache)
      (tapeFailure (sourceTapeBad prior mesh s a c ε z cache query)) i.val) :
    sourceAccurateBefore mesh s c ε (z p.1) (cache p.1)
      (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
      (SqrtDiffusion.Channel.posteriorMean prior) (mesh.startup+i.val) := by
  refine ⟨hp.1,?_⟩
  intro k hk hki
  let j : Fin N := ⟨k-mesh.startup,by omega⟩
  have hji : j.val < i.val := by dsimp only [j]; omega
  have he : mesh.startup+j.val=k := by dsimp only [j]; omega
  have hn := hp.2 j.val hji
  have ha : sourceNodeAccurate mesh s c ε (z p.1) (cache p.1)
      (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
      (SqrtDiffusion.Channel.posteriorMean prior) (mesh.startup+j.val) := by
    by_contra hnot
    exact hn ((sourceTapeBad_iff_not_accurate prior mesh s a c ε z cache query j p).2 hnot)
  simpa only [he] using ha

omit [MeasurableSpace X] in
/-- All actual source queries are accurate iff the anchor and exactly the
N real finite tape node tests pass. No startup coordinates are counted. -/
theorem sourceTape_accuracy_iff (prior : Measure E) [IsProbabilityMeasure prior]
    (mesh : NodalMesh r) (s a c ε : ℝ) (z cache : X → E) (query : ℝ → E → E)
    {N : ℕ} (p : X×(Fin N → E)) :
    sourceAccurateBefore mesh s c ε (z p.1) (cache p.1)
      (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
      (SqrtDiffusion.Channel.posteriorMean prior) (mesh.startup+N) ↔
      p.1∈sourceTapeStart prior s c ε z cache ∧
      ∀ j : Fin N,p∉tapeFailure (sourceTapeBad prior mesh s a c ε z cache query) j.val := by
  constructor
  · intro hp
    refine ⟨hp.1,?_⟩
    intro j hbad
    have ha := hp.2 (mesh.startup+j.val) (Nat.le_add_right _ _) (by omega)
    exact ((sourceTapeBad_iff_not_accurate prior mesh s a c ε z cache query j p).1 hbad) ha
  · rintro ⟨hc,hall⟩
    refine ⟨hc,?_⟩
    intro k hk hki
    let j : Fin N := ⟨k-mesh.startup,by omega⟩
    have he : mesh.startup+j.val=k := by dsimp only [j]; omega
    have ha : sourceNodeAccurate mesh s c ε (z p.1) (cache p.1)
        (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
        (SqrtDiffusion.Channel.posteriorMean prior) (mesh.startup+j.val) := by
      by_contra hnot
      exact hall j ((sourceTapeBad_iff_not_accurate prior mesh s a c ε z cache query j p).2 hnot)
    simpa only [he] using ha

end SqrtDiffusion.CurrentUpper
