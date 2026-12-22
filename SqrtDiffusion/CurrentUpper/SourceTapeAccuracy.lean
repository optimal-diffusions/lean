import SqrtDiffusion.CurrentUpper.SourceTapeErrors

/-! The literal source query-accuracy failure is bounded through numerical
pre-draw gates, with no measurability assumption on the regular-start set. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal BigOperators
variable {X : Type*} [MeasurableSpace X] {ι : Type} [Fintype ι] {r : ℕ}
local notation "E" => EuclideanSpace ℝ ι

/-- Exact first-error bridge for the startup-free source execution. The
remaining premises are numerical gate cover and single-node error budgets,
which can be checked without the regularity predicate being measurable. -/
theorem source_query_accuracy_from_numerical_gates
    (μ : Measure X) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
    (mesh : NodalMesh r) (s a c ε : ℝ) (z cache : X → E) (hz : Measurable z) (hc : Measurable cache)
    (query : ℝ → E → E) (hq : ∀ u,Measurable (query u)) {N : ℕ}
    (good : Set (X×(Fin N → E)))
    (gate : ∀ i : Fin N,Set (X×(Fin i.val → E))) (hgate : ∀ i,MeasurableSet (gate i))
    (budget : Fin N → ℝ≥0∞)
    (hcover : ∀ (i : Fin N) (p : X×(Fin N → E)),p∈good →
      sourceAccurateBefore mesh s c ε (z p.1) (cache p.1)
        (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
        (SqrtDiffusion.Channel.posteriorMean prior) (mesh.startup+i.val) →
        (tapeNode i p).1∈gate i)
    (hbudget : ∀ i : Fin N,
      (((μ.prod (Measure.pi fun _ : Fin i.val => stdGaussian E)).restrict (gate i)).prod (stdGaussian E))
        (sourceTapeBad prior mesh s a c ε z cache query i)≤budget i) :
    (μ.prod (Measure.pi fun _ : Fin N => stdGaussian E))
      (good∩{p | ¬sourceAccurateBefore mesh s c ε (z p.1) (cache p.1)
        (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
        (SqrtDiffusion.Channel.posteriorMean prior) (mesh.startup+N)})≤
      μ (sourceTapeStart prior s c ε z cache)ᶜ+∑ i,budget i := by
  classical
  let start := sourceTapeStart prior s c ε z cache
  let bad := sourceTapeBad prior mesh s a c ε z cache query (N:=N)
  have hsource := source_first_failure_numerical_gates μ (stdGaussian E) good start
    (measurableSet_sourceTapeStart prior s c ε z cache hz hc) bad
    (measurableSet_sourceTapeBad prior mesh s a c ε z cache hz hc query hq) gate hgate budget
    (fun i p hp => hcover i p hp.1.1 (sourceTape_preceding_accurate prior mesh s a c ε z cache query i p
      ⟨hp.1.2,hp.2⟩)) hbudget
  have heq : good∩{p | ¬sourceAccurateBefore mesh s c ε (z p.1) (cache p.1)
      (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
      (SqrtDiffusion.Channel.posteriorMean prior) (mesh.startup+N)}=
      good∩(Prod.fst ⁻¹' startᶜ ∪ ⋃ i : Fin N,tapeFailure bad i.val) := by
    ext p
    rw [Set.mem_inter_iff,Set.mem_inter_iff]
    apply and_congr_right
    intro _
    simp only [Set.mem_ofPred_eq,sourceTape_accuracy_iff,Set.mem_union,Set.mem_preimage,
      Set.mem_compl_iff,Set.mem_iUnion,not_and_or,not_forall,not_not,start,bad]
  rw [heq]
  exact hsource

end SqrtDiffusion.CurrentUpper
