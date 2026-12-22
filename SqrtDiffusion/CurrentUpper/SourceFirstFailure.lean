import SqrtDiffusion.CurrentUpper.SourceFiniteTape

/-! Measurable numerical prefix enlargements suffice for first errors on
an arbitrary regular-start set; regularity itself need not be measurable. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal BigOperators
variable {X Noise : Type*} [MeasurableSpace X] [MeasurableSpace Noise]

/-- First-error aggregation on an arbitrary good set. Every probabilistic
bound uses a measurable pre-draw numerical gate and fresh independent noise.
The good set and its regularity predicate have no measurability premise. -/
theorem source_first_failure_numerical_gates
    (μ : Measure X) [IsFiniteMeasure μ] (γ : Measure Noise) [IsProbabilityMeasure γ]
    {N : ℕ} (good : Set (X×(Fin N → Noise))) (start : Set X) (hstart : MeasurableSet start)
    (bad : ∀ i : Fin N,Set ((X×(Fin i.val → Noise))×Noise)) (hbad : ∀ i,MeasurableSet (bad i))
    (gate : ∀ i : Fin N,Set (X×(Fin i.val → Noise))) (hgate : ∀ i,MeasurableSet (gate i))
    (budget : Fin N → ℝ≥0∞)
    (hcover : ∀ i : Fin N,precedingSuccess (good∩Prod.fst ⁻¹' start) (tapeFailure bad) i.val ⊆
      (Prod.fst ∘ tapeNode i) ⁻¹' gate i)
    (hbudget : ∀ i : Fin N,(((μ.prod (Measure.pi fun _ : Fin i.val => γ)).restrict (gate i)).prod γ) (bad i)≤budget i) :
    (μ.prod (Measure.pi fun _ : Fin N => γ))
      (good∩(Prod.fst ⁻¹' startᶜ ∪ ⋃ i : Fin N,tapeFailure bad i.val))≤μ startᶜ+∑ i,budget i := by
  let P := μ.prod (Measure.pi fun _ : Fin N => γ)
  have hfirst : P ((good∩Prod.fst ⁻¹' start)∩⋃ i : Fin N,tapeFailure bad i.val)≤∑ i,budget i := by
    apply measure_failure_le_of_first P _ _ N budget
    intro i
    have hsub : firstFailureAt (good∩Prod.fst ⁻¹' start) (tapeFailure bad) i.val ⊆
        (tapeNode i ⁻¹' bad i)∩((Prod.fst ∘ tapeNode i) ⁻¹' gate i) := by
      intro p hp
      refine ⟨?_,hcover i hp.1⟩
      simpa only [tapeFailure,i.isLt,dite_true] using hp.2
    refine (measure_mono hsub).trans (le_trans ?_ (hbudget i))
    have hmap := tapeNode_map_restrict μ γ i (gate i) (hgate i)
    rw [← hmap,Measure.map_apply (measurePreserving_tapeNode μ γ i).measurable (hbad i),
      Measure.restrict_apply ((measurePreserving_tapeNode μ γ i).measurable (hbad i))]
  have hsub : good∩(Prod.fst ⁻¹' startᶜ ∪ ⋃ i : Fin N,tapeFailure bad i.val) ⊆
      Prod.fst ⁻¹' startᶜ ∪ ((good∩Prod.fst ⁻¹' start)∩⋃ i : Fin N,tapeFailure bad i.val) := by
    rintro p ⟨hg,hp⟩
    by_cases hs : p.1∈start
    · rcases hp with hb | hb
      · exact (hb hs).elim
      · exact Or.inr ⟨⟨hg,hs⟩,hb⟩
    · exact Or.inl hs
  have hmass : P (Prod.fst ⁻¹' startᶜ)=μ startᶜ := by
    rw [← Measure.map_apply measurable_fst hstart.compl,Measure.map_fst_prod,measure_univ,one_smul]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hmass.le hfirst))

end SqrtDiffusion.CurrentUpper
