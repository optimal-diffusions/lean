import SqrtDiffusion.CurrentMatching.KernelOutputLaw

/-! Public history policies and their exact private-seed realization.
The public stopped law is characterized by the increasing finite absorbed
output laws, independently of the chosen measurable randomization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

theorem exists_publicOutputLaw [Nonempty Q] [Nonempty O] [StandardBorelSpace (O ⊕ Q)]
    (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) (hf : Measurable f) :
    ∃ μ : Measure O, ∀ s : Set O, MeasurableSet s → μ s = publicOutputProbability κ l f s := by
  obtain ⟨F,hF,hrep⟩ := exists_policy_randomization κ
  exact ⟨stoppedOutputMeasure F hF (Classical.ofNonempty) (Classical.ofNonempty) l f,
    stoppedOutputMeasure_apply κ F hF hrep _ _ l f hf⟩

/-- The unique public stopped-output measure. Its measurable-set evaluations
are the suprema of the original finite absorbed output probabilities. -/
def publicOutputLaw [Nonempty Q] [Nonempty O] [StandardBorelSpace (O ⊕ Q)]
    (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) (hf : Measurable f) : Measure O :=
  (exists_publicOutputLaw κ l f hf).choose

theorem publicOutputLaw_apply [Nonempty Q] [Nonempty O] [StandardBorelSpace (O ⊕ Q)]
    (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) (hf : Measurable f) (s : Set O) (hs : MeasurableSet s) :
    publicOutputLaw κ l f hf s = publicOutputProbability κ l f s :=
  (exists_publicOutputLaw κ l f hf).choose_spec s hs

theorem stoppedOutputMeasure_eq_publicOutputLaw
    [Nonempty Q] [Nonempty O] [StandardBorelSpace (O ⊕ Q)]
    (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => F (p,u)) = κ p)
    (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (hf : Measurable f) :
    stoppedOutputMeasure F hF q₀ o₀ l f = publicOutputLaw κ l f hf := by
  ext s hs
  rw [stoppedOutputMeasure_apply κ F hF hrep q₀ o₀ l f hf s hs,
    publicOutputLaw_apply κ l f hf s hs]

theorem public_termination_iff [Nonempty Q] [Nonempty O] [StandardBorelSpace (O ⊕ Q)]
    (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => F (p,u)) = κ p)
    (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (hf : Measurable f) :
    publicOutputProbability κ l f Set.univ = 1 ↔
      ∀ᵐ w ∂tapeLaw, (algorithm F hF q₀ o₀ l).Halts f w := by
  rw [← stoppedOutputMeasure_apply κ F hF hrep q₀ o₀ l f hf Set.univ MeasurableSet.univ,
    stoppedOutputMeasure_univ F hF q₀ o₀ l f hf]
  exact (mem_ae_iff_prob_eq_one ((algorithm F hF q₀ o₀ l).measurableSet_halts' hf)).symm

/-- A single private algorithm family, fixed before the unknown measurable
field, realizes every original public history policy. It preserves the stopped
law, expected true query count, and exact termination probability. The label
may contain arbitrary measurable offline or fresh initial data. -/
theorem exists_law_count_preserving_algorithm
    [Nonempty Q] [Nonempty O] [StandardBorelSpace (O ⊕ Q)]
    (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ] :
    ∃ A : L → DiffusionLower.Algorithm Tape Q R O,
      ∀ (l : L) (f : Q → R) (hf : Measurable f),
        (tapeLaw.restrict {w | (A l).Halts f w}).map ((A l).result f) = publicOutputLaw κ l f hf ∧
        (∫⁻ w, (A l).queryCount f w ∂tapeLaw) = publicQueryCount κ l f ∧
        (publicOutputProbability κ l f Set.univ = 1 ↔ ∀ᵐ w ∂tapeLaw, (A l).Halts f w) ∧
        (publicOutputProbability κ l f Set.univ = 1 →
          tapeLaw.map ((A l).result f) = publicOutputLaw κ l f hf) := by
  obtain ⟨F,hF,hrep⟩ := exists_policy_randomization κ
  let q₀ : Q := Classical.ofNonempty
  let o₀ : O := Classical.ofNonempty
  refine ⟨algorithm F hF q₀ o₀,fun l f hf => ?_⟩
  have hout := stoppedOutputMeasure_eq_publicOutputLaw κ F hF hrep q₀ o₀ l f hf
  have hterm := public_termination_iff κ F hF hrep q₀ o₀ l f hf
  refine ⟨hout,queryCount_law κ F hF hrep q₀ o₀ l f hf,hterm,?_⟩
  intro hh
  change stoppedOutputMeasure F hF q₀ o₀ l f = _ at hout
  have hrestrict : tapeLaw.restrict {w | (algorithm F hF q₀ o₀ l).Halts f w} = tapeLaw :=
    Measure.restrict_eq_self_of_ae_mem (s:={w | (algorithm F hF q₀ o₀ l).Halts f w}) (hterm.mp hh)
  rw [stoppedOutputMeasure,hrestrict] at hout
  exact hout

end SqrtDiffusion.CurrentMatching.KernelCompiler
