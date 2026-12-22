import SqrtDiffusion.CurrentMatching.KernelParameterLaws

/-! Canonical jointly measurable public stopped laws and public count as
functions of exogenous data. No uniform oracle-dependent null event is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]
  [Nonempty Q] [Nonempty O] [StandardBorelSpace (O ⊕ Q)]

theorem parameterStoppedKernel_public (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => F (p,u)) = κ p)
    (q₀ : Q) (o₀ : O) (f : Q → R) (hf : Measurable f) (l : L) :
    parameterStoppedKernel F hF q₀ o₀ f hf l = publicOutputLaw κ l f hf := by
  rw [parameterStoppedKernel_apply,stoppedOutputMeasure_eq_publicOutputLaw κ F hF hrep]

theorem exists_publicOutputKernel (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (f : Q → R) (hf : Measurable f) : ∃ K : Kernel L O, ∀ l, K l = publicOutputLaw κ l f hf := by
  obtain ⟨F,hF,hrep⟩ := exists_policy_randomization κ
  let q₀ : Q := Classical.ofNonempty
  let o₀ : O := Classical.ofNonempty
  exact ⟨parameterStoppedKernel F hF q₀ o₀ f hf,parameterStoppedKernel_public κ F hF hrep q₀ o₀ f hf⟩

def publicOutputKernel (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (f : Q → R) (hf : Measurable f) : Kernel L O := (exists_publicOutputKernel κ f hf).choose

theorem publicOutputKernel_apply (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (f : Q → R) (hf : Measurable f) (l : L) :
    publicOutputKernel κ f hf l = publicOutputLaw κ l f hf :=
  (exists_publicOutputKernel κ f hf).choose_spec l

theorem measurable_publicQueryCount (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (f : Q → R) (hf : Measurable f) : Measurable (fun l => publicQueryCount κ l f) := by
  obtain ⟨F,hF,hrep⟩ := exists_policy_randomization κ
  let q₀ : Q := Classical.ofNonempty
  let o₀ : O := Classical.ofNonempty
  have he : (fun l => publicQueryCount κ l f) =
      fun l => ∫⁻ w, (parameterizedAlgorithm F hF q₀ o₀).queryCount f (l,w) ∂tapeLaw := by
    funext l
    simpa only [parameterized_count] using (queryCount_law κ F hF hrep q₀ o₀ l f hf).symm
  rw [he]
  exact (measurable_parameterCount F hF q₀ o₀ f hf).lintegral_prod_right'

theorem parameterResultKernel_public_of_termination
    (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => F (p,u)) = κ p)
    (q₀ : Q) (o₀ : O) (f : Q → R) (hf : Measurable f) (l : L)
    (ht : publicOutputProbability κ l f Set.univ = 1) :
    parameterResultKernel F hF q₀ o₀ f l = publicOutputKernel κ f hf l := by
  have hhalt := (public_termination_iff κ F hF hrep q₀ o₀ l f hf).mp ht
  have he := stoppedOutputMeasure_eq_publicOutputLaw κ F hF hrep q₀ o₀ l f hf
  have hrestrict : tapeLaw.restrict {w | (algorithm F hF q₀ o₀ l).Halts f w} = tapeLaw :=
    Measure.restrict_eq_self_of_ae_mem (s:={w | (algorithm F hF q₀ o₀ l).Halts f w}) hhalt
  rw [stoppedOutputMeasure,hrestrict] at he
  rw [parameterResultKernel_apply F hF q₀ o₀ f hf,publicOutputKernel_apply κ f hf]
  exact he

end SqrtDiffusion.CurrentMatching.KernelCompiler
