import SqrtDiffusion.CurrentMatching.ReusedSeedLaw

/-! The reused-seed inverse preserves the actual stopped law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.SeedDisintegration
open KernelCompiler
variable {Ω Q R O : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace (O ⊕ Q)]

omit [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace (O ⊕ Q)] in
theorem projectRun_stopped_add (B : History Q R × Ω → O ⊕ Q) (f : Q → R) (w : Ω)
    {n : ℕ} {o : O} (hn : projectState (privateRun B f w n) = .inl o) (k : ℕ) :
    projectState (privateRun B f w (n+k)) = .inl o := by
  cases hp : privateRun B f w n with
  | inl o' =>
    have he : o' = o := by simpa only [hp,projectState,Sum.map_inl,id_eq,Sum.inl.injEq] using hn
    rw [privateRun_stopped_add B f w hp k]
    exact congrArg Sum.inl he
  | inr p => simp [hp,projectState] at hn

def algorithmStoppedOutput (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω) (f : Q → R) : Measure O :=
  (μ.restrict {w | A.Halts f w}).map (A.result f)

theorem algorithm_stoppedOutput_apply (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (f : Q → R) (hf : Measurable f)
    (s : Set O) (hs : MeasurableSet s) :
    algorithmStoppedOutput A μ f s =
      publicOutputProbability (unitPolicy (algorithmPolicy A μ q₀ r₀)) () f s := by
  let B := actionFromAlgorithm A q₀ r₀
  have hstate (n : ℕ) : Measurable (fun w : Ω => projectState (privateRun B f w n)) :=
    measurable_projectState.comp (measurable_privateRun B (measurable_actionFromAlgorithm A q₀ r₀) f hf n)
  let E : ℕ → Set Ω := fun n => (fun w => projectState (privateRun B f w (n+1))) ⁻¹' (Sum.inl '' s)
  have hmono : Monotone E := by
    intro i j hij w hw
    obtain ⟨o,hos,ho⟩ := hw
    refine ⟨o,hos,?_⟩
    have hh := projectRun_stopped_add B f w ho.symm (j-i)
    have hn : i+1+(j-i) = j+1 := by omega
    rw [hn] at hh
    exact hh.symm
  have hunion : ⋃ n, E n = {w | A.result f w ∈ s} ∩ {w | A.Halts f w} := by
    ext w
    simpa only [E,B,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage,and_comm] using
      privateRun_output_iff A q₀ r₀ f w s
  rw [algorithmStoppedOutput,Measure.map_apply (A.measurable_result' hf) hs,
    Measure.restrict_apply ((A.measurable_result' hf) hs)]
  change μ ({w | A.result f w ∈ s} ∩ {w | A.Halts f w}) = _
  rw [← hunion,hmono.measure_iUnion]
  unfold publicOutputProbability
  congr 1
  funext n
  rw [← algorithm_history_law A μ q₀ r₀ f hf (n+1),Measure.map_apply (hstate (n+1)) hs.inl_image]

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace (O ⊕ Q)] in
theorem algorithm_stoppedOutput_univ (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω)
    (f : Q → R) (hf : Measurable f) :
    algorithmStoppedOutput A μ f Set.univ = μ {w | A.Halts f w} := by
  rw [algorithmStoppedOutput,Measure.map_apply (A.measurable_result' hf) MeasurableSet.univ]
  simp

theorem algorithm_public_termination_iff (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (f : Q → R) (hf : Measurable f) :
    publicOutputProbability (unitPolicy (algorithmPolicy A μ q₀ r₀)) () f Set.univ = 1 ↔
      ∀ᵐ w ∂μ, A.Halts f w := by
  rw [← algorithm_stoppedOutput_apply A μ q₀ r₀ f hf Set.univ MeasurableSet.univ,
    algorithm_stoppedOutput_univ A μ f hf]
  exact (mem_ae_iff_prob_eq_one (A.measurableSet_halts' hf)).symm

theorem algorithm_stoppedOutput_law [Nonempty Q] [Nonempty O]
    (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (f : Q → R) (hf : Measurable f) :
    algorithmStoppedOutput A μ f = publicOutputLaw (unitPolicy (algorithmPolicy A μ q₀ r₀)) () f hf := by
  ext s hs
  rw [algorithm_stoppedOutput_apply A μ q₀ r₀ f hf s hs,
    publicOutputLaw_apply _ () f hf s hs]

theorem algorithm_output_law [Nonempty Q] [Nonempty O]
    (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (f : Q → R) (hf : Measurable f)
    (ht : ∀ᵐ w ∂μ, A.Halts f w) :
    μ.map (A.result f) = publicOutputLaw (unitPolicy (algorithmPolicy A μ q₀ r₀)) () f hf := by
  have hout := algorithm_stoppedOutput_law A μ q₀ r₀ f hf
  have hrestrict : μ.restrict {w | A.Halts f w} = μ :=
    Measure.restrict_eq_self_of_ae_mem (s:={w | A.Halts f w}) ht
  rw [algorithmStoppedOutput,hrestrict] at hout
  exact hout

end SqrtDiffusion.CurrentMatching.SeedDisintegration
