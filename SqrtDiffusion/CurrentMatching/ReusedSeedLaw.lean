import SqrtDiffusion.CurrentMatching.SeedHistoryLaw
import SqrtDiffusion.CurrentMatching.AlgorithmHistory
import SqrtDiffusion.CurrentMatching.KernelModel

/-! Exact public finite-history laws, actual counts, and stopped outputs for
arbitrary standard-Borel private randomness reused across oracle evaluations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.SeedDisintegration
open KernelCompiler
variable {Ω Q R O : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace (O ⊕ Q)]

def algorithmPolicy (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) : Kernel (History Q R) (O ⊕ Q) :=
  policy (actionFromAlgorithm A q₀ r₀) (measurable_actionFromAlgorithm A q₀ r₀) μ q₀ r₀

instance (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) : IsMarkovKernel (algorithmPolicy A μ q₀ r₀) := by
  unfold algorithmPolicy
  infer_instance

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace (O ⊕ Q)] in
theorem privateRun_law (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) (f : Q → R) (hf : Measurable f) (n : ℕ) :
    μ.map (fun w => privateRun B f w n) = privateStages B hB μ f hf n := by
  induction n with
  | zero =>
    rw [privateStages,pow_zero]
    change privateInitial μ = Kernel.id ∘ₘ privateInitial μ
    exact Measure.id_comp.symm
  | succ n ih =>
    have hp : privateStages B hB μ f hf (n+1) = privateKernel B hB f hf ∘ₘ
        privateStages B hB μ f hf n := by
      rw [privateStages,privateStages,pow_succ']
      change (privateKernel B hB f hf ∘ₖ (privateKernel B hB f hf ^ n)) ∘ₘ privateInitial μ = _
      exact Measure.comp_assoc.symm
    rw [hp,privateKernel,Measure.deterministic_comp_eq_map (measurable_privateStep B hB f hf)]
    rw [← ih,Measure.map_map (measurable_privateStep B hB f hf) (measurable_privateRun B hB f hf n)]
    rfl

theorem algorithm_history_law (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (f : Q → R) (hf : Measurable f) (n : ℕ) :
    μ.map (fun w => projectState (privateRun (actionFromAlgorithm A q₀ r₀) f w n)) =
      (publicStep (unitPolicy (algorithmPolicy A μ q₀ r₀)) () f ^ n) (.inr []) := by
  change μ.map (projectState ∘ (fun w => privateRun (actionFromAlgorithm A q₀ r₀) f w n)) = _
  rw [← Measure.map_map measurable_projectState
    (measurable_privateRun _ (measurable_actionFromAlgorithm A q₀ r₀) f hf n),
    privateRun_law _ (measurable_actionFromAlgorithm A q₀ r₀) μ f hf n]
  exact projected_privateStages_law _ (measurable_actionFromAlgorithm A q₀ r₀) μ q₀ r₀ f hf n

theorem algorithm_count_law (A : DiffusionLower.Algorithm Ω Q R O) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (f : Q → R) (hf : Measurable f) :
    (∫⁻ w, A.queryCount f w ∂μ) = publicQueryCount (unitPolicy (algorithmPolicy A μ q₀ r₀)) () f := by
  classical
  have hm (n : ℕ) : Measurable (fun w : Ω => if A.Active f w n then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite (A.measurableSet_active' hf n) measurable_const
  change (∫⁻ w, ∑' n : ℕ, if A.Active f w n then (1 : ℝ≥0∞) else 0 ∂μ) = _
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  unfold publicQueryCount
  apply tsum_congr
  intro n
  have hs : MeasurableSet (Set.range (Sum.inr : History Q R → State Q R O)) := measurableSet_range_inr
  have hstate : Measurable (fun w : Ω => projectState
      (privateRun (actionFromAlgorithm A q₀ r₀) f w (n+1))) :=
    measurable_projectState.comp (measurable_privateRun _ (measurable_actionFromAlgorithm A q₀ r₀) f hf (n+1))
  rw [← algorithm_history_law A μ q₀ r₀ f hf (n+1),Measure.map_apply hstate hs]
  have heq : (fun w : Ω => if A.Active f w n then (1 : ℝ≥0∞) else 0) =
      ((fun w => projectState (privateRun (actionFromAlgorithm A q₀ r₀) f w (n+1))) ⁻¹' Set.range Sum.inr).indicator
        (fun _ : Ω => (1 : ℝ≥0∞)) := by
    funext w
    simp only [Set.indicator,Set.mem_preimage]
    rw [active_iff_privateRun A q₀ r₀ f w n]
  rw [heq,lintegral_indicator (hstate hs)]
  simp

end SqrtDiffusion.CurrentMatching.SeedDisintegration
