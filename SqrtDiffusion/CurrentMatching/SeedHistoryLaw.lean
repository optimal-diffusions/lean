import SqrtDiffusion.CurrentMatching.DepthPolicy

/-! Finite chronological history laws of the reused-seed inverse. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
namespace SqrtDiffusion.CurrentMatching.SeedDisintegration
open KernelCompiler SqrtDiffusion.Algorithm.Execution
variable {Ω Q R O : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace (O ⊕ Q)]

instance seedKernels_markov (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (n : ℕ) :
    IsMarkovKernel (seedKernels B hB μ q₀ r₀ n).val :=
  (seedKernels B hB μ q₀ r₀ n).property

def publicStages (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R)
    (f : Q → R) : ℕ → Measure (State Q R O)
  | 0 => Measure.dirac (.inr [])
  | n+1 => publicStep (unitPolicy (policyAt B hB μ q₀ r₀ n)) () f ∘ₘ
      publicStages B hB μ q₀ r₀ f n

def privateInitial (μ : Measure Ω) : Measure (PrivateState Ω Q R O) :=
  μ.map (fun w => .inr ([],w))

def privateStages (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) (f : Q → R) (hf : Measurable f) (n : ℕ) : Measure (PrivateState Ω Q R O) :=
  (privateKernel B hB f hf ^ n) ∘ₘ privateInitial μ

theorem lifted_history_law (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R)
    (f : Q → R) (hf : Measurable f) (n : ℕ) :
    privateStages B hB μ f hf n =
      liftSeed (seedKernels B hB μ q₀ r₀ n).val ∘ₘ publicStages B hB μ q₀ r₀ f n := by
  induction n with
  | zero =>
    rw [privateStages,pow_zero]
    change Kernel.id ∘ₘ privateInitial μ = _
    rw [Measure.id_comp,publicStages]
    change privateInitial μ = (Measure.dirac (.inr [] : State Q R O)).bind
      (liftSeed (Kernel.const _ μ))
    rw [Measure.dirac_bind (liftSeed _).measurable,liftSeed_active,Kernel.const_apply]
    rfl
  | succ n ih =>
    have hp : privateStages B hB μ f hf (n+1) = privateKernel B hB f hf ∘ₘ
        privateStages B hB μ f hf n := by
      rw [privateStages,privateStages,pow_succ']
      change (privateKernel B hB f hf ∘ₖ (privateKernel B hB f hf ^ n)) ∘ₘ privateInitial μ = _
      exact (Measure.comp_assoc).symm
    rw [hp,ih,Measure.comp_assoc,step_lift_commutation B hB _ q₀ r₀ f hf,← Measure.comp_assoc]
    rfl

theorem publicStages_eq_depthStages (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) (f : Q → R) (n : ℕ) :
    publicStages B hB μ q₀ r₀ f n = depthStages (policyAt B hB μ q₀ r₀) f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [publicStages,depthStages,ih]

theorem policy_eq_depthPolicy (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R) :
    policy B hB μ q₀ r₀ = depthPolicy (policyAt B hB μ q₀ r₀) := by
  ext h s hs
  rfl

theorem publicStages_eq_pow (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R)
    (f : Q → R) (hf : Measurable f) (n : ℕ) :
    publicStages B hB μ q₀ r₀ f n =
      (publicStep (unitPolicy (policy B hB μ q₀ r₀)) () f ^ n) (.inr []) := by
  simpa only [publicStages_eq_depthStages,policy_eq_depthPolicy] using
    depthStages_eq_pow (policyAt B hB μ q₀ r₀) f hf n

/-- The public policy recovers every finite absorbed-history law of the
same reused private seed, simultaneously for all measurable oracle fields. -/
theorem projected_privateStages_law (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q₀ : Q) (r₀ : R)
    (f : Q → R) (hf : Measurable f) (n : ℕ) :
    (privateStages B hB μ f hf n).map projectState =
      (publicStep (unitPolicy (policy B hB μ q₀ r₀)) () f ^ n) (.inr []) := by
  rw [lifted_history_law B hB μ q₀ r₀ f hf n,Measure.map_comp _ _ measurable_projectState,
    project_liftSeed,Measure.id_comp,publicStages_eq_pow B hB μ q₀ r₀ f hf n]

end SqrtDiffusion.CurrentMatching.SeedDisintegration
