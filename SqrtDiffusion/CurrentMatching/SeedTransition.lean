import SqrtDiffusion.CurrentMatching.SeedLift

/-! Absorbing private transitions commute with the public policy and the
updated conditional seed lift. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.SeedDisintegration
open KernelCompiler
variable {Ω Q R O : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

def privateStep (B : History Q R × Ω → O ⊕ Q) (f : Q → R) :
    PrivateState Ω Q R O → PrivateState Ω Q R O :=
  Sum.elim Sum.inl (fun p => privateReadout f p.1 (B p) p.2)

theorem measurable_privateStep (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (f : Q → R) (hf : Measurable f) : Measurable (privateStep B f) :=
  measurable_inl.sumElim ((measurable_privateReadout f hf).comp (measurable_id.prodMk hB))

def privateKernel (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (f : Q → R) (hf : Measurable f) : Kernel (PrivateState Ω Q R O) (PrivateState Ω Q R O) :=
  Kernel.deterministic (privateStep B f) (measurable_privateStep B hB f hf)

def unitPolicy (κ : Kernel (History Q R) (O ⊕ Q)) :
    Kernel (Unit × History Q R) (O ⊕ Q) := κ.comap Prod.snd measurable_snd

instance (κ : Kernel (History Q R) (O ⊕ Q)) [IsMarkovKernel κ] : IsMarkovKernel (unitPolicy κ) := by
  unfold unitPolicy
  infer_instance

def projectState : PrivateState Ω Q R O → State Q R O := Sum.map id Prod.fst

theorem measurable_projectState : Measurable (projectState : PrivateState Ω Q R O → State Q R O) :=
  measurable_id.sumMap measurable_fst

theorem project_liftSeed (σ : Kernel (History Q R) Ω) [IsMarkovKernel σ] :
    (liftSeed (O:=O) σ).map projectState = Kernel.id := by
  classical
  ext st s hs
  rw [Kernel.map_apply' _ measurable_projectState _ hs]
  cases st with
  | inl o =>
    change Measure.dirac (.inl o : PrivateState Ω Q R O) (projectState ⁻¹' s) = Kernel.id (.inl o) s
    rw [Kernel.id_apply,Measure.dirac_apply' _ (measurable_projectState hs),Measure.dirac_apply' _ hs]
    rfl
  | inr h =>
    have hm : Measurable (fun w : Ω => (.inr (h,w) : PrivateState Ω Q R O)) :=
      measurable_inr.comp measurable_prodMk_left
    rw [liftSeed_active,Measure.map_apply hm
      (measurable_projectState hs),Kernel.id_apply,Measure.dirac_apply' _ hs]
    have he : (fun w : Ω => (.inr (h,w) : PrivateState Ω Q R O)) ⁻¹' (projectState ⁻¹' s) =
        if (.inr h : State Q R O) ∈ s then Set.univ else ∅ := by
      ext w
      simp [projectState]
    rw [he]
    split_ifs <;> simp_all [Set.indicator]

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace (O ⊕ Q)]

/-- One full absorbing transition, including stopped output branches. -/
theorem step_lift_commutation
    (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (σ : Kernel (History Q R) Ω) [IsMarkovKernel σ] (q₀ : Q) (r₀ : R)
    (f : Q → R) (hf : Measurable f) :
    privateKernel B hB f hf ∘ₖ liftSeed σ =
      liftSeed (nextSeedKernel B hB σ q₀ r₀) ∘ₖ
        publicStep (unitPolicy (actionSeedJoint B hB σ).fst) () f := by
  rw [privateKernel,Kernel.deterministic_comp_eq_map]
  have hat (st : State Q R O) :
      ((liftSeed σ) st).map (privateStep B f) =
        liftSeed (nextSeedKernel B hB σ q₀ r₀) ∘ₘ
          publicStep (unitPolicy (actionSeedJoint B hB σ).fst) () f st := by
    cases st with
    | inl o =>
      change (Measure.dirac (.inl o : PrivateState Ω Q R O)).map (privateStep B f) =
        (Measure.dirac (.inl o : State Q R O)).bind (liftSeed (nextSeedKernel B hB σ q₀ r₀))
      rw [Measure.map_dirac' (measurable_privateStep B hB f hf),Measure.dirac_bind (liftSeed _).measurable]
      rfl
    | inr h =>
      have hm : Measurable (fun w : Ω => (.inr (h,w) : PrivateState Ω Q R O)) :=
        measurable_inr.comp measurable_prodMk_left
      rw [liftSeed_active,Measure.map_map (measurable_privateStep B hB f hf) hm,
        publicStep_active _ () f hf h]
      change (σ h).map (fun w => privateReadout f h (B (h,w)) w) =
        liftSeed (nextSeedKernel B hB σ q₀ r₀) ∘ₘ
          (((actionSeedJoint B hB σ).fst h).map (activeReadout f h))
      exact (active_lift_commutation B hB σ q₀ r₀ f hf h).symm
  ext st s hs
  rw [Kernel.map_apply _ (measurable_privateStep B hB f hf),Kernel.comp_apply]
  exact congrArg (fun ν => ν s) (hat st)

end SqrtDiffusion.CurrentMatching.SeedDisintegration
