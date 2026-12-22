import SqrtDiffusion.CurrentMatching.SeedTransition

/-! A depth-indexed history policy is the same single policy selected by
the actual length of each reachable active history. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.SeedDisintegration
open KernelCompiler SqrtDiffusion.Algorithm.Execution
variable {Q R O : Type*} [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]

def depthPolicy (κ : ℕ → Kernel (History Q R) (O ⊕ Q)) : Kernel (History Q R) (O ⊕ Q) where
  toFun h := κ h.length h
  measurable' := measurable_nat_cases List.length measurable_finiteList_length
    (fun n h => κ n h) (fun n => (κ n).measurable)

instance (κ : ℕ → Kernel (History Q R) (O ⊕ Q)) [∀ n, IsMarkovKernel (κ n)] : IsMarkovKernel (depthPolicy κ) where
  isProbabilityMeasure h := by change IsProbabilityMeasure (κ h.length h); infer_instance

theorem depthPolicy_of_length (κ : ℕ → Kernel (History Q R) (O ⊕ Q)) (n : ℕ)
    (h : History Q R) (hn : h.length = n) : κ n h = depthPolicy κ h :=
  congrArg (fun k => κ k h) hn.symm

def depthStages (κ : ℕ → Kernel (History Q R) (O ⊕ Q)) [∀ n, IsMarkovKernel (κ n)]
    (f : Q → R) : ℕ → Measure (State Q R O)
  | 0 => Measure.dirac (.inr [])
  | n+1 => publicStep (unitPolicy (κ n)) () f ∘ₘ depthStages κ f n

theorem publicStep_congr_active
    (κ η : Kernel (History Q R) (O ⊕ Q)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (f : Q → R) (hf : Measurable f) (h : History Q R) (heq : κ h = η h) :
    publicStep (unitPolicy κ) () f (.inr h) = publicStep (unitPolicy η) () f (.inr h) := by
  rw [publicStep_active _ () f hf h,publicStep_active _ () f hf h]
  exact congrArg (fun ν => ν.map (activeReadout f h)) heq

theorem publicStep_stopped (κ : Kernel (History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (f : Q → R) (o : O) :
    publicStep (unitPolicy κ) () f (.inl o) = Measure.dirac (.inl o : State Q R O) := rfl

def validAt (n : ℕ) : State Q R O → Prop := Sum.elim (fun _ => True) (fun h => h.length = n)

theorem measurableSet_validAt (n : ℕ) : MeasurableSet {st : State Q R O | validAt n st} := by
  apply measurableSet_sum_iff.mpr
  exact ⟨MeasurableSet.univ,(measurable_finiteList_length.eq_const n).setOf⟩

theorem depthStages_valid (κ : ℕ → Kernel (History Q R) (O ⊕ Q)) [∀ n, IsMarkovKernel (κ n)]
    (f : Q → R) (hf : Measurable f) (n : ℕ) :
    ∀ᵐ st ∂depthStages κ f n, validAt n st := by
  induction n with
  | zero => exact (ae_dirac_iff (measurableSet_validAt 0)).mpr rfl
  | succ n ih =>
    rw [depthStages]
    apply Measure.ae_comp_of_ae_ae (measurableSet_validAt (n+1))
    filter_upwards [ih] with st hst
    cases st with
    | inl o => exact (ae_dirac_iff (measurableSet_validAt (n+1))).mpr trivial
    | inr h =>
      rw [publicStep_active _ () f hf h]
      have hm : Measurable (activeReadout (O:=O) f h) :=
        (measurable_activeReadout f hf).comp (measurable_const.prodMk measurable_id)
      rw [ae_map_iff hm.aemeasurable (measurableSet_validAt (n+1))]
      apply Filter.Eventually.of_forall
      intro a
      cases a with
      | inl o => trivial
      | inr q => simpa only [validAt,activeReadout,Sum.elim_inr,List.length_append,List.length_singleton]
          using congrArg (fun k : ℕ => k+1) hst

theorem chain_eq_pow {X : Type*} [MeasurableSpace X]
    (ν : ℕ → Measure X) (K : Kernel X X) (x : X)
    (hzero : ν 0 = Measure.dirac x) (hsucc : ∀ n, ν (n+1) = K ∘ₘ ν n) (n : ℕ) :
    ν n = (K ^ n) x := by
  induction n with
  | zero => exact hzero
  | succ n ih =>
    rw [hsucc n,ih,pow_succ']
    rfl

theorem depthStages_succ (κ : ℕ → Kernel (History Q R) (O ⊕ Q)) [∀ n, IsMarkovKernel (κ n)]
    (f : Q → R) (hf : Measurable f) (n : ℕ) :
    depthStages κ f (n+1) = publicStep (unitPolicy (depthPolicy κ)) () f ∘ₘ depthStages κ f n := by
  rw [depthStages]
  apply Measure.comp_congr
  filter_upwards [depthStages_valid κ f hf n] with st hst
  cases st with
  | inl o => exact (publicStep_stopped (κ n) f o).trans (publicStep_stopped (depthPolicy κ) f o).symm
  | inr h =>
    exact publicStep_congr_active (κ n) (depthPolicy κ) f hf h (depthPolicy_of_length κ n h hst)

theorem depthStages_eq_pow (κ : ℕ → Kernel (History Q R) (O ⊕ Q)) [∀ n, IsMarkovKernel (κ n)]
    (f : Q → R) (hf : Measurable f) (n : ℕ) :
    depthStages κ f n = (publicStep (unitPolicy (depthPolicy κ)) () f ^ n) (.inr []) :=
  chain_eq_pow (depthStages κ f) (publicStep (unitPolicy (depthPolicy κ)) () f) (.inr [])
    rfl (depthStages_succ κ f hf) n

end SqrtDiffusion.CurrentMatching.SeedDisintegration
