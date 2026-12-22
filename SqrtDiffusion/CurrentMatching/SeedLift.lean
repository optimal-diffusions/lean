import SqrtDiffusion.CurrentMatching.SeedDisintegration
import SqrtDiffusion.CurrentMatching.KernelSemantics
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! One-step law preservation for public actions and a retained private seed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.SeedDisintegration
open KernelCompiler
variable {Ω Q R O : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

abbrev PrivateState (Ω Q R O : Type*) := O ⊕ (History Q R × Ω)

/-- A stopped output retains no effective seed. An active query appends its
actual field evaluation and retains the very same private seed. -/
def privateReadout (f : Q → R) (h : History Q R) (a : O ⊕ Q) (w : Ω) : PrivateState Ω Q R O :=
  a.elim Sum.inl (fun q => .inr (h++[(q,f q)],w))

theorem measurable_privateReadout (f : Q → R) (hf : Measurable f) :
    Measurable (fun p : (History Q R × Ω) × (O ⊕ Q) => privateReadout f p.1.1 p.2 p.1.2) := by
  exact measurable_parameter_sum
    (f:=fun p : (History Q R × Ω) × O => (Sum.inl p.2 : PrivateState Ω Q R O))
    (g:=fun p : (History Q R × Ω) × Q =>
      (Sum.inr (p.1.1++[(p.2,f p.2)],p.1.2) : PrivateState Ω Q R O))
    (measurable_inl.comp measurable_snd)
    (measurable_inr.comp ((DiffusionLower.Companion.OneCoinRecords.list_snoc
      measurable_fst.fst (measurable_snd.prodMk (hf.comp measurable_snd))).prodMk measurable_fst.snd))

/-- Lift an active public history using its conditional private-seed law;
already stopped output states are unchanged. -/
def liftSeed (σ : Kernel (History Q R) Ω) : Kernel (State Q R O) (PrivateState Ω Q R O) where
  toFun := Sum.elim (fun o => Measure.dirac (.inl o))
    (((Kernel.id : Kernel (History Q R) (History Q R)).prod σ).map Sum.inr)
  measurable' :=
    (Kernel.deterministic (fun o : O => (.inl o : PrivateState Ω Q R O)) measurable_inl).measurable.sumElim
      (((Kernel.id : Kernel (History Q R) (History Q R)).prod σ).map Sum.inr).measurable

instance liftSeed_markov (σ : Kernel (History Q R) Ω) [IsMarkovKernel σ] : IsMarkovKernel (liftSeed (O:=O) σ) := by
  constructor
  intro st
  cases st with
  | inl o => change IsProbabilityMeasure (Measure.dirac (.inl o : PrivateState Ω Q R O)); infer_instance
  | inr h =>
    change IsProbabilityMeasure ((((Kernel.id : Kernel (History Q R) (History Q R)).prod σ).map Sum.inr) h)
    let : IsMarkovKernel (((Kernel.id : Kernel (History Q R) (History Q R)).prod σ).map
        (Sum.inr : History Q R × Ω → PrivateState Ω Q R O)) := Kernel.IsMarkovKernel.map _ measurable_inr
    infer_instance

theorem liftSeed_active (σ : Kernel (History Q R) Ω) [IsSFiniteKernel σ] (h : History Q R) :
    liftSeed (O:=O) σ (.inr h) = (σ h).map (fun w => (.inr (h,w) : PrivateState Ω Q R O)) := by
  change (((Kernel.id : Kernel (History Q R) (History Q R)).prod σ).map Sum.inr) h = _
  rw [Kernel.map_apply _ measurable_inr,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map measurable_inr measurable_prodMk_left]
  rfl

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace (O ⊕ Q)]

/-- The action marginal followed by the correctly updated conditional seed
has exactly the same law as making the next action with the retained seed.
The identity holds at each public history, before choosing any oracle. -/
theorem active_lift_commutation
    (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (σ : Kernel (History Q R) Ω) [IsMarkovKernel σ] (q₀ : Q) (r₀ : R)
    (f : Q → R) (hf : Measurable f) (h : History Q R) :
    liftSeed (nextSeedKernel B hB σ q₀ r₀) ∘ₘ
        (((actionSeedJoint B hB σ).fst h).map (activeReadout (O:=O) f h)) =
      (σ h).map (fun w => privateReadout f h (B (h,w)) w) := by
  have hread : Measurable (fun p : (O ⊕ Q) × Ω => privateReadout f h p.1 p.2) :=
    (measurable_privateReadout f hf).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have hactual : Measurable (fun w : Ω => privateReadout f h (B (h,w)) w) :=
    hread.comp ((hB.comp measurable_prodMk_left).prodMk measurable_id)
  have hpublic : Measurable (activeReadout (O:=O) f h) :=
    (measurable_activeReadout f hf).comp (measurable_const.prodMk measurable_id)
  ext s hs
  rw [Measure.bind_apply hs (liftSeed _).aemeasurable,
    lintegral_map ((liftSeed _).measurable_coe hs) hpublic]
  have hintegrand (a : O ⊕ Q) :
      liftSeed (nextSeedKernel B hB σ q₀ r₀) (activeReadout f h a) s =
        ∫⁻ w, s.indicator (fun _ => (1 : ℝ≥0∞)) (privateReadout f h a w)
          ∂(actionSeedJoint B hB σ).condKernel (h,a) := by
    cases a with
    | inl o =>
      change Measure.dirac (.inl o : PrivateState Ω Q R O) s = _
      rw [Measure.dirac_apply' _ hs]
      simp only [privateReadout,Sum.elim_inl,lintegral_const,measure_univ,mul_one]
      rfl
    | inr q =>
      change liftSeed _ (.inr (h++[(q,f q)])) s = _
      have hm : Measurable (fun w : Ω => (.inr (h++[(q,f q)],w) : PrivateState Ω Q R O)) :=
        measurable_inr.comp measurable_prodMk_left
      rw [liftSeed_active,nextSeedKernel_snoc,Measure.map_apply hm hs]
      rw [← lintegral_indicator_one (hm hs)]
      apply lintegral_congr
      intro w
      rfl
  simp_rw [hintegrand]
  rw [action_seed_disintegration B hB σ h
    (fun p => s.indicator (fun _ => (1 : ℝ≥0∞)) (privateReadout f h p.1 p.2))
    ((measurable_const.indicator hs).comp hread),Measure.map_apply hactual hs]
  calc
    _ = ∫⁻ w, ((fun w => privateReadout f h (B (h,w)) w) ⁻¹' s).indicator 1 w ∂σ h := by
      apply lintegral_congr
      intro w
      rfl
    _ = _ := lintegral_indicator_one (hactual hs)

end SqrtDiffusion.CurrentMatching.SeedDisintegration
