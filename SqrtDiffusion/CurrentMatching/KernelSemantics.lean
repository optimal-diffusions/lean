import SqrtDiffusion.CurrentMatching.KernelCompiler
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.ProductMeasure

/-! The randomized compiler has exactly the original public one-step kernel
and finite chronological history laws, uniformly in exogenous data. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

/-- Read the public action and append its actual oracle reply. -/
def activeReadout (f : Q → R) (h : History Q R) (a : O ⊕ Q) : State Q R O :=
  a.elim Sum.inl (fun q => Sum.inr (h++[(q,f q)]))

theorem measurable_activeReadout (f : Q → R) (hf : Measurable f) :
    Measurable (Function.uncurry (activeReadout (O:=O) f)) := by
  exact measurable_parameter_sum
    (f:=fun p : History Q R × O => (Sum.inl p.2 : State Q R O))
    (g:=fun p : History Q R × Q => (Sum.inr (p.1++[(p.2,f p.2)]) : State Q R O))
    (measurable_inl.comp measurable_snd)
    (measurable_inr.comp (DiffusionLower.Companion.OneCoinRecords.list_snoc
      measurable_fst (measurable_snd.prodMk (hf.comp measurable_snd))))

def activeKernel (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) : Kernel (History Q R) (State Q R O) :=
  ((Kernel.id : Kernel (History Q R) (History Q R)).prod
    (κ.comap (fun h => (l,h)) measurable_prodMk_left)).map (Function.uncurry (activeReadout f))

theorem activeKernel_markov (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) (hf : Measurable f) : IsMarkovKernel (activeKernel κ l f) :=
  Kernel.IsMarkovKernel.map _ (measurable_activeReadout f hf)

/-- The public absorbing transition, defined from κ independently of any
choice of randomization or tape representation. -/
def publicStep (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) : Kernel (State Q R O) (State Q R O) where
  toFun := Sum.elim (fun o => Measure.dirac (Sum.inl o)) (activeKernel κ l f)
  measurable' := (Kernel.deterministic (fun o : O => (Sum.inl o : State Q R O)) measurable_inl).measurable.sumElim (activeKernel κ l f).measurable

theorem publicStep_markov (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) (hf : Measurable f) : IsMarkovKernel (publicStep κ l f) := by
  let : IsMarkovKernel (activeKernel κ l f) := activeKernel_markov κ l f hf
  constructor
  intro st
  cases st with
  | inl o =>
    change IsProbabilityMeasure (Measure.dirac (Sum.inl o : State Q R O))
    infer_instance
  | inr h =>
    change IsProbabilityMeasure (activeKernel κ l f h)
    infer_instance

theorem publicStep_active (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) (hf : Measurable f) (h : History Q R) :
    publicStep κ l f (.inr h) = (κ (l,h)).map (activeReadout f h) := by
  change activeKernel κ l f h = _
  rw [activeKernel,Kernel.map_apply _ (measurable_activeReadout f hf),Kernel.prod_apply,
    Kernel.id_apply,Kernel.comap_apply,Measure.dirac_prod,
    Measure.map_map (measurable_activeReadout f hf) measurable_prodMk_left]
  rfl

theorem measurable_fieldStep (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (l : L) (f : Q → R) (hf : Measurable f) :
    Measurable (Function.uncurry (fieldStep F q₀ l f)) := by
  have ha : Measurable (fun p : State Q R O × unitInterval => action F l p.1 p.2) :=
    (measurable_action F hF).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have hq : Measurable (fun p : State Q R O × unitInterval =>
      (action F l p.1 p.2).elim (fun _ => q₀) id) :=
    (measurable_const.sumElim measurable_id).comp ha
  exact (measurable_rawStep F hF).comp
    (((measurable_const.prodMk measurable_fst).prodMk measurable_snd).prodMk (hf.comp hq))

/-- Every history, not merely almost every history under one oracle, has the
specified κ law after consuming its independent fresh uniform coin. -/
theorem publicStep_eq_randomizedStep (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => F (p,u)) = κ p)
    (q₀ : Q) (l : L) (f : Q → R) (hf : Measurable f) (st : State Q R O) :
    publicStep κ l f st = (volume : Measure unitInterval).map (fieldStep F q₀ l f st) := by
  cases st with
  | inl o =>
    change Measure.dirac (Sum.inl o : State Q R O) = (volume : Measure unitInterval).map (fun _ => Sum.inl o)
    simp
  | inr h =>
    have hm : Measurable (activeReadout (O:=O) f h) :=
      (measurable_activeReadout f hf).comp (measurable_const.prodMk measurable_id)
    have hfu : Measurable (fun u : unitInterval => F ((l,h),u)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [publicStep_active κ l f hf h,← hrep (l,h),Measure.map_map hm hfu]
    congr 1
    funext u
    cases he : F ((l,h),u) <;> simp [fieldStep,rawStep,action,activeReadout,historyOf,he]

end SqrtDiffusion.CurrentMatching.KernelCompiler
