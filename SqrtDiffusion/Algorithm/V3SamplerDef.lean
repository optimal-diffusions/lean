import SqrtDiffusion.Algorithm.V3SamplerItems
import SqrtDiffusion.Algorithm.V3SamplerChainDef
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLMeasurableMain
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSourceMeasurable

/-! # The v3 sampler as a sequential history model

`docs/implementation/V3-sampler.md`; `top_down_proof.tex`, Section 3.1 (Algorithm `alg:sampler`) and Section 4.1/4.4
(comparison process, recorded histories, rounds).

The recorded history of a run is the sequence of records `Rec S` of its rounds (coordinate `i` is the record after
round `i - 1`; coordinate `0` is a dummy).  The rounds are:

* phase `0`, the initialization: the initial state is drawn from `q_{u_min}` (comparison process) or `𝒩(0, I)`
  (implementation);
* phase `1`, the *predictor and tests* round at the current interval: the budget rule (reserve `A_loc`, or halt with the
  default output when `𝒬 + A_loc > N`), the fresh seeds of the step, the program `dirApproxV3KLCoarsePotential`
  (decision accept / reject, using the seeds) for a coarse interval, the exception bit, and the adaptive decision
  (accept: corrector round next; reject and `h > 2 h_f`: the left half; reject at `h ≤ 2 h_f`: halt).  Boundary intervals
  have no tests and are accepted.  This round has the *same kernel* for the two processes;
* phase `2`, the *corrector* round: the sample returned replaces the state.  Comparison process: an exact sample of the
  transition from the starting point (`TransFamily.Tr`); implementation: the corrector kernel `Kc`;
* phase `3`, *halting* (budget exhausted or rejection at `h ≤ 2 h_f`): the implementation returns the default output,
  the comparison process continues by an exact transition to `u_max`;
* phase `4`, the end: idle rounds.

The two processes are `stepKernel true` (comparison) and `stepKernel false` (implementation); they are the same function
of the record except in phases `0`, `2`, `3`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary SqrtDiffusion.Posterior
  SqrtDiffusion.Algorithm.V3Comparison

/-- A kernel defined piecewise over a countable index. -/
def kernelOfCountable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] (idx : α → β) (hidx : Measurable idx) (K : β → Kernel α γ) : Kernel α γ where
  toFun a := K (idx a) a
  measurable' := by
    have : Measurable (fun p : α × β => K p.2 p.1) :=
      measurable_from_prod_countable_left (fun b => (K b).measurable)
    exact this.comp (measurable_id.prodMk hidx)

theorem kernelOfCountable_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace β]
    [Countable β] [MeasurableSingletonClass β] (idx : α → β) (hidx : Measurable idx) (K : β → Kernel α γ) (a : α) :
    kernelOfCountable idx hidx K a = K (idx a) a := rfl

instance kernelOfCountable_markov {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace β]
    [Countable β] [MeasurableSingletonClass β] (idx : α → β) (hidx : Measurable idx) (K : β → Kernel α γ)
    [∀ b, IsMarkovKernel (K b)] : IsMarkovKernel (kernelOfCountable idx hidx K) :=
  ⟨fun a => (inferInstance : IsProbabilityMeasure (K (idx a) a))⟩

/-- Draw `z' ∼ L a`, then output `f a z'`. -/
def drawThen {α γ δ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace δ] (L : Kernel α γ)
    (f : α → γ → δ) : Kernel α δ :=
  (Kernel.id ×ₖ L).map (fun p => f p.1 p.2)

theorem drawThen_apply {α γ δ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace δ] (L : Kernel α γ)
    [IsMarkovKernel L] (f : α → γ → δ) (hf : Measurable (Function.uncurry f)) (a : α) :
    drawThen L f a = (L a).map (f a) := by
  have hm : Measurable (fun p : α × γ => f p.1 p.2) := hf
  rw [drawThen, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  rfl

theorem drawThen_markov {α γ δ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace δ]
    (L : Kernel α γ) [IsMarkovKernel L] (f : α → γ → δ) (hf : Measurable (Function.uncurry f)) :
    IsMarkovKernel (drawThen L f) := by
  unfold drawThen
  exact Kernel.IsMarkovKernel.map _ hf

section Model

variable (S : DirApproxSchedData)

/-- The accept decision of the coarse step on `p` from the state `z` and the seeds `sd`. -/
def accDec (score : ℝ → Pt S → Pt S) (p : Σ _ : ℕ, ℕ) (z : Pt S) (sd : Seeds S) : Bool :=
  (dirApproxV3KLCoarsePotential (schedParams S ((Gr S).mesh p.1)) (schedParams_two_le_J S ((Gr S).mesh p.1))
    (schedParams_Nval_pos S ((Gr S).mesh p.1)) ((Gr S).start p) ((Gr S).mesh p.1) z
    (dirApproxV3KLToSeeds (seedAt S sd p)) score).accepted

/-- The per-step exception of a coarse step on `p`, as a set of (starting state, seeds of all depths): the **literal
predictor exception** `dirKLSourceException` (`top_down_proof.tex`, lines 1060-1085) of the step, with the replica tolerance
`c_rep = KLSchedGuards.dirKLRepConst`. -/
def coarseEx (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S)
    (p : Σ _ : ℕ, ℕ) : Set (Pt S × Seeds S) :=
  {q | (q.1, seedAt S q.2 p) ∈ dirKLSourceException S ((Gr S).mesh p.1) prior score ((Gr S).start p) KLSchedGuards.dirKLRepConst}

/-- Historical broad literal event, retained only for explicit legacy APIs.
The current sampler uses `coarseEx`, the actual source primitive event. -/
def coarseExLegacy (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S)
    (p : Σ _ : ℕ, ℕ) : Set (Pt S × Seeds S) :=
  {q | (q.1, seedAt S q.2 p) ∈ dirKLLitException S ((Gr S).mesh p.1) prior score ((Gr S).start p) KLSchedGuards.dirKLRepConst}

/-- The per-step exception of a boundary step on `b`. -/
def bndEx (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (b : ℕ) : Set (Pt S) :=
  boundaryException S prior score ((Gr S).boundaryPiece b).left ((Gr S).boundaryPiece b).length

/-- The budget rule: the next reservation would exceed the cap `N`. -/
def OutOfBudget (N Q : ℕ) : Prop := (N : ℝ) < S.sched.common.localAllowance * ((Q : ℝ) + 1)

variable {S}

theorem measurable_seedAt (p : Σ _ : ℕ, ℕ) : Measurable (fun sd : Seeds S => seedAt S sd p) := by
  unfold seedAt
  by_cases hp : p.1 < (Gr S).fineDepth
  · simp only [hp, dite_true]
    exact measurable_pi_apply (⟨p.1, hp⟩ : Fin (Gr S).fineDepth)
  · simp only [hp, dite_false]
    exact measurable_const

variable (S)

theorem measurable_accDec (score : ℝ → Pt S → Pt S) (hscore : Measurable (Function.uncurry score))
    (p : Σ _ : ℕ, ℕ) : Measurable (fun q : Pt S × Seeds S => accDec S score p q.1 q.2) := by
  have h := dirApproxV3KL_measurable_accepted score hscore (schedParams S ((Gr S).mesh p.1))
    (schedParams_two_le_J S _) (schedParams_Nval_pos S _) ((Gr S).start p) ((Gr S).mesh p.1) (S.prec_pos _)
  have h2 : Measurable (fun q : Pt S × Seeds S => (q.1, seedAt S q.2 p)) :=
    measurable_fst.prodMk ((measurable_seedAt p).comp measurable_snd)
  have h3 := h.comp h2
  exact h3

theorem measurableSet_coarseEx (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞) (score : ℝ → Pt S → Pt S)
    (hscore : Measurable (Function.uncurry score)) (p : Σ _ : ℕ, ℕ) :
    MeasurableSet (coarseEx S prior score p) := by
  have h := dirKLSourceException_measurable S ((Gr S).mesh p.1) prior score hscore ((Gr S).start p) hprior
    ((Gr S).mesh_pos p.1).le KLSchedGuards.dirKLRepConst
  exact (measurable_fst.prodMk ((measurable_seedAt p).comp measurable_snd)) h

theorem measurableSet_bndEx (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S)
    (hscore : Measurable (Function.uncurry score)) (b : ℕ) : MeasurableSet (bndEx S prior score b) := by
  unfold bndEx boundaryException
  refine (DirApproxV3BndConsumer.measurableSet_cacheFailureSet S prior score hscore _ _).union ?_
  unfold startBad LocalMoments
  exact (measurableSet_posteriorExpMoment_general prior _ _ _ measurable_id).compl



theorem measurable_decide_mem {α : Type*} [MeasurableSpace α] {B : Set α} (hB : MeasurableSet B) :
    Measurable (fun x => decide (x ∈ B)) := by
  refine measurable_to_bool ?_
  have : (fun x => decide (x ∈ B)) ⁻¹' {true} = B := by ext x; simp
  rw [this]; exact hB

theorem measurable_bor_const {α : Type*} [MeasurableSpace α] (b : Bool) {f : α → Bool} (hf : Measurable f) :
    Measurable (fun x => b || f x) :=
  (Measurable.of_discrete (f := fun c : Bool => b || c)).comp hf

theorem measurable_mkRec {α : Type*} [MeasurableSpace α] {ph : α → ℕ} {c : α → Item} {z : α → Pt S} {Q halt : α → ℕ}
    {e dflt : α → Bool} {sd : α → Seeds S} (h1 : Measurable ph) (h2 : Measurable c) (h3 : Measurable z)
    (h4 : Measurable Q) (h5 : Measurable halt) (h6 : Measurable e) (h7 : Measurable dflt) (h8 : Measurable sd) :
    Measurable (fun a => (Rec.mk (ph a) (c a) (z a) (Q a) (halt a) (e a) (dflt a) (sd a) : Rec S)) :=
  h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk (h6.prodMk (h7.prodMk h8))))))

/-- The record after the initialization with initial state `z`. -/
def initRec (z : Pt S) : Rec S := Rec.mk 1 (Item.init S) z 0 0 false false default

theorem measurable_initRec : Measurable (initRec S) :=
  measurable_mkRec S measurable_const measurable_const measurable_id measurable_const measurable_const
    measurable_const measurable_const measurable_const

/-- The key of the countable data of a record that the predictor round uses. -/
abbrev ReadyKey : Type := Item × ℕ × ℕ × Bool × Bool

/-- The predictor and tests round, as a function of the countable key `(cur, Q, halt, exc, dflt)` and of
the pair `(z, fresh seeds)`. -/
def readyG (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
    (k : ReadyKey) (x : Pt S × Seeds S) : Rec S :=
  if ¬ Item.valid S k.1 then Rec.mk 4 k.1 x.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 x.2
  else if OutOfBudget S N k.2.1 then Rec.mk 3 k.1 x.1 k.2.1 1 k.2.2.2.1 k.2.2.2.2 x.2
  else if k.1.1 = 1 then
    Rec.mk 2 k.1 x.1 (k.2.1 + 1) k.2.2.1 (k.2.2.2.1 || decide (x.1 ∈ bndEx S prior score k.1.2.1)) k.2.2.2.2 x.2
  else
    if accDec S score (Item.toCoarse k.1) x.1 x.2 then
      Rec.mk 2 k.1 x.1 (k.2.1 + 1) k.2.2.1 (k.2.2.2.1 || decide (x ∈ coarseEx S prior score (Item.toCoarse k.1)))
        k.2.2.2.2 x.2
    else if Item.refinable S k.1 then
      Rec.mk 1 (Item.left k.1) x.1 (k.2.1 + 1) k.2.2.1
        (k.2.2.2.1 || decide (x ∈ coarseEx S prior score (Item.toCoarse k.1))) k.2.2.2.2 x.2
    else
      Rec.mk 3 k.1 x.1 (k.2.1 + 1) 2 (k.2.2.2.1 || decide (x ∈ coarseEx S prior score (Item.toCoarse k.1)))
        k.2.2.2.2 x.2

theorem measurable_readyG (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞) (score : ℝ → Pt S → Pt S)
    (hscore : Measurable (Function.uncurry score)) (N : ℕ) (k : ReadyKey) :
    Measurable (readyG S prior score N k) := by
  unfold readyG
  by_cases h1 : Item.valid S k.1
  · simp only [h1, not_true_eq_false, ite_false]
    by_cases h2 : OutOfBudget S N k.2.1
    · simp only [h2, ite_true]
      exact measurable_mkRec S measurable_const measurable_const measurable_fst measurable_const
        measurable_const measurable_const measurable_const measurable_snd
    · simp only [h2, ite_false]
      by_cases h3 : k.1.1 = 1
      · simp only [h3, ite_true]
        have hb := measurableSet_bndEx S prior score hscore k.1.2.1
        exact measurable_mkRec S measurable_const measurable_const measurable_fst measurable_const
          measurable_const (measurable_bor_const _ (measurable_decide_mem (measurable_fst hb))) measurable_const measurable_snd
      · simp only [h3, ite_false]
        have hacc := measurable_accDec S score hscore (Item.toCoarse k.1)
        have hex := measurableSet_coarseEx S prior hprior score hscore (Item.toCoarse k.1)
        have hdec : Measurable (fun x : Pt S × Seeds S => decide (x ∈ coarseEx S prior score (Item.toCoarse k.1))) :=
          measurable_decide_mem hex
        refine Measurable.ite (hacc (measurableSet_singleton true)) ?_ (Measurable.ite ?_ ?_ ?_)
        · exact measurable_mkRec S measurable_const measurable_const measurable_fst measurable_const
            measurable_const (measurable_bor_const _ hdec) measurable_const measurable_snd
        · exact MeasurableSet.const _
        · exact measurable_mkRec S measurable_const measurable_const measurable_fst measurable_const
            measurable_const (measurable_bor_const _ hdec) measurable_const measurable_snd
        · exact measurable_mkRec S measurable_const measurable_const measurable_fst measurable_const
            measurable_const (measurable_bor_const _ hdec) measurable_const measurable_snd
  · simp only [h1, not_false_eq_true, ite_true]
    exact measurable_mkRec S measurable_const measurable_const measurable_fst measurable_const
      measurable_const measurable_const measurable_const measurable_snd


section Kernels

variable (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞) (score : ℝ → Pt S → Pt S)
  (hscore : Measurable (Function.uncurry score)) (N : ℕ)

theorem measurable_cur : Measurable (fun r : Rec S => r.cur) := by fun_prop
theorem measurable_phase : Measurable (fun r : Rec S => r.phase) := by fun_prop
theorem measurable_recz : Measurable (fun r : Rec S => r.z) := by fun_prop
theorem measurable_recsd : Measurable (fun r : Rec S => r.sd) := by fun_prop

/-- The key of the countable data used by the predictor round. -/
def readyKey (r : Rec S) : ReadyKey := (r.cur, r.Q, r.halt, r.exc, r.dflt)

theorem measurable_readyKey : Measurable (readyKey S) := by
  unfold readyKey; fun_prop

include hprior hscore in
theorem measurable_readyFun :
    Measurable (fun p : Rec S × Seeds S => readyG S prior score N (readyKey S p.1) (p.1.z, p.2)) := by
  have h : Measurable (fun q : (Pt S × Seeds S) × ReadyKey => readyG S prior score N q.2 q.1) :=
    measurable_from_prod_countable_left (fun k => measurable_readyG S prior hprior score hscore N k)
  exact h.comp (((measurable_recz S).comp measurable_fst).prodMk measurable_snd |>.prodMk
    ((measurable_readyKey S).comp measurable_fst))

/-- The predictor and tests round (same kernel for both processes): draw fresh seeds, then apply `readyG`. -/
def readyKernel : Kernel (Rec S) (Rec S) :=
  drawThen (Kernel.const (Rec S) (seedLaw S))
    (fun r sd => readyG S prior score N (readyKey S r) (r.z, sd))

include hprior hscore in
theorem readyKernel_markov : IsMarkovKernel (readyKernel S prior score N) := by
  unfold readyKernel
  exact drawThen_markov _ _ (measurable_readyFun S prior hprior score hscore N)

/-- The record after an accepted corrector round with new state `z'`. -/
def corrRec (r : Rec S) (z' : Pt S) : Rec S :=
  Rec.mk (if Item.valid S (if Item.valid S r.cur then Item.next S r.cur else Item.done) then 1 else 4)
    (if Item.valid S r.cur then Item.next S r.cur else Item.done) z' r.Q r.halt r.exc r.dflt r.sd

/-- The record after the halting round of the comparison process (exact transition to `u_max`). -/
def haltComp (r : Rec S) (z' : Pt S) : Rec S := Rec.mk 4 Item.done z' r.Q r.halt r.exc false r.sd

/-- The record after the halting round of the implementation (default output). -/
def haltImpl (r : Rec S) : Rec S := Rec.mk 4 Item.done r.z r.Q r.halt r.exc true r.sd

theorem measurable_corrRec : Measurable (Function.uncurry (corrRec S)) := by
  have hc : Measurable (fun r : Rec S => (if Item.valid S r.cur then Item.next S r.cur else Item.done : Item)) :=
    (Measurable.of_discrete (f := fun c : Item => if Item.valid S c then Item.next S c else Item.done)).comp
      (measurable_cur S)
  have hv : Measurable (fun r : Rec S =>
      (if Item.valid S (if Item.valid S r.cur then Item.next S r.cur else Item.done) then 1 else 4 : ℕ)) :=
    (Measurable.of_discrete (f := fun c : Item =>
      (if Item.valid S (if Item.valid S c then Item.next S c else Item.done) then 1 else 4 : ℕ))).comp
      (measurable_cur S)
  have h1 : Measurable (fun p : Rec S × Pt S => p.1) := measurable_fst
  exact measurable_mkRec S (hv.comp measurable_fst) (hc.comp measurable_fst) measurable_snd (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem measurable_haltComp : Measurable (Function.uncurry (haltComp S)) :=
  measurable_mkRec S measurable_const measurable_const measurable_snd (by fun_prop) (by fun_prop) (by fun_prop)
    measurable_const (by fun_prop)

theorem measurable_haltImpl : Measurable (haltImpl S) :=
  measurable_mkRec S measurable_const measurable_const (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    measurable_const (by fun_prop)

variable (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)]

/-- The exact transition from the starting point over the interval of item `c`. -/
def Lcomp (c : Item) : Kernel (Rec S) (Pt S) :=
  (tf.Tr (Item.start S c)).comap (fun r : Rec S => (Item.stop S c, r.z)) (measurable_const.prodMk (measurable_recz S))

/-- The exact transition from the starting point to `u_max`. -/
def LcompEnd (c : Item) : Kernel (Rec S) (Pt S) :=
  (tf.Tr (Item.start S c)).comap (fun r : Rec S => ((Gr S).uMax, r.z)) (measurable_const.prodMk (measurable_recz S))

/-- The implemented corrector sample from the starting point and the seeds of the step. -/
def Limpl (c : Item) : Kernel (Rec S) (Pt S) :=
  (Kc c).comap (fun r : Rec S => (r.z, r.sd)) ((measurable_recz S).prodMk (measurable_recsd S))

instance (c : Item) : IsMarkovKernel (Lcomp S prior tf c) := by unfold Lcomp; infer_instance
instance (c : Item) : IsMarkovKernel (LcompEnd S prior tf c) := by unfold LcompEnd; infer_instance
instance (c : Item) : IsMarkovKernel (Limpl S Kc c) := by unfold Limpl; infer_instance

/-- The corrector round of the comparison process: an exact transition. -/
def corrComp : Kernel (Rec S) (Rec S) :=
  kernelOfCountable (fun r : Rec S => r.cur) (measurable_cur S) fun c => drawThen (Lcomp S prior tf c) (corrRec S)

/-- The corrector round of the implementation: the corrector kernel. -/
def corrImpl : Kernel (Rec S) (Rec S) :=
  kernelOfCountable (fun r : Rec S => r.cur) (measurable_cur S) fun c => drawThen (Limpl S Kc c) (corrRec S)

/-- The halting round of the comparison process. -/
def haltCompK : Kernel (Rec S) (Rec S) :=
  kernelOfCountable (fun r : Rec S => r.cur) (measurable_cur S) fun c => drawThen (LcompEnd S prior tf c) (haltComp S)

/-- The halting round of the implementation. -/
def haltImplK : Kernel (Rec S) (Rec S) := Kernel.deterministic (haltImpl S) (measurable_haltImpl S)

instance : IsMarkovKernel (corrComp S prior tf) := by
  unfold corrComp
  have : ∀ c, IsMarkovKernel (drawThen (Lcomp S prior tf c) (corrRec S)) :=
    fun c => drawThen_markov _ _ (measurable_corrRec S)
  infer_instance

instance : IsMarkovKernel (corrImpl S Kc) := by
  unfold corrImpl
  have : ∀ c, IsMarkovKernel (drawThen (Limpl S Kc c) (corrRec S)) :=
    fun c => drawThen_markov _ _ (measurable_corrRec S)
  infer_instance

instance : IsMarkovKernel (haltCompK S prior tf) := by
  unfold haltCompK
  have : ∀ c, IsMarkovKernel (drawThen (LcompEnd S prior tf c) (haltComp S)) :=
    fun c => drawThen_markov _ _ (measurable_haltComp S)
  infer_instance

instance : IsMarkovKernel (haltImplK S) := by unfold haltImplK; infer_instance

/-- The initialization: the initial state is drawn from `q_{u_min}` (comparison) or `𝒩(0, I)` (implementation). -/
def initKernel (m : Bool) : Kernel (Rec S) (Rec S) :=
  Kernel.const _ (if m then (Channel.outputLaw prior (Gr S).uMin).map (initRec S)
    else (ProbabilityTheory.stdGaussian (Pt S)).map (initRec S))

instance (m : Bool) : IsMarkovKernel (initKernel S prior m) := by
  refine ⟨fun _ => ⟨?_⟩⟩
  cases m <;> simp only [initKernel, Kernel.const_apply, Bool.false_eq_true, ite_true, ite_false] <;>
    rw [Measure.map_apply (measurable_initRec S) MeasurableSet.univ] <;> simp

/-- The round kernel of the comparison (`true`) and implementation (`false`) processes. -/
def stepFam (m : Bool) : ℕ → Kernel (Rec S) (Rec S)
  | 0 => Kernel.id
  | 1 => readyKernel S prior score N
  | 2 => if m then corrComp S prior tf else corrImpl S Kc
  | 3 => if m then haltCompK S prior tf else haltImplK S
  | _ + 4 => Kernel.id

include hprior hscore in
theorem stepFam_markov (m : Bool) (ph : ℕ) : IsMarkovKernel (stepFam S prior score N tf Kc m ph) := by
  have := readyKernel_markov S prior hprior score hscore N
  match ph with
  | 0 => exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel (Rec S) (Rec S)))
  | 1 => exact this
  | 2 => cases m <;> simp only [stepFam, Bool.false_eq_true, ite_true, ite_false] <;> infer_instance
  | 3 => cases m <;> simp only [stepFam, Bool.false_eq_true, ite_true, ite_false] <;> infer_instance
  | _ + 4 => exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel (Rec S) (Rec S)))


/-- The round kernel of the comparison (`true`) and implementation (`false`) processes. -/
def stepKernel (m : Bool) : Kernel (Rec S) (Rec S) :=
  kernelOfCountable (fun r : Rec S => r.phase) (measurable_phase S) (stepFam S prior score N tf Kc m)

include hprior hscore in
theorem stepKernel_markov (m : Bool) : IsMarkovKernel (stepKernel S prior score N tf Kc m) := by
  have := stepFam_markov S prior hprior score hscore N tf Kc m
  unfold stepKernel
  infer_instance

end Kernels

end Model

section History

/-- The coordinates of the recorded histories: all of type `Rec S`. -/
abbrev RecHist (S : DirApproxSchedData) (i : ℕ) : Type := Hist (fun _ : ℕ => Rec S) i

/-- The last record of a history. -/
def lastRec {S : DirApproxSchedData} (i : ℕ) (y : RecHist S i) : Rec S := y ⟨i, mem_Iic.2 le_rfl⟩

theorem measurable_lastRec {S : DirApproxSchedData} (i : ℕ) : Measurable (lastRec (S := S) i) :=
  measurable_pi_apply (⟨i, mem_Iic.2 le_rfl⟩ : Iic i)

variable (S : DirApproxSchedData)
  (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
  (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)]

/-- The round kernels of the sequential model: `κ i y` is the law of the next record given the history.  Round `0` is the
initialization; round `i ≥ 1` is the kernel of the phase of the last record (phase `0` is idle). -/
def kap (m : Bool) : (i : ℕ) → Kernel (RecHist S i) (Rec S)
  | 0 => (initKernel S prior m).comap (lastRec 0) (measurable_lastRec 0)
  | i + 1 => (stepKernel S prior score N tf Kc m).comap (lastRec (i + 1)) (measurable_lastRec (i + 1))

theorem kap_markov (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    (hscore : Measurable (Function.uncurry score)) (m : Bool) (i : ℕ) :
    IsMarkovKernel (kap S prior score N tf Kc m i) := by
  have := stepKernel_markov S prior hprior score hscore N tf Kc m
  cases i <;> (unfold kap; infer_instance)

/-- The standing hypotheses on the data and the score: finite second moment of the prior, measurable score. -/
class SamplerHyp (S : DirApproxSchedData) (prior : Measure (Pt S)) (score : ℝ → Pt S → Pt S) : Prop where
  hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞
  hscore : Measurable (Function.uncurry score)

instance kap_markov' [h : SamplerHyp S prior score] (m : Bool) (i : ℕ) :
    IsMarkovKernel (kap S prior score N tf Kc m i) :=
  kap_markov S prior score N tf Kc h.hprior h.hscore m i

variable {S}

/-- The initial law: a Dirac mass on a dummy record. -/
def mu0 (S : DirApproxSchedData) : Measure (RecHist S 0) := Measure.dirac (fun _ => default)

instance : IsProbabilityMeasure (mu0 S) := by unfold mu0; infer_instance

/-- The flag decisions: the first exception has occurred or the run halted. -/
def flagDec (i : ℕ) (y : RecHist S i) : Bool := decide ((lastRec i y).halt ≠ 0) || (lastRec i y).exc

theorem measurable_flagDec (i : ℕ) : Measurable (flagDec (S := S) i) := by
  unfold flagDec
  have h1 : Measurable (fun y : RecHist S i => (lastRec i y).halt) := by
    have := measurable_lastRec (S := S) i
    fun_prop
  have h2 : Measurable (fun y : RecHist S i => (lastRec i y).exc) := by
    have := measurable_lastRec (S := S) i
    fun_prop
  exact (Measurable.of_discrete (f := fun p : ℕ × Bool => decide (p.1 ≠ 0) || p.2)).comp (h1.prodMk h2)

/-- The output of a run: the default output `0`, or `√δ` times the final state. -/
def outFun (n : ℕ) (x : RecHist S n) : Pt S :=
  if (lastRec n x).dflt then 0 else Real.sqrt S.data.delta • (lastRec n x).z

/-- The readout of the visited time of a record (`u_max` at the end). -/
def Rec.time (r : Rec S) : ℝ :=
  if r.phase = 1 ∨ r.phase = 2 ∨ r.phase = 3 then Item.start S r.cur else (Gr S).uMax

/-- The step size of the corrector or halting round of a record. -/
def Rec.len (r : Rec S) : ℝ :=
  if r.phase = 2 then Item.stop S r.cur - Item.start S r.cur
  else if r.phase = 3 then (Gr S).uMax - Item.start S r.cur else 0

/-- The corrector and halting rounds. -/
def Rec.IsCorr (r : Rec S) : Prop := r.phase = 2 ∨ r.phase = 3

end History


end SqrtDiffusion.Algorithm.V3Sampler
