import DiffusionLower.Model.Algorithm
import DiffusionLower.Companion.OneCoinRecordMeasurability
import SqrtDiffusion.Simulation.FiniteSeedIteration
import Mathlib.Probability.Kernel.Representation

/-! Compile a public history policy into measurable private-seed decisions.
The exogenous label remains explicit, for offline and fresh observations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.CurrentMatching.KernelCompiler

abbrev History (Q R : Type*) := List (Q × R)
abbrev State (Q R O : Type*) := O ⊕ History Q R
abbrev Tape := ℕ → unitInterval

variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

theorem measurable_parameter_sum {X A B Y : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    {f : X × A → Y} {g : X × B → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p : X × (A ⊕ B) => Sum.elim (fun a => f (p.1,a)) (fun b => g (p.1,b)) p.2) := by
  convert (hf.sumElim hg).comp (MeasurableEquiv.prodSumDistrib X A B).measurable using 1
  funext p
  rcases p with ⟨x,st⟩
  cases st <;> rfl

/-- Already stopped states remain stopped, without inspecting a fresh coin. -/
def action (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (l : L) (st : State Q R O) (u : unitInterval) : O ⊕ Q :=
  st.elim Sum.inl (fun h => F ((l,h),u))

def historyOf : State Q R O → History Q R := Sum.elim (fun _ => []) id

/-- Append the actual requested query and supplied raw reply; stopped output
states are absorbing even on arbitrary inconsistent reply prefixes. -/
def rawStep (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (l : L) (st : State Q R O) (u : unitInterval) (reply : R) : State Q R O :=
  (action F l st u).elim Sum.inl (fun q => Sum.inr (historyOf st ++ [(q,reply)]))

theorem measurable_action (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F) :
    Measurable (fun p : (L × unitInterval) × State Q R O => action F p.1.1 p.2 p.1.2) := by
  exact measurable_parameter_sum
    (f:=fun p : (L × unitInterval) × O => (Sum.inl p.2 : O ⊕ Q))
    (g:=fun p : (L × unitInterval) × History Q R => F ((p.1.1,p.2),p.1.2))
    (measurable_inl.comp measurable_snd)
    (hF.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))

theorem measurable_rawStep (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F) :
    Measurable (fun p : ((L × State Q R O) × unitInterval) × R =>
      rawStep F p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hh : Measurable (historyOf : State Q R O → History Q R) := measurable_const.sumElim measurable_id
  have ha : Measurable (fun p : ((L × State Q R O) × unitInterval) × R =>
      action F p.1.1.1 p.1.1.2 p.1.2) := (measurable_action F hF).comp
    ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_fst.fst.snd)
  have hu : Measurable (fun p : (History Q R × R) × (O ⊕ Q) =>
      p.2.elim Sum.inl (fun q => Sum.inr (p.1.1 ++ [(q,p.1.2)]))) := by
    exact measurable_parameter_sum
      (f:=fun p : (History Q R × R) × O => (Sum.inl p.2 : State Q R O))
      (g:=fun p : (History Q R × R) × Q => (Sum.inr (p.1.1 ++ [(p.2,p.1.2)]) : State Q R O))
      (measurable_inl.comp measurable_snd)
      (measurable_inr.comp (DiffusionLower.Companion.OneCoinRecords.list_snoc
        measurable_fst.fst (measurable_snd.prodMk measurable_fst.snd)))
  exact hu.comp (((hh.comp measurable_fst.fst.snd).prodMk measurable_snd).prodMk ha)

/-- Full query/reply history reconstructed from the fresh tape and raw replies. -/
def rawState (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) :
    (n : ℕ) → L → Tape → (Fin n → R) → State Q R O
  | 0, _, _, _ => .inr []
  | n+1, l, w, replies => rawStep F l (rawState F n l w (Fin.init replies))
      (w n) (replies (Fin.last n))

theorem measurable_rawState (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F) (n : ℕ) :
    Measurable (fun p : (L × Tape) × (Fin n → R) => rawState F n p.1.1 p.1.2 p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hi : Measurable (fun p : (L × Tape) × (Fin (n+1) → R) => (p.1,Fin.init p.2)) :=
      measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hprefix := ih.comp hi
    exact (measurable_rawStep F hF).comp
      (((measurable_fst.fst.prodMk hprefix).prodMk
        ((measurable_pi_apply n).comp measurable_fst.snd)).prodMk
          ((measurable_pi_apply (Fin.last n)).comp measurable_snd))

/-- The next action after a supplied finite raw-reply prefix. -/
def nextAction (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (n : ℕ) (l : L) (w : Tape) (replies : Fin n → R) : O ⊕ Q :=
  action F l (rawState F n l w replies) (w n)

theorem measurable_nextAction (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (n : ℕ) :
    Measurable (fun p : (L × Tape) × (Fin n → R) => nextAction F n p.1.1 p.1.2 p.2) :=
  (measurable_action F hF).comp
    ((measurable_fst.fst.prodMk ((measurable_pi_apply n).comp measurable_fst.snd)).prodMk
      (measurable_rawState F hF n))

/-- The same public policy as a private-seed algorithm, fixed before its
unknown score field. The label may contain offline or fresh initial data. -/
def algorithm (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F)
    (q₀ : Q) (o₀ : O) (l : L) : DiffusionLower.Algorithm Tape Q R O where
  query := fun n w replies => (nextAction F n l w replies).elim (fun _ => q₀) id
  stop := fun n w replies => (nextAction F n l w replies).elim (fun _ => true) (fun _ => false)
  out := fun n w replies => (nextAction F n l w replies).elim id (fun _ => o₀)
  measurable_query := by
    intro n
    exact (measurable_const.sumElim measurable_id).comp
      ((measurable_nextAction F hF n).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  measurable_stop := by
    intro n
    exact (measurable_const.sumElim measurable_const).comp
      ((measurable_nextAction F hF n).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  measurable_out := by
    intro n
    exact (measurable_id.sumElim measurable_const).comp
      ((measurable_nextAction F hF n).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))

/-- Genuine pointwise-in-history kernel randomization, with joint dependence
on every exogenous label. This is Mathlib's proved standard-Borel theorem. -/
theorem exists_policy_randomization [Nonempty (O ⊕ Q)] [StandardBorelSpace (O ⊕ Q)]
    (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ] :
    ∃ F : ((L × History Q R) × unitInterval) → (O ⊕ Q), Measurable F ∧
      ∀ p, (volume : Measure unitInterval).map (fun u => F (p,u)) = κ p := by
  obtain ⟨f,hf,hmap⟩ := κ.exists_measurable_map_eq_unitInterval
  exact ⟨Function.uncurry f,hf,hmap⟩

/-- One absorbed public-history transition against a fixed score field.
The fallback query is never issued after a stop. -/
def fieldStep (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (q₀ : Q) (l : L) (f : Q → R) (st : State Q R O) (u : unitInterval) : State Q R O :=
  rawStep F l st u (f ((action F l st u).elim (fun _ => q₀) id))

/-- Chronological absorbed history, retaining nontermination as an active state. -/
def fieldState (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (q₀ : Q) (l : L) (f : Q → R) (w : Tape) : ℕ → State Q R O
  | 0 => .inr []
  | n+1 => fieldStep F q₀ l f (fieldState F q₀ l f w n) (w n)

/-- Exact run identification on every tape, including all nonterminating
runs; this is not merely equality of laws under one fixed oracle. -/
theorem rawState_transcript (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (w : Tape) (n : ℕ) :
    rawState F n l w ((algorithm F hF q₀ o₀ l).transcript f w n) = fieldState F q₀ l f w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DiffusionLower.Algorithm.transcript_succ,rawState,Fin.init_snoc,Fin.snoc_last,ih]
    have hq : (algorithm F hF q₀ o₀ l).query n w ((algorithm F hF q₀ o₀ l).transcript f w n) =
        (action F l (rawState F n l w ((algorithm F hF q₀ o₀ l).transcript f w n)) (w n)).elim (fun _ => q₀) id := rfl
    rw [hq,ih]
    rfl

omit [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O] in
/-- Absorbed outputs are retained without inspecting later coins or replies. -/
theorem fieldStep_stopped (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (q₀ : Q) (l : L) (f : Q → R) (o : O) (u : unitInterval) :
    fieldStep F q₀ l f (.inl o) u = .inl o := rfl

end SqrtDiffusion.CurrentMatching.KernelCompiler
