import DiffusionLower.Companion.ScoreProgramBridge

/-!
# Measurability on arbitrary raw-reply prefixes

Typed program families expose their actual next physical query, completion
decision, and returned value after every finite raw prefix. The fallback value
is explicit. These hypotheses concern raw replies, including inconsistent
replies at repeated queries; no fixed-score execution law is substituted.

The bind proof splits at each successive first completion opportunity, so at
depth n it uses only the finite alternatives j = 0,...,n. Actual sampler
families must separately discharge this interface using the closures below.
Contract independently reviewed and released in the Section 6 plan.
-/

noncomputable section
open MeasureTheory
open scoped Classical
open SqrtDiffusion.Algorithm.Execution

namespace DiffusionLower.Companion.ProgramMeasurability

universe u v w
variable {d : ℕ} {X : Type v} {Y : Type w}

def consume : ScoreProgram (Fin d) X → Euc d → ScoreProgram (Fin d) X
  | .done x, _ => .done x
  | .call _ next, raw => next raw

def resume (p : ScoreProgram (Fin d) X) : (n : ℕ) → (Fin n → Euc d) → ScoreProgram (Fin d) X
  | 0, _ => p
  | n + 1, raw => consume (resume p n (Fin.init raw)) (raw (Fin.last n))

def observation (fallback : X) : ScoreProgram (Fin d) X → Query d × Bool × X
  | .done x => ((1, 0), true, x)
  | .call q _ => ((q.variance, q.physicalPoint), false, fallback)

def FamilyMeasurable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    (p : Ω → ScoreProgram (Fin d) X) (fallback : X) : Prop :=
  ∀ n, Measurable (fun a : Ω × (Fin n → Euc d) => observation fallback (resume (p a.1) n a.2))

theorem resume_done (x : X) (n : ℕ) (raw : Fin n → Euc d) :
    resume (.done x) n raw = .done x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [resume, ih, consume]

theorem resume_cons (p : ScoreProgram (Fin d) X) (n : ℕ) (head : Euc d)
    (raw : Fin n → Euc d) :
    resume p (n + 1) (Fin.cons head raw) = resume (consume p head) n raw := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : Fin.init (Fin.cons head raw : Fin (n + 2) → Euc d) = (Fin.cons head (Fin.init raw) : Fin (n + 1) → Euc d) := by
      ext i
      cases i using Fin.cases <;> rfl
    change consume (resume p (n + 1) (Fin.init (Fin.cons head raw : Fin (n + 2) → Euc d)))
      ((Fin.cons head raw : Fin (n + 2) → Euc d) (Fin.last (n + 1))) =
        consume (resume (consume p head) n (Fin.init raw)) (raw (Fin.last n))
    rw [hi, Fin.cons_last, ih]

theorem resume_first (p : ScoreProgram (Fin d) X) (n : ℕ) (raw : Fin (n + 1) → Euc d) :
    resume p (n + 1) raw = resume (consume p (raw 0)) n (Fin.tail raw) := by
  conv_lhs => rw [← Fin.cons_self_tail raw]
  exact resume_cons p n _ _

variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

theorem FamilyMeasurable.precomp {Λ : Type*} [MeasurableSpace Λ]
    {p : Ω → ScoreProgram (Fin d) X} {fallback : X} (hp : FamilyMeasurable p fallback)
    {f : Λ → Ω} (hf : Measurable f) : FamilyMeasurable (fun a => p (f a)) fallback := by
  intro n
  exact (hp n).comp ((hf.comp measurable_fst).prodMk measurable_snd)

theorem done (fallback : X) {value : Ω → X} (hv : Measurable value) :
    FamilyMeasurable (d := d) (fun a => .done (value a)) fallback := by
  intro n
  simp only [resume_done, observation]
  exact measurable_const.prodMk (measurable_const.prodMk (hv.comp measurable_fst))

theorem FamilyMeasurable.initial {p : Ω → ScoreProgram (Fin d) X} {fallback : X}
    (hp : FamilyMeasurable p fallback) : Measurable (fun a => observation fallback (p a)) :=
  (hp 0).comp (measurable_id.prodMk (measurable_const (a := Fin.elim0)))

theorem FamilyMeasurable.tail {p : Ω → ScoreProgram (Fin d) X} {fallback : X}
    (hp : FamilyMeasurable p fallback) :
    FamilyMeasurable (fun a : Ω × Euc d => consume (p a.1) a.2) fallback := by
  intro n
  have hm : Measurable (fun a : (Ω × Euc d) × (Fin n → Euc d) =>
      (a.1.1, (Fin.cons a.1.2 a.2 : Fin (n + 1) → Euc d))) := by
    refine measurable_fst.fst.prodMk (Measurable.of_eval fun i => ?_)
    cases i using Fin.cases
    · exact measurable_fst.snd
    · rename_i j
      change Measurable (fun a : (Ω × Euc d) × (Fin n → Euc d) => a.2 j)
      exact (measurable_pi_apply j).comp measurable_snd
  convert (hp (n + 1)).comp hm using 1
  funext a
  exact congrArg (observation fallback) (resume_cons (p a.1.1) n a.1.2 a.2).symm

theorem call (fallback : X) (q : Ω → SqrtDiffusion.Oracle.ScoreEvaluation (ι := Fin d))
    (next : Ω × Euc d → ScoreProgram (Fin d) X)
    (hq : Measurable (fun a => ((q a).variance, (q a).physicalPoint)))
    (hn : FamilyMeasurable next fallback) :
    FamilyMeasurable (fun a => .call (q a) (fun raw => next (a, raw))) fallback := by
  intro n
  cases n with
  | zero => exact (hq.comp measurable_fst).prodMk (measurable_const.prodMk measurable_const)
  | succ n =>
    simp only [resume_first, consume]
    exact (hn n).comp (show Measurable
      (fun a : Ω × (Fin (n + 1) → Euc d) => ((a.1, a.2 0), Fin.tail a.2)) from by fun_prop)

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem bind_observation_done (p : ScoreProgram (Fin d) X)
    (next : X → ScoreProgram (Fin d) Y) (x0 : X) (y0 : Y) (n : ℕ) (raw : Fin n → Euc d)
    (h : (observation x0 p).2.1 = true) :
    observation y0 (resume (p.bind next) n raw) =
      observation y0 (resume (next (observation x0 p).2.2) n raw) := by
  cases p with
  | done x => rfl
  | call q next => cases h

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem bind_observation_call_zero (p : ScoreProgram (Fin d) X)
    (next : X → ScoreProgram (Fin d) Y) (x0 : X) (y0 : Y)
    (h : (observation x0 p).2.1 ≠ true) :
    observation y0 (p.bind next) = ((observation x0 p).1, false, y0) := by
  cases p with
  | done x => exact False.elim (h rfl)
  | call q rest => rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem bind_resume_call (p : ScoreProgram (Fin d) X)
    (next : X → ScoreProgram (Fin d) Y) (x0 : X) (n : ℕ) (raw : Fin (n + 1) → Euc d)
    (h : (observation x0 p).2.1 ≠ true) :
    resume (p.bind next) (n + 1) raw =
      resume ((consume p (raw 0)).bind next) n (Fin.tail raw) := by
  rw [resume_first]
  cases p with
  | done x => exact False.elim (h rfl)
  | call q rest => rfl

/-- Bind uses only measurable raw-prefix selectors and the literal returned
value of the precursor. No execution-law premise occurs. -/
theorem bind_at (n : ℕ) : ∀ {Ω : Type u} [MeasurableSpace Ω]
    (p : Ω → ScoreProgram (Fin d) X) (next : Ω × X → ScoreProgram (Fin d) Y)
    (x0 : X) (y0 : Y), FamilyMeasurable p x0 → FamilyMeasurable next y0 →
    Measurable (fun a : Ω × (Fin n → Euc d) =>
      observation y0 (resume ((p a.1).bind (fun x => next (a.1, x))) n a.2)) := by
  classical
  induction n with
  | zero =>
    intro Ω _ p next x0 y0 hp hn
    classical
    have hobs := hp.initial
    have hs := hobs.snd.fst
    have hr := hobs.snd.snd
    have hyes := (hn 0).comp
      ((measurable_id.prodMk hr).prodMk (measurable_const (a := Fin.elim0)))
    have hno : Measurable (fun a : Ω => ((observation x0 (p a)).1, false, y0)) :=
      hobs.fst.prodMk (measurable_const.prodMk measurable_const)
    have hm : Measurable (fun a : Ω => if (observation x0 (p a)).2.1 = true then
        observation y0 (next (a, (observation x0 (p a)).2.2))
      else ((observation x0 (p a)).1, false, y0)) :=
      Measurable.ite (hs (measurableSet_singleton true)) hyes hno
    convert hm.comp measurable_fst using 1
    funext a
    dsimp only [Function.comp_apply, Prod.fst]
    by_cases h : (observation x0 (p a.1)).2.1 = true
    · simpa only [h, ↓reduceIte, resume] using
        bind_observation_done (p a.1) (fun x => next (a.1, x)) x0 y0 0 a.2 h
    · simpa only [h, ↓reduceIte, resume, Bool.false_eq_true] using
        bind_observation_call_zero (p a.1) (fun x => next (a.1, x)) x0 y0 h
  | succ n ih =>
    intro Ω _ p next x0 y0 hp hn
    classical
    have hobs := hp.initial
    have hs := hobs.snd.fst
    have hr := hobs.snd.snd
    have hyes := (hn (n + 1)).comp
      (((measurable_id.prodMk hr).comp measurable_fst).prodMk measurable_snd)
    have hn' : FamilyMeasurable (fun a : (Ω × Euc d) × X => next (a.1.1, a.2)) y0 :=
      hn.precomp (by fun_prop)
    have hno := (ih (fun a : Ω × Euc d => consume (p a.1) a.2)
      (fun a : (Ω × Euc d) × X => next (a.1.1, a.2)) x0 y0 hp.tail hn').comp
        (show Measurable (fun a : Ω × (Fin (n + 1) → Euc d) =>
          ((a.1, a.2 0), Fin.tail a.2)) from by fun_prop)
    have hm : Measurable (fun a : Ω × (Fin (n + 1) → Euc d) =>
        if (observation x0 (p a.1)).2.1 = true then
          observation y0 (resume (next (a.1, (observation x0 (p a.1)).2.2)) (n + 1) a.2)
        else observation y0 (resume ((consume (p a.1) (a.2 0)).bind
          (fun x => next (a.1, x))) n (Fin.tail a.2))) :=
      Measurable.ite ((hs.comp measurable_fst) (measurableSet_singleton true)) hyes hno
    convert hm using 1
    funext a
    by_cases h : (observation x0 (p a.1)).2.1 = true
    · simpa only [h, ↓reduceIte] using
        bind_observation_done (p a.1) (fun x => next (a.1, x)) x0 y0 (n + 1) a.2 h
    · simpa only [h, ↓reduceIte, Bool.false_eq_true] using congrArg (observation y0)
        (bind_resume_call (p a.1) (fun x => next (a.1, x)) x0 n a.2 h)

theorem bind (p : Ω → ScoreProgram (Fin d) X) (next : Ω × X → ScoreProgram (Fin d) Y)
    (x0 : X) (y0 : Y) (hp : FamilyMeasurable p x0) (hn : FamilyMeasurable next y0) :
    FamilyMeasurable (fun a => (p a).bind (fun x => next (a, x))) y0 :=
  fun n => bind_at n p next x0 y0 hp hn

theorem map (p : Ω → ScoreProgram (Fin d) X) (f : Ω × X → Y)
    (x0 : X) (y0 : Y) (hp : FamilyMeasurable p x0) (hf : Measurable f) :
    FamilyMeasurable (fun a => (p a).map (fun x => f (a, x))) y0 :=
  bind p (fun a => .done (f a)) x0 y0 hp (done y0 hf)

theorem ite {p q : Ω → ScoreProgram (Fin d) X} (fallback : X) {s : Set Ω}
    (hs : MeasurableSet s) (hp : FamilyMeasurable p fallback) (hq : FamilyMeasurable q fallback) :
    FamilyMeasurable (fun a => if a ∈ s then p a else q a) fallback := by
  classical
  intro n
  have hm : Measurable (fun a : Ω × (Fin n → Euc d) => if a.1 ∈ s then
      observation fallback (resume (p a.1) n a.2) else observation fallback (resume (q a.1) n a.2)) :=
    Measurable.ite (hs.preimage measurable_fst) (hp n) (hq n)
  convert hm using 1
  funext a
  dsimp only
  split_ifs <;> rfl

/-- A measurable countable index selects one already verified program family. -/
theorem select {I : Type*} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : I → Ω → ScoreProgram (Fin d) X) (fallback : X) (hp : ∀ i, FamilyMeasurable (p i) fallback)
    (index : Ω → I) (hindex : Measurable index) :
    FamilyMeasurable (fun a => p (index a) a) fallback := by
  intro n
  have hm : Measurable (fun a : (Ω × (Fin n → Euc d)) × I =>
      observation fallback (resume (p a.2 a.1.1) n a.1.2)) :=
    measurable_from_prod_countable_left (fun i => hp i n)
  exact hm.comp (measurable_id.prodMk (hindex.comp measurable_fst))

/-- Match the existing oracle compiler's exact default query and output. -/
theorem compiler_adapter (p : Ω → ScoreProgram (Fin d) (Euc d))
    (hp : FamilyMeasurable p 0) : ScoreProgramBridge.PrefixMeasurable p := by
  have he : ∀ (p : ScoreProgram (Fin d) (Euc d)) (n : ℕ) (raw : Fin n → Euc d),
      resume p n raw = ScoreProgramBridge.resume p n raw := by
    intro p n
    induction n with
    | zero => intro raw; rfl
    | succ n ih =>
      intro raw
      simp only [resume, ScoreProgramBridge.resume, ih]
      cases ScoreProgramBridge.resume p n (Fin.init raw) <;> rfl
  constructor
  · intro n
    convert (hp n).fst using 1
    funext a
    rw [he]
    cases ScoreProgramBridge.resume (p a.1) n a.2 <;> rfl
  · intro n
    convert (hp n).snd.fst using 1
    funext a
    rw [he]
    cases ScoreProgramBridge.resume (p a.1) n a.2 <;> rfl
  · intro n
    convert (hp n).snd.snd using 1
    funext a
    rw [he]
    cases ScoreProgramBridge.resume (p a.1) n a.2 <;> rfl

end DiffusionLower.Companion.ProgramMeasurability
