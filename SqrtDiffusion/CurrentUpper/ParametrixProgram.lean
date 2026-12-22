import SqrtDiffusion.Simulation.PhysicalTimeNestedMeasurable

/-! Literal bounded-drift oracle instructions. Times are elapsed panel times,
including zero; they are not encoded as positive physical noise variances. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open scoped RealInnerProductSpace

/-- A finite adaptive program, fixed before the perturbation oracle is supplied. -/
inductive DriftProgram (d : ℕ) (A : Type*) where
  | done (value : A)
  | call (time : ℝ) (point : E d) (next : E d → DriftProgram d A)

namespace DriftProgram
variable {d : ℕ} {A B : Type*}

def run (g : ℝ → E d → E d) : DriftProgram d A → A × List ((ℝ × E d) × E d)
  | .done a => (a,[])
  | .call t z next =>
    let rest := run g (next (g t z))
    (rest.1,((t,z),g t z)::rest.2)

def bind (p : DriftProgram d A) (next : A → DriftProgram d B) : DriftProgram d B :=
  match p with
  | .done a => next a
  | .call t z rest => .call t z (fun raw => bind (rest raw) next)

def map (f : A → B) (p : DriftProgram d A) : DriftProgram d B := p.bind (fun a => .done (f a))

theorem run_bind (g : ℝ → E d → E d) (p : DriftProgram d A) (next : A → DriftProgram d B) :
    run g (p.bind next)=let a:=run g p;let b:=run g (next a.1);(b.1,a.2++b.2) := by
  induction p with
  | done a => rfl
  | call t z rest ih => simp only [bind,run,ih,List.cons_append]

theorem run_map (g : ℝ → E d → E d) (f : A → B) (p : DriftProgram d A) :
    run g (p.map f)=(f (run g p).1,(run g p).2) := by
  simp only [map,run_bind,run,List.append_nil]

/-- Exact oracle count on every possible sequence of returned vectors. -/
inductive ExactCalls : ℕ → DriftProgram d A → Prop where
  | done (a : A) : ExactCalls 0 (.done a)
  | call {n : ℕ} (t : ℝ) (z : E d) (next : E d → DriftProgram d A)
      (h : ∀ raw,ExactCalls n (next raw)) : ExactCalls (n+1) (.call t z next)

theorem ExactCalls.bind {n m : ℕ} {p : DriftProgram d A} (h : ExactCalls n p)
    (next : A → DriftProgram d B) (hn : ∀ a,ExactCalls m (next a)) : ExactCalls (n+m) (p.bind next) := by
  induction h with
  | done a => simpa only [DriftProgram.bind,Nat.zero_add] using hn a
  | @call n t z next h ih =>
    simpa only [DriftProgram.bind,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ExactCalls.call t z (fun raw => (next raw).bind _) ih

theorem ExactCalls.map {n : ℕ} {p : DriftProgram d A} (h : ExactCalls n p) (f : A → B) :
    ExactCalls n (p.map f) := by
  simpa only [DriftProgram.map,Nat.add_zero] using h.bind (fun a => .done (f a)) (fun a => ExactCalls.done _)

theorem ExactCalls.run_length {n : ℕ} {p : DriftProgram d A} (h : ExactCalls n p)
    (g : ℝ → E d → E d) : (run g p).2.length=n := by
  induction h with
  | done => rfl
  | call t z next h ih => simp only [run,List.length_cons,ih]

/-- Every requested time is in the original closed panel, for arbitrary replies. -/
def Legal (H : ℝ) : DriftProgram d A → Prop
  | .done _ => True
  | .call t _ next => t∈Icc (0:ℝ) H ∧ ∀ raw,Legal H (next raw)

theorem Legal.bind {H : ℝ} {p : DriftProgram d A} (h : Legal H p)
    (next : A → DriftProgram d B) (hn : ∀ a,Legal H (next a)) : Legal H (p.bind next) := by
  induction p with
  | done a => simpa only [DriftProgram.bind,Nat.zero_add] using hn a
  | call t z rest ih => exact ⟨h.1,fun raw => ih raw (h.2 raw)⟩

theorem Legal.map {H : ℝ} {p : DriftProgram d A} (h : Legal H p) (f : A → B) : Legal H (p.map f) :=
  h.bind _ (fun _ => trivial)

def pad (n : ℕ) (t : ℝ) (z : E d) (a : A) : DriftProgram d A :=
  match n with
  | 0 => .done a
  | n+1 => .call t z (fun _ => pad n t z a)

theorem pad_exactCalls (n : ℕ) (t : ℝ) (z : E d) (a : A) : ExactCalls n (pad n t z a) := by
  induction n with
  | zero => exact ExactCalls.done _
  | succ n ih => exact ExactCalls.call _ _ _ (fun _ => ih)

theorem pad_legal (n : ℕ) {H t : ℝ} (ht : t∈Icc (0:ℝ) H) (z : E d) (a : A) : Legal H (pad n t z a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ht,fun _ => ih⟩

@[simp] theorem run_pad_value (g : ℝ → E d → E d) (n : ℕ) (t : ℝ) (z : E d) (a : A) :
    (run g (pad n t z a)).1=a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

end DriftProgram

/-- Exactly the existing physical skeleton, with literal drift instructions. -/
def parametrixSkeletonProgram (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d) :
    ℝ → List (StepSeed d) → DriftProgram d (Record d)
  | t,[] => .done (gamma t+Real.sqrt (variance eta alpha t) • leaf,1,[],0,[])
  | t,q::qs =>
    let u:=t*(1-(gaussianCoin q.1)^2)
    (parametrixSkeletonProgram d eta alpha gamma leaf u qs).bind fun inner =>
      .call u inner.1 (fun raw => .done <|
        let w:=weightScale eta alpha t u*⟪raw,q.2⟫
        (referenceDraw d eta alpha gamma u t inner.1 q.2,
          1+w*inner.2.1,w::inner.2.2.1,inner.2.2.2.1+1,inner.2.2.2.2++[(u,inner.1)]))

theorem parametrixSkeletonProgram_value (d : ℕ) (g : ℝ → E d → E d)
    (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d) (t : ℝ) (qs : List (StepSeed d)) :
    (DriftProgram.run g (parametrixSkeletonProgram d eta alpha gamma leaf t qs)).1=
      PhysicalTime.skeleton d g eta alpha gamma leaf t qs := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [parametrixSkeletonProgram,DriftProgram.run_bind,DriftProgram.run,PhysicalTime.skeleton,ih]

theorem parametrixSkeletonProgram_exactCalls (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (leaf : E d) (t : ℝ) (qs : List (StepSeed d)) :
    DriftProgram.ExactCalls qs.length (parametrixSkeletonProgram d eta alpha gamma leaf t qs) := by
  induction qs generalizing t with
  | nil => exact DriftProgram.ExactCalls.done _
  | cons q qs ih =>
    simpa only [parametrixSkeletonProgram,List.length_cons] using
      (ih _).bind _ (fun inner => DriftProgram.ExactCalls.call _ _ _ (fun raw => DriftProgram.ExactCalls.done _))

theorem parametrixSkeletonProgram_legal (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (leaf : E d) {H t : ℝ} (ht : t≤H) (qs : List (StepSeed d)) (hv : valid d t qs) :
    DriftProgram.Legal H (parametrixSkeletonProgram d eta alpha gamma leaf t qs) := by
  induction qs generalizing t with
  | nil => trivial
  | cons q qs ih =>
    apply DriftProgram.Legal.bind (ih (hv.2.2.1.le.trans ht) hv.2.2.2)
    intro inner
    exact ⟨⟨hv.2.1.le,hv.2.2.1.le.trans ht⟩,fun _ => trivial⟩

/-- The source algorithm pads invalid tapes with legal discarded evaluations.
It is fixed before g and has exactly n calls on every tape, including H=0. -/
def parametrixProgram (d n : ℕ) (eta alpha H : ℝ) (gamma : ℝ → E d) (q : Seed d n) :
    DriftProgram d (E d) := by
  classical
  let fallback:=gamma H+Real.sqrt (variance eta alpha H) • q.2.2.2
  exact if valid d H (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 then
    (parametrixSkeletonProgram d eta alpha gamma q.2.1 H (List.ofFn q.1)).map fun r =>
      if gaussianCoin q.2.2.1≤acceptance r.2.1 then r.1 else fallback
  else DriftProgram.pad n 0 (gamma 0) fallback

theorem parametrixProgram_exactCalls (d n : ℕ) (eta alpha H : ℝ) (gamma : ℝ → E d) (q : Seed d n) :
    DriftProgram.ExactCalls n (parametrixProgram d n eta alpha H gamma q) := by
  unfold parametrixProgram
  split_ifs
  · simpa only [List.length_ofFn] using (parametrixSkeletonProgram_exactCalls d eta alpha gamma q.2.1 H
      (List.ofFn q.1)).map _
  · exact DriftProgram.pad_exactCalls _ _ _ _

theorem parametrixProgram_legal (d n : ℕ) (eta alpha H : ℝ) (hH : 0≤H)
    (gamma : ℝ → E d) (q : Seed d n) : DriftProgram.Legal H (parametrixProgram d n eta alpha H gamma q) := by
  unfold parametrixProgram
  split_ifs with hv
  · exact (parametrixSkeletonProgram_legal d eta alpha gamma q.2.1 le_rfl (List.ofFn q.1) hv.1).map _
  · exact DriftProgram.pad_legal _ ⟨le_rfl,hH⟩ _ _

theorem parametrixProgram_value (d n : ℕ) (g : ℝ → E d → E d) (eta alpha H : ℝ)
    (gamma : ℝ → E d) (q : Seed d n) :
    (DriftProgram.run g (parametrixProgram d n eta alpha H gamma q)).1=
      (PhysicalTime.execute d n g eta alpha H gamma q).2.1 := by
  classical
  unfold parametrixProgram PhysicalTime.execute PhysicalTime.localStep
  split_ifs <;> simp only [DriftProgram.run_map,parametrixSkeletonProgram_value,DriftProgram.run_pad_value]
  all_goals simp

end SqrtDiffusion.CurrentUpper
