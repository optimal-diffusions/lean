import SqrtDiffusion.CurrentMatching.SeedTransition
import DiffusionLower.Model.Measurability

/-! The actual private algorithm as a measurable action on finite public
histories. No oracle is fixed when this action is constructed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.SeedDisintegration
open KernelCompiler SqrtDiffusion.Algorithm.Execution
variable {Ω Q R O : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

def rawReplies (q₀ : Q) (r₀ : R) (h : History Q R) (n : ℕ) : Fin n → R :=
  fun i => (h[i.val]?.getD (q₀,r₀)).2

theorem measurable_rawReplies (q₀ : Q) (r₀ : R) (n : ℕ) :
    Measurable (fun h : History Q R => rawReplies q₀ r₀ h n) :=
  Measurable.of_eval fun i => measurable_snd.comp (measurable_finiteList_getD i.val (q₀,r₀))

def decision (A : DiffusionLower.Algorithm Ω Q R O) (n : ℕ) (w : Ω) (r : Fin n → R) : O ⊕ Q :=
  if A.stop n w r = true then .inl (A.out n w r) else .inr (A.query n w r)

theorem measurable_decision (A : DiffusionLower.Algorithm Ω Q R O) (n : ℕ) :
    Measurable (fun p : Ω × (Fin n → R) => decision A n p.1 p.2) :=
  (measurable_inl.comp (A.measurable_out n)).ite
    ((A.measurable_stop n).eq_const true).setOf (measurable_inr.comp (A.measurable_query n))

def actionFromAlgorithm (A : DiffusionLower.Algorithm Ω Q R O) (q₀ : Q) (r₀ : R)
    (p : History Q R × Ω) : O ⊕ Q :=
  decision A p.1.length p.2 (rawReplies q₀ r₀ p.1 p.1.length)

theorem measurable_actionFromAlgorithm (A : DiffusionLower.Algorithm Ω Q R O) (q₀ : Q) (r₀ : R) :
    Measurable (actionFromAlgorithm A q₀ r₀) :=
  measurable_nat_cases (fun p : History Q R × Ω => p.1.length)
    (measurable_finiteList_length.comp measurable_fst)
    (fun n p => decision A n p.2 (rawReplies q₀ r₀ p.1 n))
    (fun n => (measurable_decision A n).comp
      (measurable_snd.prodMk ((measurable_rawReplies q₀ r₀ n).comp measurable_fst)))

def fullHistory (A : DiffusionLower.Algorithm Ω Q R O) (f : Q → R) (w : Ω) : ℕ → History Q R
  | 0 => []
  | n+1 => fullHistory A f w n ++ [(A.nthQuery f w n,f (A.nthQuery f w n))]

theorem fullHistory_length (A : DiffusionLower.Algorithm Ω Q R O) (f : Q → R) (w : Ω) (n : ℕ) :
    (fullHistory A f w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fullHistory,ih]

theorem rawReplies_fullHistory (A : DiffusionLower.Algorithm Ω Q R O)
    (q₀ : Q) (r₀ : R) (f : Q → R) (w : Ω) (n : ℕ) :
    rawReplies q₀ r₀ (fullHistory A f w n) n = A.transcript f w n := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [DiffusionLower.Algorithm.transcript_succ]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [rawReplies,fullHistory,fullHistory_length,DiffusionLower.Algorithm.nthQuery]
    · simpa [rawReplies,fullHistory,List.getElem?_append,fullHistory_length,j.isLt] using congrFun ih j

theorem actionFromAlgorithm_fullHistory (A : DiffusionLower.Algorithm Ω Q R O)
    (q₀ : Q) (r₀ : R) (f : Q → R) (w : Ω) (n : ℕ) :
    actionFromAlgorithm A q₀ r₀ (fullHistory A f w n,w) = decision A n w (A.transcript f w n) := by
  unfold actionFromAlgorithm
  rw [fullHistory_length A f w n,rawReplies_fullHistory A q₀ r₀ f w n]

def privateRun (B : History Q R × Ω → O ⊕ Q) (f : Q → R) (w : Ω) : ℕ → PrivateState Ω Q R O
  | 0 => .inr ([],w)
  | n+1 => privateStep B f (privateRun B f w n)

theorem measurable_privateRun (B : History Q R × Ω → O ⊕ Q) (hB : Measurable B)
    (f : Q → R) (hf : Measurable f) (n : ℕ) : Measurable (fun w : Ω => privateRun B f w n) := by
  induction n with
  | zero => exact measurable_inr.comp (measurable_const.prodMk measurable_id)
  | succ n ih => exact (measurable_privateStep B hB f hf).comp ih

omit [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O] in
theorem privateRun_stopped_add (B : History Q R × Ω → O ⊕ Q) (f : Q → R) (w : Ω)
    {n : ℕ} {o : O} (hn : privateRun B f w n = .inl o) (k : ℕ) :
    privateRun B f w (n+k) = .inl o := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Nat.add_succ,privateRun,ih]; rfl

theorem privateRun_running (A : DiffusionLower.Algorithm Ω Q R O) (q₀ : Q) (r₀ : R)
    (f : Q → R) (w : Ω) (n : ℕ) (hr : ∀ j < n, A.stopped f w j = false) :
    privateRun (actionFromAlgorithm A q₀ r₀) f w n = .inr (fullHistory A f w n,w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [privateRun,ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))]
    change privateReadout f (fullHistory A f w n)
      (actionFromAlgorithm A q₀ r₀ (fullHistory A f w n,w)) w = _
    rw [actionFromAlgorithm_fullHistory]
    have hs : A.stop n w (A.transcript f w n) ≠ true := by
      change A.stopped f w n ≠ true
      rw [hr n (Nat.lt_succ_self n)]
      decide
    simp [decision,hs,privateReadout,fullHistory,DiffusionLower.Algorithm.nthQuery]

theorem privateRun_haltTime (A : DiffusionLower.Algorithm Ω Q R O) (q₀ : Q) (r₀ : R)
    (f : Q → R) (w : Ω) (hh : A.Halts f w) :
    privateRun (actionFromAlgorithm A q₀ r₀) f w (A.haltTime f w+1) = .inl (A.result f w) := by
  have hr : ∀ j < A.haltTime f w, A.stopped f w j = false := by
    intro j hj
    have hlt : j < Nat.find hh := by simpa only [DiffusionLower.Algorithm.haltTime,dite_eq_left hh] using hj
    have hnot := Nat.find_min hh hlt
    simpa only [Bool.not_eq_true] using hnot
  have hs : A.stopped f w (A.haltTime f w) = true := by
    simp only [DiffusionLower.Algorithm.haltTime,dite_eq_left hh]
    exact Nat.find_spec hh
  rw [privateRun,privateRun_running A q₀ r₀ f w _ hr]
  change privateReadout f (fullHistory A f w (A.haltTime f w))
    (actionFromAlgorithm A q₀ r₀ (fullHistory A f w (A.haltTime f w),w)) w = _
  rw [actionFromAlgorithm_fullHistory]
  have hs' : A.stop (A.haltTime f w) w (A.transcript f w (A.haltTime f w)) = true := hs
  simp only [decision,hs',ite_true,privateReadout,Sum.elim_inl]
  rfl

theorem privateRun_after_halt (A : DiffusionLower.Algorithm Ω Q R O) (q₀ : Q) (r₀ : R)
    (f : Q → R) (w : Ω) (hh : A.Halts f w) {n : ℕ} (hn : A.haltTime f w < n) :
    privateRun (actionFromAlgorithm A q₀ r₀) f w n = .inl (A.result f w) := by
  have h := privateRun_stopped_add _ f w (privateRun_haltTime A q₀ r₀ f w hh)
    (n-(A.haltTime f w+1))
  have he : A.haltTime f w+1+(n-(A.haltTime f w+1)) = n := by omega
  rw [he] at h
  exact h

theorem active_iff_privateRun (A : DiffusionLower.Algorithm Ω Q R O) (q₀ : Q) (r₀ : R)
    (f : Q → R) (w : Ω) (n : ℕ) :
    A.Active f w n ↔ projectState (privateRun (actionFromAlgorithm A q₀ r₀) f w (n+1)) ∈
      Set.range (Sum.inr : History Q R → State Q R O) := by
  constructor
  · intro ha
    rw [privateRun_running A q₀ r₀ f w (n+1) (fun j hj => ha j (Nat.le_of_lt_succ hj))]
    exact ⟨fullHistory A f w (n+1),rfl⟩
  · intro ha j hj
    cases hs : A.stopped f w j with
    | false => rfl
    | true =>
      have hh : A.Halts f w := ⟨j,hs⟩
      have ht : A.haltTime f w ≤ j := by
        simp only [DiffusionLower.Algorithm.haltTime,dite_eq_left hh]
        exact Nat.find_le hs
      rw [privateRun_after_halt A q₀ r₀ f w hh (by omega)] at ha
      simp [projectState] at ha

theorem privateRun_output_iff (A : DiffusionLower.Algorithm Ω Q R O) (q₀ : Q) (r₀ : R)
    (f : Q → R) (w : Ω) (s : Set O) :
    (∃ n : ℕ, projectState (privateRun (actionFromAlgorithm A q₀ r₀) f w (n+1)) ∈ Sum.inl '' s) ↔
      A.Halts f w ∧ A.result f w ∈ s := by
  constructor
  · rintro ⟨n,o,hos,ho⟩
    have hfalse : ¬ A.Active f w n := by
      rw [active_iff_privateRun A q₀ r₀]
      rw [← ho]
      simp
    have hstop : ∃ j ≤ n, A.stopped f w j = true := by
      simpa only [DiffusionLower.Algorithm.Active,not_forall,not_false_eq_true,
        exists_prop,Bool.not_eq_false] using hfalse
    obtain ⟨j,hjn,hj⟩ := hstop
    have hh : A.Halts f w := ⟨j,hj⟩
    have ht : A.haltTime f w ≤ n := by
      simp only [DiffusionLower.Algorithm.haltTime,dite_eq_left hh]
      exact (Nat.find_le hj).trans hjn
    rw [privateRun_after_halt A q₀ r₀ f w hh (by omega)] at ho
    change Sum.inl o = Sum.inl (A.result f w) at ho
    exact ⟨hh,Sum.inl.inj ho ▸ hos⟩
  · rintro ⟨hh,hs⟩
    refine ⟨A.haltTime f w,A.result f w,hs,?_⟩
    rw [privateRun_haltTime A q₀ r₀ f w hh]
    rfl

end SqrtDiffusion.CurrentMatching.SeedDisintegration
