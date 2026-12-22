import DiffusionLower.Model.Measurability

/-! Transcript bookkeeping for compiling two consecutive oracle
programs into a single program. The first program does not see the
fresh seed. Each tested stopping decision reads a true prefix only. -/
open MeasureTheory
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 900000

variable {X Q R Z : Type*} [MeasurableSpace X] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace Z] [Inhabited R]

def sequentialPrefix {n : ℕ} (t : Fin n → R) (k : ℕ) : Fin k → R :=
  fun i => if h : i.val<n then t ⟨i.val,h⟩ else default

def sequentialSuffix {n : ℕ} (t : Fin n → R) (k l : ℕ) : Fin l → R :=
  fun i => if h : k+i.val<n then t ⟨k+i.val,h⟩ else default

theorem measurable_sequentialPrefix (n k : ℕ) :
    Measurable (fun t : Fin n → R => sequentialPrefix t k) := by
  apply Measurable.of_eval
  intro i
  unfold sequentialPrefix
  split <;> first | exact measurable_pi_apply _ | exact measurable_const

theorem measurable_sequentialSuffix (n k l : ℕ) :
    Measurable (fun t : Fin n → R => sequentialSuffix t k l) := by
  apply Measurable.of_eval
  intro i
  unfold sequentialSuffix
  split <;> first | exact measurable_pi_apply _ | exact measurable_const

omit [MeasurableSpace R] in
theorem sequentialPrefix_snoc {n k : ℕ} (hk : k≤n) (t : Fin n → R) (a : R) :
    sequentialPrefix (Fin.snoc t a) k=sequentialPrefix t k := by
  funext i
  have h : i.val<n := i.isLt.trans_le hk
  have h' : i.val<n+1 := h.trans (Nat.lt_succ_self _)
  simp only [sequentialPrefix,dite_eq_left h,dite_eq_left h']
  exact Fin.snoc_castSucc (α:=fun _ => R) a t ⟨i.val,h⟩

omit [MeasurableSpace R] in
theorem sequentialPrefix_self {n : ℕ} (t : Fin n → R) : sequentialPrefix t n=t := by
  funext i
  simp only [sequentialPrefix,dite_eq_left i.isLt,Fin.eta]

omit [MeasurableSpace R] in
theorem sequentialSuffix_zero {n : ℕ} (t : Fin n → R) (k : ℕ) :
    sequentialSuffix t k 0=Fin.elim0 := by
  funext i
  exact i.elim0

omit [MeasurableSpace R] in
theorem sequentialSuffix_snoc {n k l : ℕ} (hkl : n=k+l) (t : Fin n → R) (a : R) :
    sequentialSuffix (Fin.snoc t a) k (l+1)=Fin.snoc (sequentialSuffix t k l) a := by
  subst n
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h : k+l<k+l+1 := Nat.lt_succ_self _
    simp only [sequentialSuffix,Fin.val_last,dite_eq_left h,Fin.snoc_last]
    exact Fin.snoc_last (α:=fun _ => R) a t
  · have h : k+j.val<k+l := by omega
    have h' : k+j.val<k+l+1 := h.trans (Nat.lt_succ_self _)
    simp only [sequentialSuffix,Fin.val_castSucc,dite_eq_left h,dite_eq_left h',Fin.snoc_castSucc]
    exact Fin.snoc_castSucc (α:=fun _ => R) a t ⟨k+j.val,h⟩

variable (A : Algorithm X Q R Z)

def sequentialFirstStop (n : ℕ) (x : X) (t : Fin n → R) : ℕ := by
  classical
  exact if h : ∃ k, k≤n ∧ A.stop k x (sequentialPrefix t k)=true then Nat.find h else n+1

theorem sequentialFirstStop_eq_none {n : ℕ} {x : X} {t : Fin n → R}
    (h : ∀ k≤n, A.stop k x (sequentialPrefix t k)=false) :
    sequentialFirstStop A n x t=n+1 := by
  classical
  unfold sequentialFirstStop
  refine dite_eq_right ?_
  rintro ⟨k,hk,hs⟩
  have := h k hk
  rw [hs] at this
  contradiction

theorem sequentialFirstStop_eq_some {n k : ℕ} {x : X} {t : Fin n → R}
    (hk : k≤n) (hs : A.stop k x (sequentialPrefix t k)=true)
    (hp : ∀ j<k, A.stop j x (sequentialPrefix t j)=false) :
    sequentialFirstStop A n x t=k := by
  classical
  let h : ∃ k, k≤n ∧ A.stop k x (sequentialPrefix t k)=true := ⟨k,hk,hs⟩
  unfold sequentialFirstStop
  rw [dite_eq_left h]
  refine le_antisymm (Nat.find_le ⟨hk,hs⟩) ?_
  by_contra! hlt
  have H := hp (Nat.find h) hlt
  rw [(Nat.find_spec h).2] at H
  contradiction

theorem sequentialFirstStop_eq_iff {n k : ℕ} {x : X} {t : Fin n → R} (hk : k≤n) :
    sequentialFirstStop A n x t=k ↔
      A.stop k x (sequentialPrefix t k)=true ∧
        (∀ j<k, A.stop j x (sequentialPrefix t j)=false) := by
  constructor
  · intro hp
    classical
    by_cases h : ∃ k, k≤n ∧ A.stop k x (sequentialPrefix t k)=true
    · have he : Nat.find h=k := by simpa only [sequentialFirstStop,dite_eq_left h] using hp
      refine ⟨he ▸ (Nat.find_spec h).2,fun j hj => ?_⟩
      have hse := Nat.find_min h (he.symm ▸ hj)
      exact Bool.eq_false_iff.2 (fun ht => hse ⟨(le_of_lt hj).trans hk,ht⟩)
    · have he : n+1=k := by simpa only [sequentialFirstStop,dite_eq_right h] using hp
      omega
  · rintro ⟨hs,hp⟩
    exact sequentialFirstStop_eq_some A hk hs hp

theorem sequentialFirstStop_le_or_sentinel (n : ℕ) (x : X) (t : Fin n → R) :
    sequentialFirstStop A n x t≤n ∨ sequentialFirstStop A n x t=n+1 := by
  classical
  unfold sequentialFirstStop
  split
  · rename_i h
    exact Or.inl (Nat.find_spec h).1
  · exact Or.inr rfl

theorem measurable_sequentialStopPrefix (n k : ℕ) :
    Measurable (fun p : X × (Fin n → R) => A.stop k p.1 (sequentialPrefix p.2 k)) :=
  (A.measurable_stop k).comp (measurable_fst.prodMk ((measurable_sequentialPrefix n k).comp measurable_snd))

theorem measurable_sequentialFirstStop (n : ℕ) :
    Measurable (fun p : X × (Fin n → R) => sequentialFirstStop A n p.1 p.2) := by
  apply measurable_to_countable'
  intro k
  change MeasurableSet {p : X × (Fin n → R) | sequentialFirstStop A n p.1 p.2=k}
  by_cases hk : k≤n
  · have hE : {p : X × (Fin n → R) | sequentialFirstStop A n p.1 p.2=k} =
        {p | A.stop k p.1 (sequentialPrefix p.2 k)=true} ∩
          ⋂ (j : ℕ), ⋂ (_ : j<k), {p | A.stop j p.1 (sequentialPrefix p.2 j)=false} := by
      ext p
      simpa only [Set.mem_ofPred,Set.mem_inter_iff,Set.mem_iInter] using
        (sequentialFirstStop_eq_iff A (x:=p.1) (t:=p.2) hk)
    rw [hE]
    exact ((measurable_sequentialStopPrefix A n k) (measurableSet_singleton _)).inter
      (MeasurableSet.iInter (fun j => MeasurableSet.iInter
        (fun _ => (measurable_sequentialStopPrefix A n j) (measurableSet_singleton _))))
  · by_cases he : k=n+1
    · subst k
      have hE : {p : X × (Fin n → R) | sequentialFirstStop A n p.1 p.2=n+1} =
          ⋂ (j : ℕ), ⋂ (_ : j≤n), {p | A.stop j p.1 (sequentialPrefix p.2 j)=false} := by
        ext p
        simp only [Set.mem_ofPred,Set.mem_iInter]
        constructor
        · intro H j hj
          by_contra h0
          have ht : A.stop j p.1 (sequentialPrefix p.2 j)=true := Bool.eq_true_of_not_eq_false h0
          let hw : ∃ k, k≤n ∧ A.stop k p.1 (sequentialPrefix p.2 k)=true := ⟨j,hj,ht⟩
          have hR := (Nat.find_spec hw).1
          rw [show Nat.find hw=sequentialFirstStop A n p.1 p.2 by
            simp only [sequentialFirstStop,dite_eq_left hw],H] at hR
          omega
        · exact sequentialFirstStop_eq_none A
      rw [hE]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter
        (fun _ => (measurable_sequentialStopPrefix A n j) (measurableSet_singleton _)))
    · have hE : {p : X × (Fin n → R) | sequentialFirstStop A n p.1 p.2=k}=∅ := by
        ext p
        simp only [Set.mem_ofPred,Set.mem_empty_iff_false,iff_false]
        intro hp
        exact (sequentialFirstStop_le_or_sentinel A n p.1 p.2).elim (fun h => hk (hp ▸ h)) (fun h => he (hp ▸ h))
      rw [hE]
      exact MeasurableSet.empty

end
end DiffusionLower.Revision20261203
