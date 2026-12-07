import SqrtDiffusion.Probability.FiniteStopping

/-!
# Consistency of first-stop truncation

A single family of prefix decisions is used at every horizon. Truncation keeps
all observations through the first decision, so the first-stop time and flag
can still be recovered from the truncated history.
-/

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion

variable {X : ℕ → Type*}

/-- One coherent decision family, restricted to a finite horizon. -/
abbrev prefixDecisions (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (n : ℕ) :
    (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool := fun i ↦ σ i

theorem firstStop_le_of_stop {n : ℕ}
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) (i : Fin (n + 1))
    (hi : σ i (frestrictLe₂ (Nat.le_of_lt_succ i.isLt) x) = true) :
    firstStop σ x ≤ i := by
  by_contra h
  exact firstStop_no_earlier σ x i (lt_of_not_ge h) hi

theorem le_firstStop_iff {n : ℕ}
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) {j : ℕ} (hj : j ≤ n + 1) :
    j ≤ firstStop σ x ↔ ∀ i : Fin (n + 1), (i : ℕ) < j →
      σ i (frestrictLe₂ (Nat.le_of_lt_succ i.isLt) x) ≠ true := by
  constructor
  · intro h i hi
    exact firstStop_no_earlier σ x i (hi.trans_le h)
  · intro h
    by_contra hn
    have ht : firstStop σ x ≤ n := by omega
    exact h ⟨firstStop σ x, Nat.lt_succ_of_le ht⟩ (lt_of_not_ge hn)
      (firstStop_is_stop σ x ht)

theorem firstStop_truncateAtFirstStop {n : ℕ} (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) :
    firstStop σ (truncateAtFirstStop a σ x) = firstStop σ x := by
  have hp (k : ℕ) (hk : k ≤ n) (ht : k ≤ firstStop σ x) :
      frestrictLe₂ hk (truncateAtFirstStop a σ x) = frestrictLe₂ hk x := by
    funext j
    exact truncateAtFirstStop_prefix a σ x ⟨j, mem_Iic.mpr (le_trans (mem_Iic.mp j.2) hk)⟩ (le_trans (mem_Iic.mp j.2) ht)
  apply le_antisymm
  · by_cases ht : firstStop σ x ≤ n
    · apply firstStop_le_of_stop σ _ ⟨firstStop σ x, Nat.lt_succ_of_le ht⟩
      rw [hp _ ht le_rfl]
      exact firstStop_is_stop σ x ht
    · exact (firstStop_le_succ σ _).trans (by omega)
  · apply (le_firstStop_iff σ _ (firstStop_le_succ σ x)).mpr
    intro i hi
    rw [hp _ (Nat.le_of_lt_succ i.isLt) hi.le]
    exact firstStop_no_earlier σ x i hi

@[simp]
theorem firstStopFlag_truncateAtFirstStop {n : ℕ} (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) :
    firstStopFlag σ (truncateAtFirstStop a σ x) = firstStopFlag σ x := by
  simp only [firstStopFlag, firstStop_truncateAtFirstStop]

theorem truncateAtFirstStop_eq_self_of_flag_false {n : ℕ} (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) (h : firstStopFlag σ x ≠ true) :
    truncateAtFirstStop a σ x = x := by
  have ht : n < firstStop σ x := lt_of_not_ge (fun ht ↦ h ((firstStopFlag_eq_true σ x).mpr ht))
  funext j
  exact truncateAtFirstStop_prefix a σ x j ((mem_Iic.mp j.2).trans ht.le)

/-- Appending one observed coordinate to a recorded prefix. -/
def historyAppend (n : ℕ) (x : Π j : Iic n, X j) (y : X (n + 1)) :
    Π j : Iic (n + 1), X j :=
  IicProdIoc n (n + 1) (x, fun i ↦ (Nat.mem_Ioc_succ.1 i.2).symm ▸ y)

@[simp]
theorem historyAppend_prefix (n : ℕ) (x : Π j : Iic n, X j) (y : X (n + 1)) :
    frestrictLe₂ n.le_succ (historyAppend n x y) = x := by
  exact congrFun (frestrictLe₂_comp_IicProdIoc n.le_succ) _

theorem le_firstStop_prefix_iff
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) {m n : ℕ} (hmn : m ≤ n)
    (x : Π j : Iic n, X j) {j : ℕ} (hj : j ≤ m + 1) :
    j ≤ firstStop (prefixDecisions σ m) (frestrictLe₂ hmn x) ↔
      j ≤ firstStop (prefixDecisions σ n) x := by
  rw [le_firstStop_iff _ _ hj, le_firstStop_iff _ _ (hj.trans (Nat.add_le_add_right hmn 1))]
  constructor
  · intro h i hi
    have him : (i : ℕ) < m + 1 := hi.trans_le hj
    exact h ⟨i, him⟩ hi
  · intro h i hi
    exact h ⟨i, lt_of_lt_of_le i.isLt (Nat.add_le_add_right hmn 1)⟩ hi

theorem truncateAtFirstStop_prefix_coherent (a : ∀ i, X i)
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) {m n : ℕ} (hmn : m ≤ n)
    (x : Π j : Iic n, X j) :
    frestrictLe₂ hmn (truncateAtFirstStop a (prefixDecisions σ n) x) =
      truncateAtFirstStop a (prefixDecisions σ m) (frestrictLe₂ hmn x) := by
  funext j
  change (if (j : ℕ) ≤ firstStop (prefixDecisions σ n) x then _ else _) = _
  simp only [truncateAtFirstStop, le_firstStop_prefix_iff σ hmn x ((mem_Iic.mp j.2).trans (Nat.le_succ m))]
  rfl

@[simp]
theorem historyAppend_last (n : ℕ) (x : Π j : Iic n, X j) (y : X (n + 1)) :
    historyAppend n x y ⟨n + 1, mem_Iic.mpr le_rfl⟩ = y := by
  simp [historyAppend, IicProdIoc]

theorem truncateAtFirstStop_historyAppend (a : ∀ i, X i)
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (n : ℕ)
    (x : Π j : Iic n, X j) (y : X (n + 1)) :
    truncateAtFirstStop a (prefixDecisions σ (n + 1)) (historyAppend n x y) =
      historyAppend n (truncateAtFirstStop a (prefixDecisions σ n) x)
        (if firstStopFlag (prefixDecisions σ n) x = true then a (n + 1) else y) := by
  have hp := truncateAtFirstStop_prefix_coherent a σ n.le_succ (historyAppend n x y)
  simp only [historyAppend_prefix] at hp
  funext j
  by_cases hj : (j : ℕ) ≤ n
  · simpa only [frestrictLe₂_apply, historyAppend, IicProdIoc, dite_eq_left hj] using
      congrFun hp ⟨j, mem_Iic.mpr hj⟩
  · have hje : (j : ℕ) = n + 1 := by have := mem_Iic.mp j.2; omega
    have je : j = ⟨n + 1, mem_Iic.mpr le_rfl⟩ := Subtype.ext hje
    subst j
    rw [historyAppend_last]
    have ht := le_firstStop_prefix_iff σ n.le_succ (historyAppend n x y) (j := n + 1) le_rfl
    rw [historyAppend_prefix] at ht
    simp only [truncateAtFirstStop, historyAppend_last, ← ht]
    by_cases hs : firstStopFlag (prefixDecisions σ n) x = true
    · have hs' := (firstStopFlag_eq_true _ _).mp hs
      simp [hs, show ¬ n + 1 ≤ firstStop (prefixDecisions σ n) x by omega]
    · have hs' : ¬ firstStop (prefixDecisions σ n) x ≤ n :=
        fun h ↦ hs ((firstStopFlag_eq_true _ _).mpr h)
      simp [hs, show n + 1 ≤ firstStop (prefixDecisions σ n) x by omega]

/-- Stopping at the initial coordinate retains that coordinate and records time zero. -/
theorem firstStop_eq_zero_of_initial {n : ℕ}
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j)
    (h : σ ⟨0, Nat.zero_lt_succ n⟩ (frestrictLe₂ (Nat.zero_le n) x) = true) :
    firstStop σ x = 0 :=
  Nat.eq_zero_of_le_zero (firstStop_le_of_stop σ x ⟨0, Nat.zero_lt_succ n⟩ h)

@[simp]
theorem firstStop_never (n : ℕ) (x : Π j : Iic n, X j) :
    firstStop (fun _ _ ↦ false) x = n + 1 := by
  apply le_antisymm (firstStop_le_succ _ _)
  apply (le_firstStop_iff _ _ le_rfl).mpr
  simp

@[simp]
theorem firstStopFlag_never (n : ℕ) (x : Π j : Iic n, X j) :
    firstStopFlag (fun _ _ ↦ false) x = false := by
  simp [firstStopFlag]

@[simp]
theorem truncateAtFirstStop_never (a : ∀ i, X i) (n : ℕ) (x : Π j : Iic n, X j) :
    truncateAtFirstStop a (fun _ _ ↦ false) x = x :=
  truncateAtFirstStop_eq_self_of_flag_false a _ x (by simp)

@[simp]
theorem truncateAtFirstStop_zero (a : ∀ i, X i)
    (σ : (i : Fin 1) → (Π j : Iic (i : ℕ), X j) → Bool) (x : Π j : Iic 0, X j) :
    truncateAtFirstStop a σ x = x := by
  funext j
  have hj : (j : ℕ) = 0 := by have := mem_Iic.mp j.2; omega
  exact truncateAtFirstStop_prefix a σ x j (by simp [hj])

section Measurable
variable [∀ i, MeasurableSpace (X i)]

theorem measurable_historyAppend (n : ℕ) :
    Measurable (fun p : (Π j : Iic n, X j) × X (n + 1) ↦ historyAppend n p.1 p.2) :=
  measurable_IicProdIoc.comp (measurable_fst.prodMk
    ((MeasurableEquiv.piSingleton n).measurable.comp measurable_snd))

theorem measurable_historyAppend_left (n : ℕ) (x : Π j : Iic n, X j) :
    Measurable (historyAppend n x) :=
  (measurable_historyAppend n).comp measurable_prodMk_left

end Measurable
end SqrtDiffusion
