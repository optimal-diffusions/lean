import DiffusionLower.Revision20261203.PreprocessingWrappedOracleBorel
import DiffusionLower.Revision20261203.PreprocessingWrappedPrivateVisibility
import DiffusionLower.Revision20261203.PreprocessingWrappedAdaptiveBundles

/-! The actual masked oracle is causally one-read, and the discrepancy
charges exactly the single selected replacement book, even with true
conditionally sampled observations in each exposed bundle. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 750000
variable {r m k : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]

def wrappedActualPick (c : I → Euc r) (q : WrappedPhysicalQuery r m) : Option I :=
  wrappedPublicActiveLabel c q.1.1 (physicalBlockSplit r m q.2).1

omit [DecidableEq I] [∀ i : I, Nonempty {j : I // j≠i}] in
theorem wrapped_actual_pick_measurable_fiber (c : I → Euc r) (i : I) :
    MeasurableSet {q : WrappedPhysicalQuery r m | wrappedActualPick c q=some i} := by
  have h (q : WrappedPhysicalQuery r m) : wrappedActualPick c q=some i ↔
      2/3<wrappedPublicLabelPosterior c (physicalBlockSplit r m q.2).1 q.1.1 i :=
    wrappedPublicActiveLabel_eq_some c q.1.2 _ i
  simp_rw [h]
  apply measurableSet_lt measurable_const
  unfold wrappedPublicLabelPosterior
  have H (j : I) : Measurable (fun q : WrappedPhysicalQuery r m =>
      gaussianKernel r (1+q.1.1) ((physicalBlockSplit r m q.2).1-c j)) := by
    unfold gaussianKernel WrappedPhysicalQuery
    fun_prop
  exact (H i).div (Finset.measurable_sum _ (fun j _ => H j))

def wrappedPrivatePublicScore (c : I → Euc r) (v : ℝ) : Field (r+m) :=
  let base := physicalShiftGaussian v (0:Euc m)
  exactScore (wrappedGatedAmbientPrior c (fun _ _ => 0) (fun _ => base) base)

def wrappedPrivateLocalClip (c : I → Euc r) (i : I) (n : Fin k → ℕ)
    (ell v eps : ℝ) (p : WrappedPrivateBook m n) (q : WrappedPhysicalQuery r m) :
    Euc (r+m) :=
  wrappedScoreClip q.1.1 eps (gradient (fun y => log (wrappedLocalRatio c i
    (fun g => wrappedCloudActivation (p.2.1-wrappedLabelConeMaximum c i g))
    p.2.2 ell v q.1.1 y)) q.2)

theorem wrapped_actual_oracle_active_formula (c : I → Euc r) (n : Fin k → ℕ)
    (ell v T eps : ℝ) (J : Finset I) (p : I → WrappedPrivateBook m n)
    (q : WrappedPhysicalQuery r m) (i : I) (h : wrappedActualPick c q=some i) :
    wrappedPrivateBookOracle c n ell v T eps J p q =
      wrappedPrivatePublicScore c v q.1.1 q.2 + wrappedTimeGate T q.1.1 •
        (if i∈J then wrappedResponsibilityGate (wrappedPublicLabelPosterior c
          (physicalBlockSplit r m q.2).1 q.1.1 i) • wrappedPrivateLocalClip c i n ell v eps (p i) q else 0) := by
  have W := (wrappedPublicActiveLabel_eq_some c q.1.2 (physicalBlockSplit r m q.2).1 i).1 h
  let b := wrappedPrivatePublicScore (m:=m) c v
  let A := wrappedActualManuscriptGate c (fun i => (p i).2.1)
  have E := wrapped_clipped_oracle_eq_single_when_active b c A (fun j => n (p j).1)
    (fun j => (p j).2.2) ell v T eps J q.1.2 q.2 i W
  rw [wrapped_single_correction_is_literal_local] at E
  exact E

theorem wrapped_actual_oracle_no_active (c : I → Euc r) (n : Fin k → ℕ)
    (ell v T eps : ℝ) (J : Finset I) (p : I → WrappedPrivateBook m n)
    (q : WrappedPhysicalQuery r m) (h : ¬∃ i, wrappedActualPick c q=some i) :
    wrappedPrivateBookOracle c n ell v T eps J p q = wrappedPrivatePublicScore c v q.1.1 q.2 := by
  have W (i : I) : wrappedPublicLabelPosterior c (physicalBlockSplit r m q.2).1 q.1.1 i≤2/3 := by
    by_contra! H
    exact h ⟨i,(wrappedPublicActiveLabel_eq_some c q.1.2 _ i).2 H⟩
  exact wrapped_clipped_oracle_eq_public_off_active _ c
    (wrappedActualManuscriptGate c (fun i => (p i).2.1)) (fun j => n (p j).1)
    (fun j => (p j).2.2) ell v T eps J q.1.1 q.2 W

omit [Nonempty I] in
theorem wrapped_actual_oracle_outside_time (c : I → Euc r) (n : Fin k → ℕ)
    {ell v T eps : ℝ} (hT : 0<T) (J : Finset I) (p : I → WrappedPrivateBook m n)
    (q : WrappedPhysicalQuery r m) (h : q.1.1≤1/2 ∨ 2*T≤q.1.1) :
    wrappedPrivateBookOracle c n ell v T eps J p q = wrappedPrivatePublicScore c v q.1.1 q.2 :=
  wrapped_clipped_oracle_eq_public_outside_time _ c
    (wrappedActualManuscriptGate c (fun i => (p i).2.1)) (fun j => n (p j).1)
    (fun j => (p j).2.2) ell v eps J hT h q.2

theorem wrapped_actual_book_oracle_one_read (c : I → Euc r) (n : Fin k → ℕ)
    (ell v T eps : ℝ) (J : Finset I) (p p' : I → WrappedPrivateBook m n) (q : WrappedPhysicalQuery r m)
    (h : ∀ i, wrappedActualPick c q=some i → p' i=p i) :
    wrappedPrivateBookOracle c n ell v T eps J p' q = wrappedPrivateBookOracle c n ell v T eps J p q := by
  by_cases H : ∃ i, wrappedActualPick c q=some i
  · obtain ⟨i,hi⟩ := H
    rw [wrapped_actual_oracle_active_formula c n ell v T eps J p' q i hi,
      wrapped_actual_oracle_active_formula c n ell v T eps J p q i hi,h i hi]
  · rw [wrapped_actual_oracle_no_active c n ell v T eps J p' q H,
      wrapped_actual_oracle_no_active c n ell v T eps J p q H]

theorem wrapped_actual_masked_disagreement_single_local (c : I → Euc r) (n : Fin k → ℕ)
    {ell v T eps : ℝ} (hT : 0<T) (J : Finset I) (p p' : I → WrappedPrivateBook m n)
    (q : WrappedPhysicalQuery r m)
    (h : ∀ i∈J,p' i=p i)
    (hd : wrappedPrivateBookOracle c n ell v T eps Finset.univ p' q ≠
      wrappedPrivateBookOracle c n ell v T eps J p q) :
    1/2<q.1.1 ∧ q.1.1<2*T ∧ ∃ i∉J, wrappedActualPick c q=some i ∧
      wrappedPrivateCorrectionVisible c i n ell v q.1.1 eps q.2 (p' i) := by
  have hWin : 1/2<q.1.1 ∧ q.1.1<2*T := by
    by_contra! HH
    have hOut : q.1.1≤1/2 ∨ 2*T≤q.1.1 := by
      by_cases H : 1/2<q.1.1
      · exact Or.inr (HH H)
      · exact Or.inl (le_of_not_gt H)
    exact hd ((wrapped_actual_oracle_outside_time c n hT Finset.univ p' q hOut).trans
      (wrapped_actual_oracle_outside_time c n hT J p q hOut).symm)
  refine ⟨hWin.1,hWin.2,?_⟩
  by_cases H : ∃ i, wrappedActualPick c q=some i
  · obtain ⟨i,hi⟩ := H
    have h1 := wrapped_actual_oracle_active_formula c n ell v T eps Finset.univ p' q i hi
    have h2 := wrapped_actual_oracle_active_formula c n ell v T eps J p q i hi
    have hI : i∉J := by
      intro hJ
      apply hd
      rw [h1,h2,ite_eq_left (Finset.mem_univ i),ite_eq_left hJ,h i hJ]
    refine ⟨i,hI,hi,?_⟩
    intro H0
    have H' : wrappedPrivateLocalClip c i n ell v eps (p' i) q=0 := H0
    apply hd
    rw [h1,h2,ite_eq_left (Finset.mem_univ i),ite_eq_right hI,H',smul_zero]
  · exact (hd ((wrapped_actual_oracle_no_active c n ell v T eps Finset.univ p' q H).trans
      (wrapped_actual_oracle_no_active c n ell v T eps J p q H).symm)).elim

variable {X : Type*} [MeasurableSpace X]

theorem wrapped_actual_masked_visibility_from_one_book
    (c : I → Euc r) (n : Fin k → ℕ) {ell v T eps : ℝ} (hT : 0<T)
    (ν : I → Measure X) [∀ i,IsProbabilityMeasure (ν i)] (book : X → WrappedPrivateBook m n)
    (hBook : Measurable book) (J : Finset I) (x : I → X) (q : WrappedPhysicalQuery r m)
    {b : ℝ≥0∞} (hV : ∀ i, wrappedActualPick c q=some i → 1/2<q.1.1 → q.1.1<2*T →
      (ν i).map book {p | wrappedPrivateCorrectionVisible c i n ell v q.1.1 eps q.2 p}≤b) :
    (Measure.pi ν) {y |
      wrappedPrivateBookOracle c n ell v T eps Finset.univ (book ∘ keepExposed J x y) q≠
        wrappedPrivateBookOracle c n ell v T eps J (book ∘ x) q} ≤ b := by
  let E := {y | wrappedPrivateBookOracle c n ell v T eps Finset.univ (book ∘ keepExposed J x y) q≠
    wrappedPrivateBookOracle c n ell v T eps J (book ∘ x) q}
  have HD (y : I → X) (hy : y∈E) :=
    wrapped_actual_masked_disagreement_single_local c n hT J (book ∘ x)
      (book ∘ keepExposed J x y) q (fun i hi => by simp [keepExposed,hi]) hy
  by_cases H : ∃ i, wrappedActualPick c q=some i
  · obtain ⟨i,hi⟩ := H
    by_cases hTq : 1/2<q.1.1 ∧ q.1.1<2*T
    · let A := {p | wrappedPrivateCorrectionVisible c i n ell v q.1.1 eps q.2 p}
      let f := fun y : I → X => book (y i)
      have hSub : E ⊆ f ⁻¹' A := by
        intro y hy
        obtain ⟨_,_,j,hj,Hj,hVj⟩ := HD y hy
        have hij : j=i := Option.some.inj (Hj.symm.trans hi)
        subst j
        simp only [Function.comp_apply,keepExposed,hj,ite_false] at hVj
        exact hVj
      refine (measure_mono hSub).trans ?_
      have hf : Measurable f := hBook.comp (measurable_pi_apply i)
      refine (Measure.le_map_apply hf.aemeasurable _).trans ?_
      rw [show f=book ∘ Function.eval i from rfl,←Measure.map_map hBook (measurable_pi_apply i),
        (measurePreserving_eval ν i).map_eq]
      exact hV i hi hTq.1 hTq.2
    · have hE : E=∅ := eq_empty_iff_forall_notMem.2 (fun y hy => hTq ⟨(HD y hy).1,(HD y hy).2.1⟩)
      change (Measure.pi ν) E≤b
      rw [hE,measure_empty]
      exact zero_le
  · have hE : E=∅ := eq_empty_iff_forall_notMem.2 (fun y hy => by
      obtain ⟨_,_,i,_,hi,_⟩ := HD y hy
      exact H ⟨i,hi⟩)
    change (Measure.pi ν) E≤b
    rw [hE,measure_empty]
    exact zero_le

end
end DiffusionLower.Revision20261203
