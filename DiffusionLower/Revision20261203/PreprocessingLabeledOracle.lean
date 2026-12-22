import DiffusionLower.Revision20261203.PreprocessingLabelGeometry
import DiffusionLower.Dense.RevisedWeights

/-! The actual labeled dense oracle of Remark 3.8: a public gate selects
at most one book, and the returned payload score is conditioned on that
book alone. The gate's definition is independent of all private books. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I : Type*} [Fintype I] {r m M : ℕ}

def denseLabelWeight (c : I → Euc r) (t : ℝ) (z : Euc r) (i : I) : ℝ :=
  Real.exp (-‖z-c i‖^2/(2*t)) / ∑ j, Real.exp (-‖z-c j‖^2/(2*t))

def denseLabelReferenceScore (c : I → Euc r) (t : ℝ) (z : Euc r) : Euc r :=
  t⁻¹ • ((∑ i, denseLabelWeight c t z i • c i)-z)

theorem denseLabelWeight_nonneg (c : I → Euc r) (t : ℝ) (z : Euc r) (i : I) :
    0 ≤ denseLabelWeight c t z i :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _))

theorem sum_denseLabelWeight [Nonempty I] (c : I → Euc r) (t : ℝ) (z : Euc r) :
    (∑ i, denseLabelWeight c t z i)=1 := by
  unfold denseLabelWeight
  rw [← Finset.sum_div,div_self]
  obtain ⟨j⟩ := ‹Nonempty I›
  exact ((Real.exp_pos _).trans_le (Finset.single_le_sum
    (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ j))).ne'

theorem denseLabelWeight_moreThanHalf_unique (c : I → Euc r) (t : ℝ) (z : Euc r) {i j : I}
    (hi : 1/2 < denseLabelWeight c t z i) (hj : 1/2 < denseLabelWeight c t z j) : i=j := by
  classical
  let _ : Nonempty I := ⟨i⟩
  by_contra h
  have hW : denseLabelWeight c t z i+denseLabelWeight c t z j ≤ 1 := by
    have hPair : {i,j} ⊆ (Finset.univ : Finset I) := Finset.subset_univ _
    have hPart := Finset.sum_le_sum_of_subset_of_nonneg (f:=denseLabelWeight c t z)
      hPair (fun k _ _ => denseLabelWeight_nonneg c t z k)
    simpa only [Finset.sum_insert (show i∉({j}:Finset I) by simpa using h),Finset.sum_singleton,
      sum_denseLabelWeight] using hPart
  linarith

def denseLabelSelected (c : I → Euc r) (T : ℝ) (z : Euc r) : Option I := by
  classical
  exact if h : ∃ i, 1/2 < denseLabelWeight c T z i then some (Classical.choose h) else none

theorem denseLabelSelected_eq_some (c : I → Euc r) (T : ℝ) (z : Euc r) (j : I) :
    denseLabelSelected c T z = some j ↔ 1/2 < denseLabelWeight c T z j := by
  classical
  unfold denseLabelSelected
  by_cases Ex : ∃ i, 1/2 < denseLabelWeight c T z i
  · rw [dite_eq_left Ex,Option.some.injEq]
    exact ⟨fun h => h ▸ Classical.choose_spec Ex,
      fun h => denseLabelWeight_moreThanHalf_unique c T z (Classical.choose_spec Ex) h⟩
  · rw [dite_eq_right Ex]
    refine ⟨?_,fun h => (Ex ⟨j,h⟩).elim⟩
    intro h
    cases h

theorem measurableSet_denseLabelSelected (c : I → Euc r) (T : ℝ) (j : I) :
    MeasurableSet {z | denseLabelSelected c T z=some j} := by
  simp_rw [denseLabelSelected_eq_some]
  apply measurableSet_lt measurable_const
  have hF (i : I) : Measurable (fun z : Euc r => Real.exp (-‖z-c i‖^2/(2*T))) := by fun_prop
  exact (hF j).div (Finset.measurable_sum _ (fun i _ => hF i))

def actualLabeledDenseApprox (books : I → Dense.Revised.Book m M)
    (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ)
    (t : ℝ) (z : Euc r) (x : Euc m) : Euc r × Euc m :=
  (denseLabelReferenceScore c t z,
    exactScore (Cloud.Revised.reference m) t x +
      ζ t • ∑ j, ψ (denseLabelWeight c T z j) •
        (Dense.Revised.oracle (books j) β K E t x-exactScore (Cloud.Revised.reference m) t x))

theorem actualLabeledDenseApprox_depends_only_selected (books books' : I → Dense.Revised.Book m M)
    (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ)
    (hψ : ∀ w ≤ 1/2, ψ w=0) (t : ℝ) (z : Euc r) (x : Euc m)
    (hKeep : ∀ j, denseLabelSelected c T z=some j → books' j=books j) :
    actualLabeledDenseApprox books' c T β K E ψ ζ t z x =
      actualLabeledDenseApprox books c T β K E ψ ζ t z x := by
  let b := exactScore (Cloud.Revised.reference m) t x
  have he : (∑ j, ψ (denseLabelWeight c T z j) •
      (Dense.Revised.oracle (books' j) β K E t x-b)) =
      ∑ j, ψ (denseLabelWeight c T z j) •
        (Dense.Revised.oracle (books j) β K E t x-b) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 1/2 < denseLabelWeight c T z i
    · rw [hKeep i ((denseLabelSelected_eq_some c T z i).2 hi)]
    · rw [hψ _ (le_of_not_gt hi),zero_smul,zero_smul]
  exact congrArg (fun w : Euc m => (denseLabelReferenceScore c t z,b+ζ t • w)) he

theorem dense_retained_score_centered_norm (hm : 0 < m) (hM : 1 ≤ M) (C : Dense.Revised.Book m M)
    {β t : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/2) (ht : 0 < t) (K E : ℝ) (x : Euc m) :
    ‖Dense.Revised.oracle C β K E t x+t⁻¹ • x‖ ≤ Real.sqrt m/t := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let a := Dense.Revised.referenceMean m t x
  let p := fun i => Dense.Revised.atomPosterior C β t i x*Dense.Revised.retained C β K E t i x
  have ha : ‖a‖ ≤ Real.sqrt m := Dense.Revised.norm_referenceMean_le hm t x
  have hp0 (i : Dense.WordIndex M) : 0 ≤ p i :=
    mul_nonneg (Dense.Revised.atomPosterior_nonneg hm C hb hb' ht i x)
      (Dense.Revised.retained_mem_Icc C β K E t i x).1
  have hp1 : (∑ i, p i) ≤ 1 := by
    apply (Finset.sum_le_sum ?_).trans (Dense.Revised.sum_atomPosterior_le_one hm C hb hb' ht x)
    intro i _
    exact mul_le_of_le_one_right (Dense.Revised.atomPosterior_nonneg hm C hb hb' ht i x)
      (Dense.Revised.retained_mem_Icc C β K E t i x).2
  have hComb : (∑ i, p i • ((C i : Euc m)-a))+a =
      (1-(∑ i, p i)) • a + ∑ i, p i • (C i : Euc m) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sub_smul,one_smul]
    abel
  have hNorm :
      ‖(1-(∑ i, p i)) • a + ∑ i, p i • (C i : Euc m)‖ ≤ Real.sqrt m := by
    calc
      _ ≤ ‖(1-(∑ i, p i)) • a‖+‖∑ i, p i • (C i : Euc m)‖ := norm_add_le _ _
      _ ≤ (1-(∑ i, p i))*Real.sqrt m+∑ i, p i*Real.sqrt m := by
        refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
        · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hp1)]
          exact mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hp1)
        · intro i _
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp0 i)]
          exact mul_le_mul_of_nonneg_left (Cloud.Revised.norm_word (C i)) (hp0 i)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hRef := Dense.PhysicalChannel.exactScore_eq (Cloud.Revised.reference m)
    (Cloud.Revised.memLp_reference hm) ht x
  rw [Dense.Revised.oracle_retained_sum hm hM C hb hb' ht K E x,hRef]
  change ‖t⁻¹ • (a-x)+t⁻¹ • (∑ i, p i • ((C i : Euc m)-a))+t⁻¹ • x‖≤_
  rw [← smul_add,← smul_add, show (a-x+(∑ i, p i • ((C i : Euc m)-a))+x) =
      (∑ i, p i • ((C i : Euc m)-a))+a by abel,hComb,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hNorm (inv_nonneg.2 ht.le)

end
end DiffusionLower.Revision20261203
