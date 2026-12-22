import DiffusionLower.Revision20261203.PreprocessingWrappedBookLaw
import DiffusionLower.Revision20261203.PreprocessingWrappedTargetScale

/-! Jointly measurable true terminal test and its quantitative blind
probability under the exact private mixed-size book law. -/

open MeasureTheory ProbabilityTheory Set Metric Real
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3400000
variable {r m k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def wrappedIndexWord (n : Fin k → ℕ) (j : ℕ) (p : WrappedPrivateBook m n) : Euc m :=
  if h : j<n p.1 then wrappedPhaseCloud p.2.2 ⟨j,h⟩ else 0

theorem wrappedIndexWord_measurable (n : Fin k → ℕ) (j : ℕ) :
    Measurable (wrappedIndexWord (m:=m) n j) := by
  apply wrapped_measurable_from_sigma_sections
  intro i
  have H : (wrappedIndexWord (m:=m) n j ∘ Sigma.mk i) =
      fun p : ℝ × (Fin (n i) → Fin m → ℝ) =>
        if h : j<n i then wrappedPhaseCloud p.2 ⟨j,h⟩ else 0 := rfl
  rw [H]
  split
  · exact (PiLp.continuous_toLp 2 _).measurable.comp ((measurable_pi_apply _).comp measurable_snd)
  · exact measurable_const

theorem wrappedPrivateCount_measurable (n : Fin k → ℕ) :
    Measurable (fun p : WrappedPrivateBook m n => n p.1) := by
  apply wrapped_measurable_from_sigma_sections
  intro i
  exact (measurable_const : Measurable (fun _ : ℝ × (Fin (n i) → Fin m → ℝ) => n i))

def wrappedPrivatePeriodicHit (n : Fin k → ℕ) (ell R : ℝ)
    (p : WrappedPrivateBook m n) (x : Euc m) : Prop :=
  x∈periodicPayloadRecognition (wrappedPhaseCloud p.2.2) ell R

theorem wrapped_private_periodic_hit_joint_borel (n : Fin k → ℕ) (ell R : ℝ) :
    MeasurableSet {p : WrappedPrivateBook m n × Euc m | wrappedPrivatePeriodicHit n ell R p.1 p.2} := by
  let D := WrappedPrivateBook m n × Euc m
  let E := fun j : ℕ => {p : D | j<n p.1.1}
  let F := fun j (a : Fin m → ℤ) =>
    {p : D | ‖p.2-(wrappedIndexWord n j p.1+latticeShift ell a)‖≤R}
  have H : {p : D | wrappedPrivatePeriodicHit n ell R p.1 p.2} =
      ⋃ j, E j ∩ ⋃ a, F j a := by
    ext p
    simp only [wrappedPrivatePeriodicHit,periodicPayloadRecognition,mem_iUnion,mem_ofPred_eq,
      E,F,mem_inter_iff,mem_closedBall,dist_eq_norm]
    constructor
    · rintro ⟨⟨j,a⟩,h⟩
      exact ⟨j.1,j.2,a,by simpa only [wrappedIndexWord,dite_eq_left j.2] using h⟩
    · rintro ⟨j,h,a,hA⟩
      exact ⟨(⟨j,h⟩,a),by simpa only [wrappedIndexWord,dite_eq_left h] using hA⟩
  rw [H]
  apply MeasurableSet.iUnion
  intro j
  apply (measurableSet_lt measurable_const ((wrappedPrivateCount_measurable (m:=m) n).comp measurable_fst)).inter
  apply MeasurableSet.iUnion
  intro a
  exact measurableSet_le (measurable_snd.sub (((wrappedIndexWord_measurable n j).comp measurable_fst).add_const _)).norm
    measurable_const

def wrappedPrivateUnseenTest (c : I → Euc r) (n : Fin k → ℕ) (ell R : ℝ)
    (seen : Finset I) (p : I → WrappedPrivateBook m n) (x : Euc (r+m)) : Prop :=
  let q := physicalBlockSplit r m x
  ∃ i∉seen, isolatedLabel c q.1 i ∧ wrappedPrivatePeriodicHit n ell R (p i) q.2

omit [Fintype I] [DecidableEq I] in
theorem wrapped_private_unseen_test_depends_only_on_unseen (c : I → Euc r) (n : Fin k → ℕ)
    (ell R : ℝ) (J : Finset I) (p q : I → WrappedPrivateBook m n) (h : ∀ i∉J,q i=p i)
    (x : Euc (r+m)) :
    wrappedPrivateUnseenTest c n ell R J p x ↔ wrappedPrivateUnseenTest c n ell R J q x := by
  unfold wrappedPrivateUnseenTest
  constructor
  · rintro ⟨i,hi,ha,hb⟩
    exact ⟨i,hi,ha,(h i hi).symm ▸ hb⟩
  · rintro ⟨i,hi,ha,hb⟩
    exact ⟨i,hi,ha,h i hi ▸ hb⟩

omit [DecidableEq I] in
theorem wrapped_private_unseen_test_joint_borel (c : I → Euc r) (n : Fin k → ℕ)
    (ell R : ℝ) (J : Finset I) :
    MeasurableSet {p : (I → WrappedPrivateBook m n) × Euc (r+m) | wrappedPrivateUnseenTest c n ell R J p.1 p.2} := by
  let D := (I → WrappedPrivateBook m n) × Euc (r+m)
  let e := physicalBlockSplit r m
  let lab := fun p : D => (e p.2).1
  let pay := fun p : D => (e p.2).2
  have hL : Measurable lab := measurable_fst.comp (e.continuous.measurable.comp measurable_snd)
  have hP : Measurable pay := measurable_snd.comp (e.continuous.measurable.comp measurable_snd)
  have H : {p : D | wrappedPrivateUnseenTest c n ell R J p.1 p.2} =
      ⋃ i : I, ⋃ _ : i∉J, (lab ⁻¹' {z | isolatedLabel c z i}) ∩
        ((fun p : D => (p.1 i,pay p)) ⁻¹'
          {p : WrappedPrivateBook m n × Euc m | wrappedPrivatePeriodicHit n ell R p.1 p.2}) := by
    ext p
    simp only [wrappedPrivateUnseenTest,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,lab,pay,e,exists_prop]
  rw [H]
  exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ =>
    ((measurableSet_isolatedLabel c i).preimage hL).inter
      ((wrapped_private_periodic_hit_joint_borel n ell R).preimage
        (((measurable_pi_apply i).comp measurable_fst).prodMk hP))))

theorem wrapped_private_blind_paper_scale (n : Fin k → ℕ) (hk : 0<k)
    {β ell v T θ lo hi : ℝ} (hl : 0<ell) (hInt : lo<hi)
    (hL : 2*β+4+log (2*π)/2≤log ell) (x : Euc m)
    (hN : ∀ i, (n i:ℝ)≤exp (2*β*m))
    (hEvent : ∀ i, MeasurableSet (originalWrappedRetentionEvent ell v T θ m (n i)))
    (hH : ∀ i, (1/2:ℝ≥0∞) ≤ (iidLaw
      (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n i))
      (originalWrappedRetentionEvent ell v T θ m (n i))) :
    (wrappedPrivateBookLaw n ell v T θ lo hi : Measure (WrappedPrivateBook m n))
      {p | wrappedPrivatePeriodicHit n ell (2*sqrt m) p x} ≤ 2*ENNReal.ofReal (exp (-2*m)) := by
  let μ := wrappedUniformThresholdLaw lo hi
  let _ : IsProbabilityMeasure μ := wrappedUniformThresholdLaw_probability hInt
  let E := fun i => originalWrappedRetentionEvent ell v T θ m (n i)
  let ν := fun i => retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n i)) (E i)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ (i : Fin k) : IsProbabilityMeasure (ν i) := retainedBookLaw_probability _ _
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1/2) (hH i))) (measure_ne_top _ _)
  let A := {p : WrappedPrivateBook m n | wrappedPrivatePeriodicHit n ell (2*sqrt m) p x}
  have hA : MeasurableSet A := (wrapped_private_periodic_hit_joint_borel n ell _).preimage
    (measurable_id.prodMk measurable_const)
  let b := 2*ENNReal.ofReal (exp (-2*(m:ℝ)))
  unfold wrappedPrivateBookLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑ _i : Fin k, (k:ℝ≥0∞)⁻¹*b := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul' le_rfl
      rw [Measure.map_apply (wrapped_measurable_sigma_section i) hA]
      let S := {p : Fin (n i) → Fin m → ℝ | x∈periodicPayloadRecognition
        (wrappedPhaseCloud p) ell (2*sqrt m)}
      have hS : MeasurableSet S := by
        change MeasurableSet ((fun p : Fin (n i) → Fin m → ℝ => Sigma.mk (β:=fun t : Fin k =>
          ℝ × (Fin (n t) → Fin m → ℝ)) i ((0:ℝ),p)) ⁻¹' A)
        exact hA.preimage ((wrapped_measurable_sigma_section i).comp (measurable_const.prodMk measurable_id))
      change (μ.prod (ν i)) (Prod.snd ⁻¹' S)≤b
      rw [←Measure.map_apply measurable_snd hS,(measurePreserving_snd (μ:=μ) (ν:=ν i)).map_eq]
      exact actual_wrapped_blind_probability_on_paper_scale hl hL (hN i) x (E i) (hEvent i) (hH i)
    _ = b := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.ne_of_gt hk)) (ENNReal.natCast_ne_top k),one_mul]

end
end DiffusionLower.Revision20261203
