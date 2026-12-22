import DiffusionLower.Revision20261203.PreprocessingWrappedJointMixture
import DiffusionLower.Revision20261203.PreprocessingDiffusionData
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Prospective physical observations may be bundled locally with each
private book. This proves the exact conditional law given all books and
generating labels, and then the exact observation law after forgetting
those iid labels. No quantile or inverse-CDF realization is used. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2800000

variable {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]

def wrappedSelectProspectiveRows {B : Type*}
    (j : J → I) (bookRows : I → B × (J → X)) : J → X :=
  fun k => (bookRows (j k)).2 k

omit [Fintype I] [Fintype J] [MeasurableSpace X] in
theorem wrappedSelectProspectiveRows_stable {B : Type*}
    (j : J → I) (x y : I → B × (J → X))
    (h : ∀ k, y (j k)=x (j k)) :
    wrappedSelectProspectiveRows j y=wrappedSelectProspectiveRows j x := by
  funext k
  rw [wrappedSelectProspectiveRows,wrappedSelectProspectiveRows,h k]

omit [Fintype I] [Fintype J] in
theorem wrappedSelectProspectiveRows_measurable {B : Type*} [MeasurableSpace B] (j : J → I) :
    Measurable (wrappedSelectProspectiveRows (B:=B) (X:=X) j) := by
  exact Measurable.of_eval (fun k =>
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply (j k))))

theorem wrapped_prospective_given_selected_labels (μ : I → J → Measure X)
    [∀ i k, IsProbabilityMeasure (μ i k)] (j : J → I) :
    (Measure.pi (fun i => Measure.pi (μ i))).map (fun rows k => rows (j k) k) =
      Measure.pi (fun k => μ (j k) k) := by
  classical
  let S : (I → J → X) → (J → X) := fun rows k => rows (j k) k
  have hS : Measurable S :=
    Measurable.of_eval (fun k => (measurable_pi_apply k).comp (measurable_pi_apply (j k)))
  refine (Measure.pi_eq (μ:=fun k => μ (j k) k) (μ':=(Measure.pi (fun i => Measure.pi (μ i))).map S)
    (fun A hA => ?_)).symm
  let E : I → J → Set X := fun i k => if i=j k then A k else univ
  have hE (i : I) (k : J) : MeasurableSet (E i k) := by
    unfold E
    split
    · exact hA k
    · exact MeasurableSet.univ
  have H : S ⁻¹' (univ.pi A) = univ.pi (fun i => univ.pi (E i)) := by
    ext row
    simp only [S,mem_preimage,mem_univ_pi]
    constructor
    · intro h i k
      by_cases H : i=j k
      · simpa only [E,H,ite_true] using h k
      · simp only [E,H,ite_false,mem_univ]
    · intro h k
      simpa only [E,ite_true] using h (j k) k
  rw [Measure.map_apply hS (MeasurableSet.univ_pi hA),H,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro k _
  apply (Finset.prod_eq_single (j k) (fun i _ hi => ?_) (by simp)).trans
    (by simp only [E,ite_true])
  rw [show E i k=univ by simp only [E,hi,ite_false],measure_univ]

theorem wrapped_forget_independent_generating_labels [DecidableEq J]
    (μ : I → J → Measure X) [∀ i k, IsProbabilityMeasure (μ i k)]
    (w : I → ℝ≥0∞) (hw : ∑ i, w i=1) :
    (∑ j : J → I, (∏ k, w (j k)) •
      (Measure.pi (fun i => Measure.pi (μ i))).map (fun rows k => rows (j k) k)) =
      Measure.pi (fun k => ∑ i, w i • μ i k) := by
  classical
  simp_rw [wrapped_prospective_given_selected_labels]
  have hP (k : J) : IsProbabilityMeasure (∑ i, w i • μ i k) := by
    constructor
    simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,hw]
  let _ (k : J) := hP k
  symm
  apply Measure.pi_eq
  intro A _
  simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  rw [Fintype.prod_sum (fun k i => w i*μ i k (A k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib]

variable {r m : ℕ} [Nonempty I]

def wrappedTrueLocalObservation (kind : TrainingKind) (δ : ℝ) (c : I → Euc r)
    (A : I → Euc r → ℝ) (cloud : I → Measure (Euc m)) (base : Measure (Euc m)) (i : I) :
    Measure (Euc (r+m)) :=
  diffusionObservation kind δ
    ((wrappedGatedLabelPayload (c i) (A i) (cloud i) base).map (physicalBlockSplit r m).symm)

omit [Fintype I] [Nonempty I] in
theorem wrapped_true_local_observation_probability (kind : TrainingKind) (δ : ℝ)
    (c : I → Euc r) (A : I → Euc r → ℝ) (hA : ∀ i, Measurable (A i))
    (hB : ∀ i y, A i y ∈ Icc 0 1) (cloud : I → Measure (Euc m))
    (hc : ∀ i, IsProbabilityMeasure (cloud i)) (base : Measure (Euc m))
    [IsProbabilityMeasure base] (i : I) :
    IsProbabilityMeasure (wrappedTrueLocalObservation kind δ c A cloud base i) := by
  let _ := hc i
  let _ := wrappedGatedLabelPayload_probability (c i) (A i) (hA i) (hB i) (cloud i) base
  let _ := (Measure.isProbabilityMeasure_map_iff
    (physicalBlockSplit r m).symm.continuous.measurable.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (wrappedGatedLabelPayload (c i) (A i) (cloud i) base))
  unfold wrappedTrueLocalObservation
  infer_instance

omit [Nonempty I] in
private theorem smoothed_wrapped_weighted_sum {d : ℕ} (M : I → Measure (Euc d))
    [∀ i, IsFiniteMeasure (M i)] (w : I → ℝ≥0∞) (hw : ∀ i, w i<∞) (t : ℝ) :
    smoothed (∑ i, w i • M i) t = ∑ i, w i • smoothed (M i) t := by
  classical
  have hMap : Measurable (fun p : Euc d × Euc d => p.1+Real.sqrt t • p.2) := by fun_prop
  suffices H : ∀ S : Finset I, smoothed (∑ i ∈ S, w i • M i) t =
      ∑ i ∈ S, w i • smoothed (M i) t by exact H Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp [smoothed]
  | insert i S hi hS =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← hS]
    unfold smoothed
    let _ : IsFiniteMeasure (w i • M i) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top (hw i) (measure_lt_top _ _)⟩
    let _ : IsFiniteMeasure (∑ x ∈ S, w x • M x) := ⟨by
      simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
      exact ENNReal.sum_lt_top.2 (fun x _ => ENNReal.mul_lt_top (hw x) (measure_lt_top _ _))⟩
    rw [Measure.add_prod,Measure.map_add _ _ hMap,Measure.prod_smul_left,
      Measure.map_smul _ hMap.aemeasurable]

theorem wrapped_true_observation_mixture (kind : TrainingKind) (δ : ℝ)
    (c : I → Euc r) (A : I → Euc r → ℝ) (hA : ∀ i, Measurable (A i))
    (hB : ∀ i y, A i y ∈ Icc 0 1) (cloud : I → Measure (Euc m))
    (hc : ∀ i, IsProbabilityMeasure (cloud i)) (base : Measure (Euc m))
    [IsProbabilityMeasure base] :
    diffusionObservation kind δ (wrappedGatedAmbientPrior c A cloud base) =
      ∑ i, ((Fintype.card I:ℝ≥0∞)⁻¹) • wrappedTrueLocalObservation kind δ c A cloud base i := by
  let M := fun i => (wrappedGatedLabelPayload (c i) (A i) (cloud i) base).map (physicalBlockSplit r m).symm
  have hM (i : I) : IsProbabilityMeasure (M i) := by
    let _ := hc i
    let _ := wrappedGatedLabelPayload_probability (c i) (A i) (hA i) (hB i) (cloud i) base
    exact (Measure.isProbabilityMeasure_map_iff
      (physicalBlockSplit r m).symm.continuous.measurable.aemeasurable).2 inferInstance
  let _ (i : I) : IsProbabilityMeasure (M i) := hM i
  let w : ℝ≥0∞ := (Fintype.card I:ℝ≥0∞)⁻¹
  have hw : w<∞ := ENNReal.inv_lt_top.2 (by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›)
  cases kind
  · rfl
  · exact smoothed_wrapped_weighted_sum M (fun _ => w) (fun _ => hw) δ

theorem wrapped_prospective_physical_observations_exact [DecidableEq J]
    (kind : J → TrainingKind) (t : J → ℝ) (c : I → Euc r)
    (A : I → Euc r → ℝ) (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y ∈ Icc 0 1)
    (cloud : I → Measure (Euc m)) (hc : ∀ i, IsProbabilityMeasure (cloud i))
    (base : Measure (Euc m)) [IsProbabilityMeasure base] :
    let μ := fun i k => wrappedTrueLocalObservation (kind k) (t k) c A cloud base i
    let w : ℝ≥0∞ := (Fintype.card I:ℝ≥0∞)⁻¹
    (∑ j : J → I, (∏ _k : J, w) •
      (Measure.pi (fun i => Measure.pi (μ i))).map (fun rows k => rows (j k) k)) =
      Measure.pi (fun k => diffusionObservation (kind k) (t k) (wrappedGatedAmbientPrior c A cloud base)) := by
  classical
  intro μ w
  let _ (i : I) (k : J) := wrapped_true_local_observation_probability (kind k) (t k) c A hA hB cloud hc base i
  have hW : ∑ _i : I, w=1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne')
      (ENNReal.natCast_ne_top _)
  rw [wrapped_forget_independent_generating_labels μ (fun _ => w) hW]
  congr 1
  funext k
  exact (wrapped_true_observation_mixture (kind k) (t k) c A hA hB cloud hc base).symm

end
end DiffusionLower.Revision20261203
