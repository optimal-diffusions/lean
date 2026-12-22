import DiffusionLower.Revision20261203.PreprocessingLabeledLowGate
import DiffusionLower.Revision20261203.PreprocessingLabeledDerivatives
import Mathlib.Analysis.Calculus.MeanValue

/-! The spatial responsibility gate has a Lipschitz price independent of
the number of labels, including when comparing two different active cells. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1600000

variable {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}

theorem denseLabelWeight_norm_sub_le (c : I → Euc r) (i : I) (z z' : Euc r)
    {T R : ℝ} (hT : 0<T) (hR : 0≤R) (hC : ∀ j, ‖c j-c i‖≤R) :
    |denseLabelWeight c T z i-denseLabelWeight c T z' i| ≤ (R/T)*‖z-z'‖ := by
  change ‖denseLabelWeight c T z i-denseLabelWeight c T z' i‖ ≤ _
  apply (convex_univ : Convex ℝ (univ : Set (Euc r))).norm_image_sub_le_of_norm_fderiv_le
    (f:=fun x => denseLabelWeight c T x i)
    (fun x _ => (denseLabelWeight_hasFDerivAt c hT i x).differentiableAt)
    ?_ (mem_univ z') (mem_univ z)
  intro x _
  rw [(denseLabelWeight_hasFDerivAt c hT i x).fderiv]
  change ‖toDual ℝ (Euc r) ((denseLabelWeight c T x i/T) •
    (c i-∑ j, denseLabelWeight c T x j • c j))‖≤_
  rw [(toDual ℝ (Euc r)).norm_map]
  have hw0 := denseLabelWeight_nonneg c T x i
  have hw1 : denseLabelWeight c T x i≤1 := by
    rw [← sum_denseLabelWeight c T x]
    exact Finset.single_le_sum (fun j _ => denseLabelWeight_nonneg c T x j) (Finset.mem_univ i)
  have hB : ‖c i-∑ j, denseLabelWeight c T x j • c j‖≤R := by
    rw [norm_sub_rev]
    exact (dense_conditional_center_label_error c x i T R hR hC).trans
      (mul_le_of_le_one_right hR (by linarith only [hw0]))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hw0 hT.le)]
  calc
    _ ≤ (denseLabelWeight c T x i/T)*R := mul_le_mul_of_nonneg_left hB (div_nonneg hw0 hT.le)
    _ = denseLabelWeight c T x i*(R/T) := by ring
    _ ≤ _ := mul_le_of_le_one_left (div_nonneg hR hT.le) hw1

variable {X V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Nonempty I] in
theorem two_cell_gate_sum_lipschitz (a : I → X → ℝ) (u : I → V)
    {K R : ℝ} (hK : 0≤K) (hR : 0≤R)
    (hUnique : ∀ x i j, a i x≠0 → a j x≠0 → i=j)
    (ha : ∀ i x y, |a i x-a i y|≤K*‖x-y‖) (hu : ∀ i, ‖u i‖≤R) (x y : X) :
    ‖(∑ i, a i x • u i) - ∑ i, a i y • u i‖ ≤ 2*K*R*‖x-y‖ := by
  classical
  let L := (Finset.univ : Finset I).filter (fun i => a i x≠0)
  let R' := (Finset.univ : Finset I).filter (fun i => a i y≠0)
  let S := L ∪ R'
  have hL : L.card≤1 := Finset.card_le_one.2 (fun i hi j hj => hUnique x i j
    (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2)
  have hRR : R'.card≤1 := Finset.card_le_one.2 (fun i hi j hj => hUnique y i j
    (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2)
  have hS : S.card≤2 := by
    have H := Finset.card_union_le L R'
    unfold S
    omega
  rw [← Finset.sum_sub_distrib]
  have H : (∑ i, (a i x • u i-a i y • u i)) =
      ∑ i ∈ S, (a i x-a i y) • u i := by
    simp only [sub_smul]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    have hx : a i x=0 := by
      by_contra hx
      exact hi (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hx⟩))
    have hy : a i y=0 := by
      by_contra hy
      exact hi (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hy⟩))
    rw [hx,hy,zero_smul,sub_zero]
  rw [H]
  calc
    _ ≤ ∑ i ∈ S, ‖(a i x-a i y) • u i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ S, (K*‖x-y‖)*R := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (ha i x y) (hu i) (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      calc
        _ ≤ (2:ℝ)*(K*‖x-y‖*R) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hS) (mul_nonneg (mul_nonneg hK (norm_nonneg _)) hR)
        _ = _ := by ring

end
end DiffusionLower.Revision20261203
