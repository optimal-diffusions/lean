import DiffusionLower.Model.Basic

/-! Public separation geometry for the actual labeled approximate-score
families. The unique isolated label follows from distance identities;
model-dependent gates need not read any other private book. -/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I : Type*} [Fintype I] {r : ℕ}

def isolatedLabel (c : I → Euc r) (z : Euc r) (j : I) : Prop :=
  ∀ i ≠ j, ⟪z-c j,c i-c j⟫ < ‖c i-c j‖^2/4

omit [Fintype I] in
theorem isolatedLabel_advantage (c : I → Euc r) (z : Euc r) {i j : I}
    (h : isolatedLabel c z j) (hij : i ≠ j) :
    ‖c i-c j‖^2/2 < ‖z-c i‖^2-‖z-c j‖^2 := by
  have he : z-c i=(z-c j)-(c i-c j) := by abel
  rw [he,norm_sub_sq_real (z-c j) (c i-c j)]
  linarith [h i hij]

omit [Fintype I] in
theorem isolatedLabel_unique (c : I → Euc r) (z : Euc r) {i j : I}
    (hi : isolatedLabel c z i) (hj : isolatedLabel c z j) : i=j := by
  by_contra H
  have hA := isolatedLabel_advantage c z hi (Ne.symm H)
  have hB := isolatedLabel_advantage c z hj H
  nlinarith [sq_nonneg ‖c i-c j‖,sq_nonneg ‖c j-c i‖]

def publicLabelWeight (c : I → Euc r) (t : ℝ) (z : Euc r) (j : I) : ℝ :=
  Real.exp (-‖z-c j‖^2/(2*(1+t))) / ∑ i, Real.exp (-‖z-c i‖^2/(2*(1+t)))

theorem isolatedLabel_public_weight (c : I → Euc r) (z : Euc r) {j : I}
    {t a : ℝ} (ht : 0 < 1+t) (ha : ∀ i ≠ j, a ≤ ‖c i-c j‖^2) (hj : isolatedLabel c z j) :
    1-publicLabelWeight c t z j ≤ Fintype.card I * Real.exp (-a/(4*(1+t))) := by
  classical
  let w := fun i : I => Real.exp (-‖z-c i‖^2/(2*(1+t)))
  let Z := ∑ i, w i
  have hw (i : I) : 0 < w i := Real.exp_pos _
  have hZ : w j ≤ Z := Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ _)
  have hZ0 : 0 < Z := (hw _).trans_le hZ
  have hW (i : I) (hi : i ≠ j) : w i/w j ≤ Real.exp (-a/(4*(1+t))) := by
    unfold w
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.2
    have H := div_le_div_of_nonneg_right
      (show -‖z-c i‖^2+‖z-c j‖^2 ≤ -a/2 from by linarith [isolatedLabel_advantage c z hj hi,ha i hi])
      (show 0 ≤ 2*(1+t) by positivity)
    have he : -a/2/(2*(1+t))=-a/(4*(1+t)) := by field_simp; ring
    rw [he] at H
    convert H using 1
    ring
  have hh : 1-publicLabelWeight c t z j = ∑ i ∈ Finset.univ.erase j, w i/Z := by
    unfold publicLabelWeight
    change 1-w j/Z = _
    rw [← Finset.sum_div,Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    field_simp
    rfl
  rw [hh]
  calc
    _ ≤ ∑ _ ∈ Finset.univ.erase j, Real.exp (-a/(4*(1+t))) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (div_le_div_of_nonneg_left (hw i).le (hw j) hZ).trans (hW i (Finset.mem_erase.mp hi).1)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (Real.exp_nonneg _)

end
end DiffusionLower.Revision20261203
