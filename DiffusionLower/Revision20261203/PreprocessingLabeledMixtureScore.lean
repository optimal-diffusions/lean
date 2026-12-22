import DiffusionLower.Revision20261203.PreprocessingLabeledOracle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite-label score loss bounds in Remark 3.8. They use normalized
posterior weights and dimension-free conditional Jensen, not a sum
over the exponentially many labels. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped BigOperators RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem weighted_score_Jensen (w : I → ℝ) (v : I → V)
    (hw : ∀ i, 0 < w i) (hn : (∑ i, w i)=1) :
    ‖∑ i, w i • v i‖^2 ≤ ∑ i, w i*‖v i‖^2 := by
  have h0 : ‖∑ i, w i • v i‖ ≤ ∑ i, w i*‖v i‖ := by
    calc
      _ ≤ ∑ i, ‖w i • v i‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (hw _)]
  have h1 := Finset.sq_sum_div_le_sum_sq_div Finset.univ
    (fun i => w i*‖v i‖) (fun i _ => hw i)
  rw [hn,div_one] at h1
  have h2 (i : I) : (w i*‖v i‖)^2/w i = w i*‖v i‖^2 := by
    field_simp [(hw i).ne']
  simp_rw [h2] at h1
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hw i).le (norm_nonneg _)))).2 h0).trans h1

variable {r m : ℕ}

theorem positive_denseLabelWeight [Nonempty I] (c : I → Euc r) (t : ℝ) (z : Euc r) (i : I) :
    0 < denseLabelWeight c t z i := by
  unfold denseLabelWeight
  exact div_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le
    (Finset.single_le_sum (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ i)))

def denseJointRatio (c : I → Euc r) (f : I → Euc m → ℝ)
    (t : ℝ) (z : Euc r) (x : Euc m) : ℝ :=
  ∑ i, denseLabelWeight c t z i*f i x

theorem denseJointRatio_half_le [Nonempty I] (c : I → Euc r) (f : I → Euc m → ℝ)
    (t : ℝ) (z : Euc r) (x : Euc m) (hf : ∀ i, 1/2 ≤ f i x) :
    1/2 ≤ denseJointRatio c f t z x := by
  unfold denseJointRatio
  have hS := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hf i) (denseLabelWeight_nonneg c t z i))
  rw [← Finset.sum_mul,sum_denseLabelWeight,one_mul] at hS
  exact hS

def denseJointLabelRelativeGradient (c : I → Euc r) (f : I → Euc m → ℝ)
    (t : ℝ) (z : Euc r) (x : Euc m) : Euc r :=
  t⁻¹ • ∑ i, denseLabelWeight c t z i • ((f i x-1) •
    (c i-∑ j, denseLabelWeight c t z j • c j))

def denseJointPayloadRelativeGradient (c : I → Euc r) (u : I → Euc m → Euc m)
    (t : ℝ) (z : Euc r) (x : Euc m) : Euc m :=
  ∑ i, denseLabelWeight c t z i • u i x

theorem denseJoint_highTime_score_density_bound [Nonempty I]
    (c : I → Euc r) (f : I → Euc m → ℝ) (u : I → Euc m → Euc m)
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (z : Euc r) (x : Euc m)
    (hc : ∀ i, ‖c i-∑ j, denseLabelWeight c t z j • c j‖ ≤ R)
    (hf : ∀ i, 1/2 ≤ f i x) :
    (‖denseJointLabelRelativeGradient c f t z x‖^2+
      ‖denseJointPayloadRelativeGradient c u t z x‖^2)/denseJointRatio c f t z x ≤
      2*((R/t)^2*∑ i, denseLabelWeight c t z i*(f i x-1)^2)+
      2*(∑ i, denseLabelWeight c t z i*‖u i x‖^2) := by
  let w := denseLabelWeight c t z
  let a := ∑ j, w j • c j
  have hw := positive_denseLabelWeight c t z
  have h1 := sum_denseLabelWeight c t z
  have hY := weighted_score_Jensen w (fun i => u i x) hw h1
  have hZ := weighted_score_Jensen w (fun i => (f i x-1) • (c i-a)) hw h1
  have hZ' :
      ‖denseJointLabelRelativeGradient c f t z x‖^2 ≤ (R/t)^2*∑ i, w i*(f i x-1)^2 := by
    have hBd : (∑ i, w i * ‖(f i x-1) • (c i-a)‖^2) ≤ R^2*∑ i, w i*(f i x-1)^2 := by
      simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have J := (sq_le_sq₀ (norm_nonneg (c i-a)) hR).2 (hc i)
      refine (le_of_eq (by ring :
        w i*((f i x-1)^2*‖c i-a‖^2)=w i*(f i x-1)^2*‖c i-a‖^2)).trans ?_
      exact (mul_le_mul_of_nonneg_left J (mul_nonneg (hw i).le (sq_nonneg _))).trans_eq (by ring)
    change ‖t⁻¹ • (∑ i, w i • ((f i x-1) • (c i-a)))‖^2 ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht),mul_pow]
    refine (mul_le_mul_of_nonneg_left (hZ.trans hBd) (sq_nonneg (t⁻¹))).trans_eq ?_
    rw [div_eq_inv_mul,mul_pow,mul_assoc]
  have hY' : ‖denseJointPayloadRelativeGradient c u t z x‖^2 ≤ ∑ i, w i*‖u i x‖^2 := hY
  refine (div_le_div_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by norm_num : (0:ℝ)<1/2) (denseJointRatio_half_le c f t z x hf)).trans ?_
  change _ ≤ 2*((R/t)^2*∑ i, w i*(f i x-1)^2)+2*∑ i, w i*‖u i x‖^2
  linarith only [hZ',hY']

end
end DiffusionLower.Revision20261203
