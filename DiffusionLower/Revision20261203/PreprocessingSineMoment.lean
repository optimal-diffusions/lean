import DiffusionLower.Revision20261203.PreprocessingSineOrthantPrior
import DiffusionLower.Ambiguity.RevisedGaussianMoments

/-! Genuine second-moment admissibility of the unbounded orthant
sinusoidal prior. The scalar odd perturbation cancels against the even
Gaussian moment at every fixed clean label value. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

local notation "G" => gaussianReal 0 1

private theorem integral_std_gaussian_sq_sine (a : ℝ) :
    (∫ x, x^2*sin (a*x) ∂G)=0 := by
  have hM : Measurable (fun x : ℝ => x^2*sin (a*x)) := by fun_prop
  have H := integral_map (μ:=G) (φ:=fun x : ℝ => -x)
    (f:=fun x : ℝ => x^2*sin (a*x)) (by fun_prop) (by fun_prop)
  rw [gaussianReal_map_neg,neg_zero] at H
  simp only [neg_sq,mul_neg,sin_neg, mul_neg,integral_neg] at H
  linarith

theorem orthant_sine_payload_second_moment {r : ℕ} {h : ℝ} (hh : 0 < h)
    (sg : Orthant r → Bool) (frequency : Orthant r → ℝ) :
    (∫ p : Euc r × ℝ, p.2^2 ∂orthantSinePrior h sg frequency)=1 := by
  let P := stdGaussian (Euc r)
  let F := fun p : Euc r × ℝ => orthantSineRatio h sg frequency p.1 p.2
  have hm : Measurable F := orthantSineRatio_measurable h sg frequency
  have hRange (p : Euc r × ℝ) : 0 ≤ F p ∧ F p ≤ 3/2 := by
    have H := orthantSineRatio_interval hh sg frequency p.1 p.2
    exact ⟨(by norm_num : (0:ℝ)≤1/2).trans H.1,H.2⟩
  have hS := Ambiguity.Revised.integrable_std_real_sq
  have hI : Integrable (fun p : Euc r × ℝ => F p*p.2^2) (P.prod G) := by
    apply Integrable.mono' ((hS.comp_snd (μ:=P)).const_mul (3/2:ℝ))
      (hm.mul (measurable_snd.pow_const 2)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun p => by
      change ‖F p*p.2^2‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hRange p).1 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hRange p).2 (sq_nonneg _))
  unfold orthantSinePrior
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hRange _).1,smul_eq_mul]
  rw [integral_prod _ hI]
  have hPt (z : Euc r) : (∫ x, F (z,x)*x^2 ∂G)=1 := by
    let a := fun j : Orthant r => orthantMask h j z*orthantSign (sg j)
    have hTerm (j : Orthant r) : Integrable (fun x : ℝ => a j*(x^2*sin (frequency j*x))) G := by
      apply Integrable.const_mul
      refine Integrable.mono' hS (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one _)
    have hP (x : ℝ) : F (z,x)*x^2=x^2+(1/2:ℝ)*∑ j, a j*(x^2*sin (frequency j*x)) := by
      unfold F orthantSineRatio
      simp only [add_mul,one_mul]
      rw [mul_assoc]
      apply congrArg (fun y : ℝ => x^2+(1/2:ℝ)*y)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      unfold a
      ring
    simp_rw [hP]
    rw [integral_add hS ((integrable_finsetSum _ (fun i _ => hTerm i)).const_mul _),
      integral_const_mul,integral_finsetSum _ (fun i _ => hTerm i)]
    simp_rw [integral_const_mul,integral_std_gaussian_sq_sine,mul_zero,Finset.sum_const_zero]
    rw [mul_zero,add_zero,Ambiguity.Revised.integral_std_real_sq]
  simp_rw [hPt]
  simp

theorem stdGaussian_euclidean_second_moment (r : ℕ) :
    (∫ z : Euc r, ‖z‖^2 ∂stdGaussian (Euc r))=r := by
  let B := EuclideanSpace.basisFun (Fin r) ℝ
  have hI : MemLp id 2 (stdGaussian (Euc r)) := IsGaussian.memLp_two_id
  have hX (i : Fin r) : MemLp (fun z : Euc r => z i) 2 (stdGaussian (Euc r)) := by
    have h : MemLp (fun z : Euc r => inner ℝ (B i) (id z)) 2 (stdGaussian (Euc r)) :=
      hI.const_inner (𝕜:=ℝ) (B i)
    simpa only [← OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_repr,id_eq,B] using h
  have h (z : Euc r) : ‖z‖^2 = ∑ i, (z i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  have hOne (i : Fin r) : (∫ z : Euc r, (z i)^2 ∂stdGaussian (Euc r))=1 := by
    let L := toDual ℝ (Euc r) (B i)
    have hL (z : Euc r) : L z=z i := by
      change ⟪B i,z⟫=z i
      exact (B.repr_apply_apply z i).symm
    simp_rw [← hL]
    have hv := variance_dual_stdGaussian L
    rw [variance_eq_integral L.continuous.aemeasurable,integral_strongDual_stdGaussian] at hv
    simp only [sub_zero] at hv
    rw [hv]
    change ‖toDual ℝ (Euc r) (B i)‖^2=1
    rw [(toDual ℝ (Euc r)).norm_map,B.orthonormal.norm_eq_one i,one_pow]
  simp_rw [h]
  rw [integral_finsetSum Finset.univ (fun i _ => (hX i).integrable_sq)]
  simp [hOne]

theorem orthant_sine_label_second_moment {r : ℕ} {h : ℝ} (hh : 0 < h)
    (sg : Orthant r → Bool) (frequency : Orthant r → ℝ) :
    (∫ p : Euc r × ℝ, ‖p.1‖^2 ∂orthantSinePrior h sg frequency)=r := by
  rw [← integral_map (φ:=Prod.fst) (f:=fun z : Euc r => ‖z‖^2) (by fun_prop) (by fun_prop),
    orthantSinePrior_label_marginal hh,stdGaussian_euclidean_second_moment]

end
end DiffusionLower.Revision20261203
