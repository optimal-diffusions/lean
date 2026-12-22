import DiffusionLower.Revision20261203.PreprocessingWrappedClippedSmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Uniform deterministic spatial derivative cost of the literal
radial clip. The transition shell removes inverse tolerance. -/
open MeasureTheory InnerProductSpace Real Set
open scoped ENNReal ContDiff RealInnerProductSpace
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2500000
variable {d : ℕ}

theorem wrapped_clip_uniform_spatial_modulus {M : ℝ} (hM : 0≤M)
    (hD : ∀ z,|deriv Dense.cutoff z|≤M) {t eps : ℝ} (ht : 0<t) (he : 0<eps)
    (x y : Euc d) :
    ‖wrappedScoreClip t eps x-wrappedScoreClip t eps y‖≤(1+3*M)*‖x-y‖ := by
  let b := 16*t/(3*eps^2)
  have hb : 0<b := by unfold b; positivity
  let g := fun x : Euc d => b*‖x‖^2+2/3
  let f := fun x : Euc d => Dense.cutoff (g x) • x
  have hf : wrappedScoreClip t eps=f := by
    funext x
    unfold wrappedScoreClip wrappedScoreClipGate f g b
    congr 1
    congr 1
    ring
  rw [hf]
  let E := Euc d
  let idE := ContinuousLinearMap.id ℝ E
  let h := fun x : E => Dense.cutoff (g x)
  have hG (x : E) : HasFDerivAt g ((2*b) • innerSL ℝ x) x := by
    have H := (((hasFDerivAt_id x).norm_sq).const_smul b).add_const (2/3:ℝ)
    change HasFDerivAt g (b • (2:ℕ) • ((innerSL ℝ x).comp idE)) x at H
    rw [show (innerSL ℝ x).comp idE=(innerSL ℝ x) from ContinuousLinearMap.comp_id _,two_nsmul,←two_smul ℝ,smul_smul,
      mul_comm b] at H
    exact H
  have hH (x : E) : HasFDerivAt h ((2*b*deriv Dense.cutoff (g x)) • innerSL ℝ x) x := by
    have H := ((Dense.contDiff_cutoff.differentiable (by simp) (g x)).hasDerivAt).comp_hasFDerivAt x (hG x)
    change HasFDerivAt h (deriv Dense.cutoff (g x) • ((2*b) • innerSL ℝ x)) x at H
    rw [smul_smul,mul_comm (deriv Dense.cutoff (g x))] at H
    exact H
  have hF (x : E) : HasFDerivAt f (h x • idE+
      (((2*b*deriv Dense.cutoff (g x)) • innerSL ℝ x).smulRight x)) x :=
    (hH x).smul (hasFDerivAt_id x)
  apply (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hF z).differentiableAt) _ (mem_univ _) (mem_univ _)
  intro z _
  rw [(hF z).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Dense.cutoff_nonneg _)]
    exact (mul_le_of_le_one_right (Dense.cutoff_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Dense.cutoff_le_one _)
  · rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul,innerSL_apply_norm,Real.norm_eq_abs]
    by_cases hz : 2≤g z
    · rw [Dense.deriv_cutoff_of_two_le hz,mul_zero,abs_zero,zero_mul,zero_mul]
      positivity
    · have hgz : b*‖z‖^2≤4/3 := by unfold g at hz; linarith
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*b)]
      have H : (2*b*|deriv Dense.cutoff (g z)|)*‖z‖*‖z‖ =
          2*(b*‖z‖^2)*|deriv Dense.cutoff (g z)| := by ring
      rw [H]
      have h' := mul_le_mul (mul_le_mul_of_nonneg_left hgz (by norm_num : (0:ℝ)≤2)) (hD (g z))
        (abs_nonneg _) (by norm_num : 0≤2*(4/3:ℝ))
      nlinarith only [h',hM]

end
end DiffusionLower.Revision20261203
