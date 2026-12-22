import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! A Gaussian marginal with positive determinant has a uniform Lebesgue
density upper bound. For the small-ball estimate it suffices to discard the
standard normal factor `(2π)^(-k/2)` and keep only the Jacobian. -/

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal MatrixOrder

namespace DiffusionLower.Revision20261203

noncomputable section

private theorem gaussian_one_le_volume : gaussianReal 0 1 ≤ volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  calc
    _ ≤ (volume : Measure ℝ).withDensity 1 := ?_
    _ = _ := withDensity_one
  apply withDensity_mono
  apply Filter.Eventually.of_forall
  intro x
  unfold gaussianPDF
  change ENNReal.ofReal (gaussianPDFReal 0 1 x) ≤ (1:ℝ≥0∞)
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  have hS : 1 ≤ sqrt (2*Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    linarith [Real.pi_gt_three]
  have hExp : exp (-x^2/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  rw [← one_div]
  apply (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ 1/sqrt (2*Real.pi))).trans
  rw [mul_one]
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

private theorem repeated_pi_mono_sigmaFinite {X : Type*} [MeasurableSpace X]
    (k : ℕ) (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] (h : P ≤ Q) :
    Measure.pi (fun _ : Fin k => P) ≤ Measure.pi (fun _ : Fin k => Q) := by
  induction k with
  | zero =>
      have he : Measure.pi (fun _ : Fin 0 => P) = Measure.pi (fun _ : Fin 0 => Q) := by
        apply Measure.pi_eq
        intro v _
        simp
      rw [he]
  | succ k ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) 0
      have he : (e.symm ∘ e)=id := funext e.symm_apply_apply
      have hP := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) 0).map_eq
      have hQ := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => Q) 0).map_eq
      have H := Measure.map_mono (Measure.prod_mono h ih) e.symm.measurable
      rw [← hP,← hQ] at H
      change Measure.map e.symm (Measure.map e (Measure.pi (fun _ : Fin (k+1) => P))) ≤
        Measure.map e.symm (Measure.map e (Measure.pi (fun _ : Fin (k+1) => Q))) at H
      simp only [Measure.map_map e.symm.measurable e.measurable,he,Measure.map_id] at H
      exact H

theorem standard_normal_product_dominated {I : Type*} [Fintype I] :
    Measure.pi (fun _ : I => gaussianReal 0 1) ≤ volume := by
  let e := (Fintype.equivFin I).symm
  let F := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e
  have H := Measure.map_mono (repeated_pi_mono_sigmaFinite (Fintype.card I) (gaussianReal 0 1)
    volume gaussian_one_le_volume) F.measurable
  rw [Measure.pi_map_piCongrLeft e (fun _ => gaussianReal 0 1),
    Measure.pi_map_piCongrLeft e (fun _ => volume)] at H
  exact H

theorem gaussian_coordinates_le_volume_inverse_determinant {I : Type*} [Fintype I] [DecidableEq I]
    (m : EuclideanSpace ℝ I) {S : Matrix I I ℝ} (hS : S.PosSemidef) (hDet : 0 < S.det) :
    (multivariateGaussian m S).map (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) ≤
      ENNReal.ofReal (sqrt S.det)⁻¹ • volume := by
  let A := CFC.sqrt S
  let f := fun x : I → ℝ => A.toLin' x
  let g := fun y : I → ℝ => m.ofLp+y
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hA : A.det=sqrt S.det := by simpa [A] using hS.det_sqrt
  have hA0 : A.det ≠ 0 := by rw [hA]; exact (sqrt_pos.2 hDet).ne'
  unfold multivariateGaussian
  rw [← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have H : ((WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) ∘
      (fun x : EuclideanSpace ℝ I => m+toEuclideanCLM (𝕜:=ℝ) (CFC.sqrt S) x)) ∘
      WithLp.toLp 2 = g ∘ f := by
    funext y
    ext i
    rfl
  rw [H,← Measure.map_map hg hf]
  have hBound := Measure.map_mono (Measure.map_mono standard_normal_product_dominated hf) hg
  rw [map_matrix_volume_pi_eq_smul_volume_pi hA0,Measure.map_smul _ hg.aemeasurable,
    show Measure.map g volume=volume from map_add_left_eq_self (μ:=volume) m.ofLp,
    hA,abs_of_pos (inv_pos.mpr (sqrt_pos.2 hDet))] at hBound
  exact hBound

end
end DiffusionLower.Revision20261203
