import DiffusionLower.SquareRoot.ImportanceCutoff

/-! The scalar part of the wrapped likelihood away from its informative
window. Reuse the old actual independent-sums estimate; explicitly
retain the mass of the scalar tail in addition to the gradient channel. -/

open MeasureTheory ProbabilityTheory Real
open DiffusionLower.SquareRoot.ImportanceCutoff

namespace DiffusionLower.Revision20261203
noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem scalar_iid_centered_mean_absolute {f : X → ℝ} (hf : Measurable f)
    (C : ℝ) (hc : ∀ x, |f x| ≤ C) {n : ℕ} (hn : 0 < n) :
    (∫ u : Fin n → X, |likelihoodAverage f n u-(∫ x, f x ∂μ)| ∂iidLaw μ n) ≤
      sqrt ((∫ x, (f x)^2 ∂μ)/n) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖=1 := by simp [e]
  let F := fun x => f x • e
  have hF : Measurable F := hf.smul measurable_const
  have hN (x : X) : ‖F x‖=|f x| := by
    unfold F
    rw [norm_smul,Real.norm_eq_abs,he,mul_one]
  have hB (x : X) : ‖F x‖ ≤ C := (hN x).trans_le (hc x)
  have h := integral_norm_centered_average_le μ hF C hB hn
  have hMean : (∫ x, F x ∂μ)=(∫ x, f x ∂μ) • e := integral_smul_const _ _
  have hEq (u : Fin n → X) : ‖(n:ℝ)⁻¹ • ∑ i, (F (u i)-(∫ x, F x ∂μ))‖ =
      |likelihoodAverage f n u-(∫ x, f x ∂μ)| := by
    rw [centered_average_eq μ F hn,hMean]
    unfold F likelihoodAverage
    rw [← Finset.sum_smul,smul_smul,← sub_smul,norm_smul,Real.norm_eq_abs,he,mul_one]
  simp_rw [hEq,hN,sq_abs] at h
  exact h

/-- Absolute mass deviation, with the exact scalar normalization one. -/
theorem likelihoodAverage_deviation_above_cutoff {W : X → ℝ}
    (hWm : Measurable W) (hW : Integrable W μ) (hWp : ∀ x, 0 < W x)
    (hW1 : ∫ x, W x ∂μ = 1) {n : ℕ} (hn : 0 < n) {A : ℝ} (hA : 0 < A) :
    (∫ u, |likelihoodAverage W n u-1| ∂iidLaw μ n) ≤
      sqrt (A/n)+2*(weightedLaw μ W).real {y | A<W y} := by
  classical
  let T := lowWeight W A
  let R := fun y => W y-T y
  have hTm : Measurable T := measurable_lowWeight hWm A
  have hTi : Integrable T μ := hW.indicator (measurableSet_le hWm measurable_const)
  have hRi : Integrable R μ := hW.sub hTi
  have hTN (y : X) : 0 ≤ T y := by
    unfold T lowWeight
    split_ifs
    · exact (hWp y).le
    · exact le_rfl
  have hTA (y : X) : |T y| ≤ A := by
    rw [abs_of_nonneg (hTN y)]
    unfold T lowWeight
    split_ifs <;> linarith
  have hTW (y : X) : T y ≤ W y := by
    unfold T lowWeight
    split_ifs <;> linarith [hWp y]
  have hR (y : X) : 0 ≤ R y := sub_nonneg.2 (hTW y)
  have hE : (∫ y, R y ∂μ)=(weightedLaw μ W).real {y | A<W y} := by
    rw [weightedLaw_real_eq_integral μ hWm (fun y => (hWp y).le) _ (measurableSet_lt measurable_const hWm)]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases h : A<W y
    · simp [R,T,lowWeight,h,not_le.mpr h]
    · simp [R,T,lowWeight,h,not_lt.mp h]
  have hTenergy : (∫ y, T y^2 ∂μ) ≤ A := by
    have hL : MemLp T 2 μ := MemLp.of_bound hTm.aestronglyMeasurable A
      (Filter.Eventually.of_forall (fun x => hTA x))
    calc
      _ ≤ ∫ y, A*W y ∂μ := by
        apply integral_mono hL.integrable_sq (hW.const_mul A)
        intro y
        change T y^2 ≤ A*W y
        rw [pow_two]
        exact mul_le_mul ((le_abs_self _).trans (hTA y)) (hTW y) (hTN y) hA.le
      _ = A := by rw [integral_const_mul,hW1,mul_one]
  have hCent := (scalar_iid_centered_mean_absolute μ hTm A hTA hn).trans
    (sqrt_le_sqrt (div_le_div_of_nonneg_right hTenergy (Nat.cast_nonneg n)))
  have hMean : (∫ y, T y ∂μ)+(∫ y, R y ∂μ)=1 := by
    rw [← integral_add hTi hRi]
    convert hW1 using 2
    funext y
    unfold R
    ring
  have hSplit (u : Fin n → X) :
      likelihoodAverage W n u=likelihoodAverage T n u+likelihoodAverage R n u := by
    unfold likelihoodAverage R
    rw [Finset.sum_sub_distrib]
    ring
  have hAvgR : (∫ u, likelihoodAverage R n u ∂iidLaw μ n) = ∫ y, R y ∂μ :=
    integral_average μ hRi hn
  have hAvgRN (u : Fin n → X) : 0 ≤ likelihoodAverage R n u := by
    unfold likelihoodAverage
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hR (u i))
  have hPoint (u : Fin n → X) :
      |likelihoodAverage W n u-1| ≤
        |likelihoodAverage T n u-(∫ x, T x ∂μ)|+likelihoodAverage R n u+(∫ x, R x ∂μ) := by
    rw [← hMean,hSplit,add_sub_add_comm]
    apply (abs_add_le _ _).trans
    rw [add_assoc]
    have h : |likelihoodAverage R n u-(∫ x, R x ∂μ)| ≤ likelihoodAverage R n u+(∫ x, R x ∂μ) := by
      have H := abs_sub (likelihoodAverage R n u) (∫ x, R x ∂μ)
      rwa [abs_of_nonneg (hAvgRN u),abs_of_nonneg (integral_nonneg hR)] at H
    exact add_le_add le_rfl h
  have hti : Integrable (fun u => |likelihoodAverage T n u-(∫ x, T x ∂μ)|) (iidLaw μ n) :=
    ((integrable_likelihoodAverage μ hTi n).sub (integrable_const _)).abs
  have hri := integrable_likelihoodAverage μ hRi n
  have hwi := ((integrable_likelihoodAverage μ hW n).sub (integrable_const (1:ℝ))).abs
  apply (integral_mono hwi ((hti.add hri).add (integrable_const _)) hPoint).trans
  have heq :
      (∫ x, |likelihoodAverage T n x-(∫ y, T y ∂μ)|+
        likelihoodAverage R n x+(∫ y, R y ∂μ) ∂iidLaw μ n) =
      (∫ x, |likelihoodAverage T n x-(∫ y, T y ∂μ)| ∂iidLaw μ n)
        +(∫ x, likelihoodAverage R n x ∂iidLaw μ n)+(∫ _ : Fin n → X, (∫ y, R y ∂μ) ∂iidLaw μ n) :=
    (integral_add (hti.add hri) (integrable_const _)).trans
      (congrArg (· + _) (integral_add hti hri))
  change _ ≤ _
  refine heq.le.trans ?_
  rw [hAvgR,integral_const,hE]
  simp only [probReal_univ,smul_eq_mul,one_mul]
  linarith

end
end DiffusionLower.Revision20261203
