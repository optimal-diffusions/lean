import DiffusionLower.Revision20261203.PreprocessingWrappedInformation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Actual normalized phase-gradient test for the wrapped likelihood.
Its mean under the tilted law is exactly zero, not assumed. -/

open MeasureTheory ProbabilityTheory Real Set InnerProductSpace
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m : ℕ}

def wrappedDerivativeUpper (ell : ℝ) (s : ℝ≥0) : ℝ :=
  ((sqrt (2*π*(s:ℝ)))⁻¹*(1+(s:ℝ))/(s:ℝ)*sqrt (2*π*(2*(s:ℝ)))) *
    (1+2*(ell*(sqrt (2*π*(2*(s:ℝ))))⁻¹))

def wrappedLogGradient (ell : ℝ) (s : ℝ≥0) (p : Euc m) (u : Fin m → ℝ) : Euc m :=
  WithLp.toLp 2 (fun i =>
    -deriv (realWrappedGaussian ell s) (u i-p i)/realWrappedGaussian ell s (u i-p i))

def wrappedLogGradientUpper (m : ℕ) (ell : ℝ) (s : ℝ≥0) : ℝ :=
  sqrt (m:ℝ)*(wrappedDerivativeUpper ell s / wrappedScalarLower ell s)

theorem wrappedLogGradient_measurable (ell : ℝ) (s : ℝ≥0) (p : Euc m) :
    Measurable (wrappedLogGradient ell s p) := by
  unfold wrappedLogGradient
  have hK : Measurable (realWrappedGaussian ell s) := by
    unfold realWrappedGaussian
    exact Measurable.tsum (fun j => measurable_const.mul ((measurable_gaussianPDFReal _ _).comp (by fun_prop)))
  have hD := measurable_deriv (realWrappedGaussian ell s)
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro i
  have hsub : Measurable (fun u : Fin m → ℝ => u i-p i) := by fun_prop
  exact ((hD.comp hsub).neg).div (hK.comp hsub)

theorem wrappedDerivativeUpper_nonneg {ell : ℝ} (hL : 0 < ell) (s : ℝ≥0) :
    0 ≤ wrappedDerivativeUpper ell s := by
  unfold wrappedDerivativeUpper
  positivity

theorem wrappedLogGradient_norm_le {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (u : Fin m → ℝ) :
    ‖wrappedLogGradient ell s p u‖ ≤ wrappedLogGradientUpper m ell s := by
  let C := wrappedDerivativeUpper ell s / wrappedScalarLower ell s
  have hC : 0 ≤ C := div_nonneg (wrappedDerivativeUpper_nonneg hL s) (wrappedScalarLower_pos hL hs).le
  have hcoord (i : Fin m) : |wrappedLogGradient ell s p u i| ≤ C := by
    change |-deriv (realWrappedGaussian ell s) (u i-p i)/realWrappedGaussian ell s (u i-p i)| ≤ C
    have hp := (wrappedScalarLower_pos hL hs).trans_le (wrappedScalarLower_le hL hs (u i-p i))
    rw [abs_div,abs_neg,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right (realWrappedGaussian_deriv_envelope hL hs _) hp.le).trans
      (div_le_div_of_nonneg_left (wrappedDerivativeUpper_nonneg hL s)
        (wrappedScalarLower_pos hL hs) (wrappedScalarLower_le hL hs _))
  change ‖wrappedLogGradient ell s p u‖ ≤ sqrt (m:ℝ)*C
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) hC),
    EuclideanSpace.real_norm_sq_eq,mul_pow,sq_sqrt (Nat.cast_nonneg m)]
  calc
    _ ≤ ∑ _i : Fin m, C^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) hC).2 (hcoord i))
    _ = _ := by simp

theorem wrappedWord_log_hasFDerivAt {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (u : Fin m → ℝ) :
    HasFDerivAt (fun q => log (wrappedWordReal ell s q u))
      ((toDual ℝ (Euc m)) (wrappedLogGradient ell s p u)) p := by
  let K := realWrappedGaussian ell s
  let L (i : Fin m) : Euc m →L[ℝ] ℝ :=
    (-deriv K (u i-p i)/K (u i-p i)) • (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin m => ℝ) i)
  have hPos (z : ℝ) : 0 < K z :=
    (wrappedScalarLower_pos hL hs).trans_le (wrappedScalarLower_le hL hs z)
  have hLog (q : Euc m) : log (wrappedWordReal ell s q u) = ∑ i, log (K (u i-q i)) := by
    rw [wrappedWordReal_as_product hL hs,Real.log_prod]
    exact fun i _ => (hPos _).ne'
  have hOne (i : Fin m) : HasFDerivAt (fun q : Euc m => log (K (u i-q i))) (L i) p := by
    have HK := hasDerivAt_realWrappedGaussian hL hs (u i-p i)
    have HD : HasDerivAt K (deriv K (u i-p i)) (u i-p i) := by
      rw [show deriv K (u i-p i)=_ from HK.deriv]
      exact HK
    have H := (HD.log (hPos _).ne').hasFDerivAt.comp p
      ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin m => ℝ) i).hasFDerivAt.const_sub (u i))
    have hEq :
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv K (u i-p i)/K (u i-p i))).comp
          (-(PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin m => ℝ) i)) = L i := by
      ext v
      change (-(v i))*(deriv K (u i-p i)/K (u i-p i)) =
        (-deriv K (u i-p i)/K (u i-p i))*v i
      ring
    rw [hEq] at H
    exact H
  have hSum := HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hOne i)
  have hDual : (∑ i, L i) = (toDual ℝ (Euc m)) (wrappedLogGradient ell s p u) := by
    ext v
    rw [toDual_apply_apply,PiLp.inner_apply]
    change ContinuousLinearMap.apply ℝ ℝ v (∑ i, L i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [L,K,wrappedLogGradient,smul_eq_mul,mul_comm]
  rw [hDual] at hSum
  simp_rw [hLog]
  exact hSum

theorem wrappedWord_hasFDerivAt {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (u : Fin m → ℝ) :
    HasFDerivAt (fun q => wrappedWordReal ell s q u)
      (wrappedWordReal ell s p u • (toDual ℝ (Euc m)) (wrappedLogGradient ell s p u)) p := by
  have H := (wrappedWord_log_hasFDerivAt hL hs p u).exp
  simp_rw [exp_log (wrappedWordReal_pos hL hs _ u)] at H
  exact H

theorem wrappedLogGradient_tilted_mean_zero {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) :
    (∫ u, wrappedLogGradient ell s p u ∂weightedLaw
      (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (wrappedWordReal ell s p)) = 0 := by
  let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let W := wrappedWordReal ell s p
  let G := wrappedLogGradient ell s p
  let L := (toDual ℝ (Euc m)).toContinuousLinearEquiv.toContinuousLinearMap
  let C := wrappedLogGradientUpper m ell s
  let B := (wrappedScalarUpper ell s)^m
  have hB : 0 ≤ B := pow_nonneg (wrappedScalarUpper_nonneg hL s) _
  have hC : 0 ≤ C := by
    unfold C wrappedLogGradientUpper
    exact mul_nonneg (sqrt_nonneg _) (div_nonneg (wrappedDerivativeUpper_nonneg hL s)
      (wrappedScalarLower_pos hL hs).le)
  have hM (q : Euc m) : Measurable (fun u => wrappedWordReal ell s q u •
      (toDual ℝ (Euc m)) (wrappedLogGradient ell s q u)) :=
    (wrappedWordReal_measurable ell s q).smul
      ((toDual ℝ (Euc m)).continuous.measurable.comp (wrappedLogGradient_measurable ell s q))
  have hBnd (q : Euc m) (u : Fin m → ℝ) : ‖wrappedWordReal ell s q u •
      (toDual ℝ (Euc m)) (wrappedLogGradient ell s q u)‖ ≤ B*C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (wrappedWordReal_pos hL hs q u),
      (toDual ℝ (Euc m)).norm_map]
    exact mul_le_mul (wrappedWordReal_mem_Icc hL hs q u).2 (wrappedLogGradient_norm_le hL hs q u)
      (norm_nonneg _) hB
  have hWint : Integrable W mu := by
    apply (integrable_const B).mono' (wrappedWordReal_measurable ell s p).aestronglyMeasurable
    filter_upwards [] with u
    rw [Real.norm_of_nonneg (wrappedWordReal_pos hL hs p u).le]
    exact (wrappedWordReal_mem_Icc hL hs p u).2
  have hDiff : HasFDerivAt (fun q => ∫ u, wrappedWordReal ell s q u ∂mu)
      (∫ u, W u • (toDual ℝ (Euc m)) (G u) ∂mu) p := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ:=mu) (F:=fun q u => wrappedWordReal ell s q u)
      (F':=fun q u => wrappedWordReal ell s q u • (toDual ℝ (Euc m)) (wrappedLogGradient ell s q u))
      (s:=Set.univ) (bound:=fun _ => B*C) Filter.univ_mem
    · exact Filter.Eventually.of_forall (fun q => (wrappedWordReal_measurable ell s q).aestronglyMeasurable)
    · exact hWint
    · exact (hM p).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun u q _ => hBnd q u)
    · exact integrable_const _
    · exact Filter.Eventually.of_forall (fun u q _ => wrappedWord_hasFDerivAt hL hs q u)
  have heq : (fun q : Euc m => ∫ u, wrappedWordReal ell s q u ∂mu) = (fun _ => 1) :=
    funext (fun q => wrappedWordReal_phase_mean hL hs q)
  rw [heq] at hDiff
  have hZero : (∫ u, W u • (toDual ℝ (Euc m)) (G u) ∂mu) = 0 :=
    hDiff.unique (hasFDerivAt_const _ _)
  have hGI : Integrable (fun u => W u • G u) mu := by
    apply (integrable_const (B*C)).mono'
      ((wrappedWordReal_measurable ell s p).smul (wrappedLogGradient_measurable ell s p)).aestronglyMeasurable
    filter_upwards [] with u
    change ‖W u • G u‖ ≤ B*C
    rw [norm_smul,Real.norm_of_nonneg (wrappedWordReal_pos hL hs p u).le]
    exact mul_le_mul (wrappedWordReal_mem_Icc hL hs p u).2 (wrappedLogGradient_norm_le hL hs p u)
      (norm_nonneg _) hB
  change (∫ u, G u ∂weightedLaw mu W)=0
  rw [integral_weightedLaw mu (wrappedWordReal_measurable ell s p) (fun u => (wrappedWordReal_pos hL hs p u).le)]
  apply (toDual ℝ (Euc m)).injective
  change L (∫ u, W u • G u ∂mu)=L 0
  rw [← L.integral_comp_comm hGI,L.map_zero]
  simp_rw [L.map_smul]
  exact hZero

end
end DiffusionLower.Revision20261203
