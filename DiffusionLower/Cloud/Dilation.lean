import DiffusionLower.Model.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Dilation equivariance of the exact score

Source: `main_lower.tex`, Lemma `lem:common-embedding`, the dilation half of
`eq:common-embedding`: the ambient field is built from the local one by
`ŝ_t(x) = λ^{-1} ŝ^{loc}_{t/λ²}(x/λ)` in the active coordinates.

That formula is forced: dilating a prior by `λ` rescales its smoothed density by
`λ^{-d}` and reparametrizes the noise variance by `λ²`, so the score of the
dilated prior is exactly `λ^{-1}` times the local score at the rescaled point
and variance.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace DiffusionLower.Cloud

variable {d : ℕ}

/-! ### Gradients under a scaling -/

open InnerProductSpace in
theorem toDualSymm_smul (c : ℝ) (L : StrongDual ℝ (Euc d)) :
    (toDual ℝ (Euc d)).symm (c • L) = c • (toDual ℝ (Euc d)).symm L := by
  refine ext_inner_right ℝ fun w => ?_
  rw [real_inner_smul_left, toDual_symm_apply, toDual_symm_apply]
  simp

theorem gradient_const_mul (c : ℝ) (f : Euc d → ℝ) (x : Euc d) :
    gradient (fun z => c * f z) x = c • gradient f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hf : DifferentiableAt ℝ f x
  · rw [gradient, gradient, (hf.hasFDerivAt.const_mul c).fderiv, toDualSymm_smul]
  · have hcf : ¬ DifferentiableAt ℝ (fun z => c * f z) x := by
      intro hcf
      refine hf ?_
      have := hcf.const_mul c⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hc] using this
    rw [gradient_eq_zero_of_not_differentiableAt hcf,
      gradient_eq_zero_of_not_differentiableAt hf, smul_zero]

theorem gradient_comp_smul {f : Euc d → ℝ} {lam : ℝ} (hlam : lam ≠ 0) (x : Euc d) :
    gradient (fun z => f (lam⁻¹ • z)) x = lam⁻¹ • gradient f (lam⁻¹ • x) := by
  have hscale : HasFDerivAt (fun z : Euc d => lam⁻¹ • z)
      (lam⁻¹ • (ContinuousLinearMap.id ℝ (Euc d))) x :=
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.id ℝ (Euc d))).const_smul lam⁻¹
  by_cases hf : DifferentiableAt ℝ f (lam⁻¹ • x)
  · have hcomp : HasFDerivAt (fun z : Euc d => f (lam⁻¹ • z))
        ((fderiv ℝ f (lam⁻¹ • x)).comp (lam⁻¹ • ContinuousLinearMap.id ℝ (Euc d))) x :=
      hf.hasFDerivAt.comp x hscale
    rw [gradient, gradient, hcomp.fderiv]
    rw [show (fderiv ℝ f (lam⁻¹ • x)).comp (lam⁻¹ • ContinuousLinearMap.id ℝ (Euc d))
        = lam⁻¹ • fderiv ℝ f (lam⁻¹ • x) by
      ext w
      simp]
    exact toDualSymm_smul _ _
  · have hcf : ¬ DifferentiableAt ℝ (fun z : Euc d => f (lam⁻¹ • z)) x := by
      intro hcf
      refine hf ?_
      have hback : HasFDerivAt (fun z : Euc d => lam • z)
          (lam • (ContinuousLinearMap.id ℝ (Euc d))) (lam⁻¹ • x) :=
        (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.id ℝ (Euc d))).const_smul lam
      have hx : lam • (lam⁻¹ • x) = x := by
        rw [smul_smul, mul_inv_cancel₀ hlam, one_smul]
      have hcf' : DifferentiableAt ℝ (fun z : Euc d => f (lam⁻¹ • z))
          (lam • (lam⁻¹ • x)) := by rwa [hx]
      have hc2 := DifferentiableAt.comp (lam⁻¹ • x) hcf' hback.differentiableAt
      have heq : (fun z : Euc d => f (lam⁻¹ • z)) ∘ (fun w : Euc d => lam • w) = f := by
        funext w
        rw [Function.comp_apply, smul_smul, inv_mul_cancel₀ hlam, one_smul]
      rwa [heq] at hc2
    rw [gradient_eq_zero_of_not_differentiableAt hcf,
      gradient_eq_zero_of_not_differentiableAt hf, smul_zero]

/-! ### The dilated prior -/

/-- The prior dilated by `λ`. -/
noncomputable def dilate (lam : ℝ) (π : Measure (Euc d)) : Measure (Euc d) :=
  π.map (fun y => lam • y)

theorem gaussianKernel_smul {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (x z : Euc d) :
    gaussianKernel d t (x - lam • z)
      = lam ^ (-(d : ℝ)) * gaussianKernel d (t / lam ^ 2) (lam⁻¹ • x - z) := by
  have hl : lam ≠ 0 := ne_of_gt hlam
  have hnorm : ‖x - lam • z‖ ^ 2 = lam ^ 2 * ‖lam⁻¹ • x - z‖ ^ 2 := by
    rw [show x - lam • z = lam • (lam⁻¹ • x - z) by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hl, one_smul]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]
  have hexp : -(lam ^ 2 * ‖lam⁻¹ • x - z‖ ^ 2) / (2 * t)
      = -‖lam⁻¹ • x - z‖ ^ 2 / (2 * (t / lam ^ 2)) := by
    field_simp
  have hbase : (2 * Real.pi * (t / lam ^ 2)) = (2 * Real.pi * t) * (lam ^ 2)⁻¹ := by
    field_simp
  have hinv : ((lam ^ 2 : ℝ)⁻¹) ^ (-(d : ℝ) / 2) = lam ^ (d : ℝ) := by
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_neg_one, ← Real.rpow_mul hlam.le,
      ← Real.rpow_mul hlam.le]
    congr 1
    ring
  have hsplit : (2 * Real.pi * t * (lam ^ 2 : ℝ)⁻¹) ^ (-(d : ℝ) / 2)
      = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * lam ^ (d : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), hinv]
  have hcancel : lam ^ (-(d : ℝ)) * lam ^ (d : ℝ) = 1 := by
    rw [← Real.rpow_add hlam]
    norm_num
  rw [gaussianKernel, gaussianKernel, hnorm, hexp, hbase, hsplit]
  rw [show lam ^ (-(d : ℝ))
      * ((2 * Real.pi * t) ^ (-(d : ℝ) / 2) * lam ^ (d : ℝ)
        * Real.exp (-‖lam⁻¹ • x - z‖ ^ 2 / (2 * (t / lam ^ 2))))
      = (lam ^ (-(d : ℝ)) * lam ^ (d : ℝ))
        * ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)
          * Real.exp (-‖lam⁻¹ • x - z‖ ^ 2 / (2 * (t / lam ^ 2)))) by ring,
    hcancel, one_mul]

theorem smoothedDensity_dilate {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (π : Measure (Euc d)) (x : Euc d) :
    smoothedDensity (dilate lam π) t x
      = lam ^ (-(d : ℝ)) * smoothedDensity π (t / lam ^ 2) (lam⁻¹ • x) := by
  have hcont : Continuous (fun y : Euc d => gaussianKernel d t (x - y)) := by
    unfold gaussianKernel
    fun_prop
  rw [smoothedDensity, dilate,
    integral_map (by fun_prop : AEMeasurable (fun y : Euc d => lam • y) π)
      hcont.aestronglyMeasurable]
  rw [show (fun z : Euc d => gaussianKernel d t (x - lam • z))
      = fun z : Euc d => lam ^ (-(d : ℝ)) * gaussianKernel d (t / lam ^ 2) (lam⁻¹ • x - z) by
    funext z
    exact gaussianKernel_smul hlam ht x z]
  rw [integral_const_mul]
  rfl

theorem exactScore_dilate {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (π : Measure (Euc d)) (x : Euc d) :
    exactScore (dilate lam π) t x = lam⁻¹ • exactScore π (t / lam ^ 2) (lam⁻¹ • x) := by
  have hl : lam ≠ 0 := ne_of_gt hlam
  have hc : lam ^ (-(d : ℝ)) ≠ 0 := by positivity
  have hfun : smoothedDensity (dilate lam π) t
      = fun z : Euc d =>
          lam ^ (-(d : ℝ)) * smoothedDensity π (t / lam ^ 2) (lam⁻¹ • z) := by
    funext z
    exact smoothedDensity_dilate hlam ht π z
  have hgrad : gradient (smoothedDensity (dilate lam π) t) x
      = lam ^ (-(d : ℝ)) • (lam⁻¹ • gradient (smoothedDensity π (t / lam ^ 2)) (lam⁻¹ • x)) := by
    rw [hfun, gradient_const_mul, gradient_comp_smul hl]
  rw [exactScore, hgrad, smoothedDensity_dilate hlam ht, exactScore, smul_smul, smul_smul,
    smul_smul]
  congr 1
  field_simp

/-- The smoothed law of a dilated prior is the dilation of a reparametrized
smoothed law. -/
theorem smoothed_dilate {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (π : Measure (Euc d)) [SFinite π] :
    smoothed (dilate lam π) t = dilate lam (smoothed π (t / lam ^ 2)) := by
  have hl : lam ≠ 0 := ne_of_gt hlam
  have hsqrt : Real.sqrt (t / lam ^ 2) = lam⁻¹ * Real.sqrt t := by
    rw [show t / lam ^ 2 = (lam⁻¹) ^ 2 * t by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hprod : (Measure.map (fun y : Euc d => lam • y) π).prod (stdGaussian (Euc d))
      = Measure.map (Prod.map (fun y : Euc d => lam • y) (id : Euc d → Euc d))
          (π.prod (stdGaussian (Euc d))) := by
    conv_lhs =>
      rw [show (stdGaussian (Euc d))
        = Measure.map (id : Euc d → Euc d) (stdGaussian (Euc d)) from Measure.map_id.symm]
    exact Measure.map_prod_map π (stdGaussian (Euc d)) (by fun_prop) measurable_id
  rw [smoothed, smoothed, dilate, dilate, hprod,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, hsqrt, smul_add,
    smul_smul, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]

/-- Dilation as a measurable equivalence, so that changes of variables need no
measurability side conditions. -/
noncomputable def dilateEquiv (lam : ℝ) (hl : lam ≠ 0) : Euc d ≃ᵐ Euc d :=
  (Homeomorph.smulOfNeZero lam hl).toMeasurableEquiv

theorem dilate_eq_map_equiv {lam : ℝ} (hl : lam ≠ 0) (π : Measure (Euc d)) :
    dilate lam π = π.map (dilateEquiv lam hl) := rfl

/-- The dilated field: `ŝ_t(x) = λ⁻¹ ŝ^{loc}_{t/λ²}(x/λ)`. -/
noncomputable def dilateField (lam : ℝ) (sloc : ℝ → Euc d → Euc d) : ℝ → Euc d → Euc d :=
  fun t x => lam⁻¹ • sloc (t / lam ^ 2) (lam⁻¹ • x)

/-- **The dilation half of `eq:common-score-invariance`:** dilating the prior
and the field rescales the normalized squared score error by `λ⁻²`, which is
exactly the reparametrization of the noise variance. -/
theorem scoreError_dilate {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (π : Measure (Euc d)) [SFinite π] (sloc : ℝ → Euc d → Euc d) :
    (∫⁻ x, ENNReal.ofReal
        (‖dilateField lam sloc t x - exactScore (dilate lam π) t x‖ ^ 2)
      ∂(smoothed (dilate lam π) t))
      = ENNReal.ofReal ((lam ^ 2)⁻¹) * ∫⁻ y, ENNReal.ofReal
          (‖sloc (t / lam ^ 2) y - exactScore π (t / lam ^ 2) y‖ ^ 2)
        ∂(smoothed π (t / lam ^ 2)) := by
  have hl : lam ≠ 0 := ne_of_gt hlam
  rw [smoothed_dilate hlam ht, dilate_eq_map_equiv hl,
    lintegral_map_equiv _ (dilateEquiv lam hl)]
  rw [← lintegral_const_mul' _ _ (by simp : ENNReal.ofReal ((lam ^ 2)⁻¹) ≠ ⊤)]
  refine lintegral_congr fun y => ?_
  have hy : (dilateEquiv lam hl : Euc d → Euc d) y = lam • y := rfl
  rw [hy, dilateField, exactScore_dilate hlam ht, smul_smul, inv_mul_cancel₀ hl, one_smul]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hlam), mul_pow, ← ENNReal.ofReal_mul (by positivity), inv_pow]

end DiffusionLower.Cloud
