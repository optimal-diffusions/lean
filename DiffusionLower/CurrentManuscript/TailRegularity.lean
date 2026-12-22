import DiffusionLower.CurrentManuscript.TailModelPosterior
import DiffusionLower.Revision20261203.PreprocessingExactCompactSmooth

/-! The current tail score has the all-positive-time modulus printed in (4771). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem currentTailScalarLaw_ae_mem_nonneg {a R ell β w : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ y ∂currentTailScalarLaw a R ell β w, y ∈ Icc (0:ℝ) R :=
  (currentTailScalarLaw_ae_mem a R ell β w).mono fun _ hy => ⟨ha.trans hy.1, hy.2⟩

theorem currentTailModelPrior_ae_norm {a R ell β w : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ y ∂compactModelPrior (currentTailScalarLaw a R ell β w) 1, ‖y‖ ≤ R := by
  unfold compactModelPrior
  apply (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [currentTailScalarLaw_ae_mem_nonneg (R := R) (ell := ell) (β := β) (w := w) ha]
    with y hy
  simpa only [Real.sqrt_one, one_mul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_nonneg hy.1] using hy.2

theorem currentTailModelScore_smooth {a R ell β w : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    IsSmoothField 1 (exactScore (compactModelPrior (currentTailScalarLaw a R ell β w) 1)) := by
  let := isProbabilityMeasure_currentTailScalarLaw ha haR hell hβ hβ' hw hw'
  let := compactModelPrior_probability (currentTailScalarLaw a R ell β w) 1
  exact exactScore_joint_smooth_of_bounded_prior _ (currentTailModelPrior_ae_norm ha.le)

theorem currentTailModelScore_lipschitz {δ R β w t : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (ht : 0 < t)
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hlogβ : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) (hw : 1 ≤ w) (hw' : w ≤ 2)
    (x y : Euc 1) :
    ‖exactScore (compactModelPrior (currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w) 1) t x -
      exactScore (compactModelPrior (currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w) 1) t y‖ ≤
      (129/t*(1+min (t/δ) (Real.log (R/(Real.sqrt δ/4)))))*‖x-y‖ := by
  let μ := currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w
  let π := compactModelPrior μ 1
  let := isProbabilityMeasure_currentTailScalarLaw (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8)
    (by positivity) haR (by positivity) hβ.le hβ' hw hw'
  let := compactModelPrior_probability μ 1
  have hb := currentTailModelPrior_ae_norm (R := R) (ell := Real.sqrt δ/8) (β := β) (w := w)
    (show 0 ≤ Real.sqrt δ/4 by positivity)
  have hπ : MemLp id 2 π := MemLp.of_bound (by fun_prop) R hb
  let v := min (t/δ) (Real.log (R/(Real.sqrt δ/4)))
  have hv : 0 ≤ v := le_min (div_nonneg ht.le hδ.le) (zero_le_one.trans hJ)
  have hcov (z : Euc 1) : ‖physicalCovariance π t z‖ ≤ 128*(1+v) := by
    let : IsProbabilityMeasure (μ.tilted (fun u => -(compactScalarCoord z-u)^2/(2*t))) :=
      isProbabilityMeasure_currentTailPosterior (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8)
      (t := t) (x := compactScalarCoord z) (by positivity) haR (by positivity) hβ.le hβ' hw hw'
    apply (norm_physicalCovariance_compactModelPrior_le μ ht z).trans
    apply (div_le_iff₀ ht).mpr
    exact (currentTailPosterior_physical_variance (x := compactScalarCoord z)
      hδ haR ht hJ hβ hβ' hlogβ hw hw').trans_eq (by dsimp [v]; ring)
  have hderiv (z : Euc 1) : ‖fderiv ℝ (exactScore π t) z‖ ≤ 129/t*(1+v) := by
    rw [(hasFDerivAt_exactPhysicalScore π hπ ht z).fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht)]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr ht.le)).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (hcov z)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euc 1))) (inv_nonneg.mpr ht.le)).trans
    rw [← div_eq_inv_mul]
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right ht).mpr
    nlinarith
  exact (convex_univ : Convex ℝ (univ : Set (Euc 1))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hasFDerivAt_exactPhysicalScore π hπ ht z).differentiableAt)
    (fun z _ => hderiv z) (mem_univ _) (mem_univ _)

end DiffusionLower.CurrentManuscript
