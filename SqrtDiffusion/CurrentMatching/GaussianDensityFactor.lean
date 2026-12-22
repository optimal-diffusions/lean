import SqrtDiffusion.CurrentMatching.GaussianShiftTargets
import SqrtDiffusion.Probability.TotalVariationDensity

/-! The exact common perpendicular Gaussian density factor. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.GaussianShift
open DiffusionLower DiffusionLower.Revision20261203
open GaussianHeat
open _root_.DiffusionLower.Dense (padding projection)

def perpendicularFactor {d : ℕ} (hd : 1 ≤ d) (t : ℝ) (x : Euc d) : ℝ :=
  (2*Real.pi*t)^(-(d:ℝ)/2) * exp (-‖x-padding hd (projection hd x)‖^2/(2*t)) /
    (sqrt (2*Real.pi*t))⁻¹

theorem perpendicularFactor_pos {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    0 < perpendicularFactor hd t x := by
  unfold perpendicularFactor
  exact div_pos (mul_pos (rpow_pos_of_pos (by positivity) _) (exp_pos _)) (by positivity)

theorem kernel_factor {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (x : Euc d) (y : ℝ) :
    gaussianKernel d t (x-padding hd (compactScalarCoord.symm y)) =
      perpendicularFactor hd t x * gaussianPDFReal y t.toNNReal (x (Fin.castLE hd 0)) := by
  have hn := DiffusionLower.Dense.norm_sub_padding_sq hd 1 x (compactScalarCoord.symm y)
  simp only [one_smul] at hn
  have hlocal : ‖projection hd x-compactScalarCoord.symm y‖^2 = (x (Fin.castLE hd 0)-y)^2 := by
    rw [← compactScalarCoord.norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
      Real.norm_eq_abs,sq_abs,compactScalarCoord_apply,DiffusionLower.Dense.projection_apply]
  rw [hlocal] at hn
  have hc : (sqrt (2*Real.pi*t))⁻¹ ≠ 0 := by positivity
  unfold gaussianKernel perpendicularFactor gaussianPDFReal
  rw [hn,Real.coe_toNNReal _ ht.le]
  rw [show -((x (Fin.castLE hd 0)-y)^2+‖x-padding hd (projection hd x)‖^2)/(2*t) =
    -‖x-padding hd (projection hd x)‖^2/(2*t)-(x (Fin.castLE hd 0)-y)^2/(2*t) by ring,
    sub_eq_add_neg,exp_add]
  field_simp

theorem density_factor {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    smoothedDensity (prior hd m v) t x =
      perpendicularFactor hd t x * gaussianPDFReal m (v+t.toNNReal) (x (Fin.castLE hd 0)) := by
  rw [prior,smoothedDensity,DiffusionLower.Dense.embeddedPrior,integral_map (by fun_prop) (by
    unfold gaussianKernel; fun_prop),compactModelPrior,
    integral_map (by fun_prop) (by unfold gaussianKernel; fun_prop)]
  simp only [one_smul,sqrt_one,one_mul]
  simp_rw [kernel_factor hd ht]
  rw [integral_const_mul]
  change perpendicularFactor hd t x * density (gaussianReal m v) t (x (Fin.castLE hd 0)) = _
  rw [density_gaussianReal m v ht]

theorem scalar_density_order {m x : ℝ} (hm : 0 ≤ m) (s : ℝ≥0) (hs : 0 < s) :
    (0 ≤ x → gaussianPDFReal (-m) s x ≤ gaussianPDFReal m s x) ∧
    (x ≤ 0 → gaussianPDFReal m s x ≤ gaussianPDFReal (-m) s x) := by
  have hsR : 0 < (s:ℝ) := hs
  constructor <;> intro hx <;> unfold gaussianPDFReal
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(s:ℝ)) (by positivity : 0 < 2*(s:ℝ))).2
    nlinarith [mul_nonneg hm hx]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(s:ℝ)) (by positivity : 0 < 2*(s:ℝ))).2
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm hx]

theorem density_order {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 0 ≤ m) (v : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    (x ∈ halfspace hd → smoothedDensity (prior hd (-m) v) t x ≤ smoothedDensity (prior hd m v) t x) ∧
    (x ∉ halfspace hd → smoothedDensity (prior hd m v) t x ≤ smoothedDensity (prior hd (-m) v) t x) := by
  have hs : 0 < v+t.toNNReal := by
    have : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    positivity
  rw [density_factor hd m v ht,density_factor hd (-m) v ht]
  constructor
  · intro hx
    exact mul_le_mul_of_nonneg_left ((scalar_density_order hm _ hs).1 hx) (perpendicularFactor_pos hd ht x).le
  · intro hx
    exact mul_le_mul_of_nonneg_left ((scalar_density_order hm _ hs).2 (le_of_lt (not_le.mp hx)))
      (perpendicularFactor_pos hd ht x).le

end SqrtDiffusion.CurrentMatching.GaussianShift
