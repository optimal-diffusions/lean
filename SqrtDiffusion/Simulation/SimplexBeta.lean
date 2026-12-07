import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar beta integral for the ordered simplex

The beta integral used here is the proved Mathlib beta-density normalization,
from the project's pinned Mathlib revision. This file contains only its
one-dimensional rescaling and the resulting gamma normalizer recurrence.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- The exact total mass of the inverse-square-root ordered-simplex density. -/
def simplexNormalizer (n : ℕ) (h : ℝ) : ℝ :=
  h ^ ((n : ℝ) / 2) * Real.Gamma (1 / 2) ^ n / Real.Gamma (1 + (n : ℝ) / 2)

lemma simplexNormalizer_pos (n : ℕ) {h : ℝ} (hh : 0 < h) :
    0 < simplexNormalizer n h := by
  unfold simplexNormalizer
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hh _)
    (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) _))
    (Real.Gamma_pos_of_pos (by positivity))

@[simp] lemma simplexNormalizer_zero (h : ℝ) : simplexNormalizer 0 h = 1 := by
  simp [simplexNormalizer, Real.Gamma_one]

lemma simplexNormalizer_one (h : ℝ) : simplexNormalizer 1 h = 2 * Real.sqrt h := by
  have hg : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  unfold simplexNormalizer
  norm_num only [Nat.cast_one, pow_one]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.sqrt_eq_rpow]
  field_simp [hg]

lemma lintegral_beta_powers {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1))) =
      ENNReal.ofReal (beta a b) := by
  have hB := beta_pos ha hb
  calc
    _ = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (beta a b) *
        ENNReal.ofReal (1 / beta a b * x ^ (a - 1) * (1 - x) ^ (b - 1)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x _
      dsimp only
      rw [← ENNReal.ofReal_mul hB.le]
      congr 1
      field_simp [hB.ne']
    _ = ENNReal.ofReal (beta a b) *
        ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (1 / beta a b * x ^ (a - 1) * (1 - x) ^ (b - 1)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (beta a b) := by
      rw [← lintegral_betaPDF, lintegral_betaPDF_eq_one ha hb, mul_one]

lemma lintegral_beta_powers_scaled {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    (∫⁻ x in Ioo (0 : ℝ) h, ENNReal.ofReal (x ^ (a - 1) * (h - x) ^ (b - 1))) =
      ENNReal.ofReal (h ^ (a + b - 1) * beta a b) := by
  have himage : (fun x : ℝ => h * x) '' Ioo 0 1 = Ioo 0 h := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mul_pos hh hy.1, by nlinarith [hy.2]⟩
    · intro hx
      refine ⟨x / h, ⟨div_pos hx.1 hh, (div_lt_one hh).2 hx.2⟩, ?_⟩
      exact mul_div_cancel₀ x hh.ne'
  have hinj : InjOn (fun x : ℝ => h * x) (Ioo 0 1) :=
    fun _ _ _ _ he => mul_left_cancel₀ hh.ne' he
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x => h * x)
    (f' := fun _ => h) measurableSet_Ioo
    (fun x _ => by simpa only [id_eq, mul_one] using
      ((hasDerivAt_id x).const_mul h).hasDerivWithinAt) hinj]
  simp only [abs_of_pos hh]
  calc
    _ = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (h ^ (a + b - 1)) *
        ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [← ENNReal.ofReal_mul hh.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)]
      congr 1
      rw [show h - h * x = h * (1 - x) by ring,
        Real.mul_rpow hh.le hx.1.le, Real.mul_rpow hh.le (sub_pos.mpr hx.2).le]
      have hp : h * h ^ (a - 1) * h ^ (b - 1) = h ^ (a + b - 1) := by
        calc
          _ = h ^ (1 : ℝ) * h ^ (a - 1) * h ^ (b - 1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; ring
      calc
        _ = (h * h ^ (a - 1) * h ^ (b - 1)) * (x ^ (a - 1) * (1 - x) ^ (b - 1)) := by ring
        _ = _ := by rw [hp]
    _ = ENNReal.ofReal (h ^ (a + b - 1)) * ENNReal.ofReal (beta a b) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_beta_powers ha hb]
    _ = _ := (ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)).symm

/-- Integrating out the final gap gives the next ordered-simplex normalizer. -/
lemma lintegral_simplexNormalizer_step (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫⁻ u in Ioo (0 : ℝ) h, ENNReal.ofReal (simplexNormalizer n u) *
      ENNReal.ofReal ((Real.sqrt (h - u))⁻¹)) =
      ENNReal.ofReal (simplexNormalizer (n + 1) h) := by
  have ha : 0 < 1 + (n : ℝ) / 2 := by positivity
  have hb : 0 < (1 / 2 : ℝ) := by norm_num
  have hg : 0 < Real.Gamma (1 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos ha
  have hc : 0 ≤ Real.Gamma (1 / 2 : ℝ) ^ n / Real.Gamma (1 + (n : ℝ) / 2) :=
    div_nonneg (pow_nonneg (Real.Gamma_pos_of_pos hb).le _) hg.le
  calc
    _ = ∫⁻ u in Ioo (0 : ℝ) h,
        ENNReal.ofReal (Real.Gamma (1 / 2 : ℝ) ^ n / Real.Gamma (1 + (n : ℝ) / 2)) *
        ENNReal.ofReal (u ^ ((1 + (n : ℝ) / 2) - 1) * (h - u) ^ ((1 / 2 : ℝ) - 1)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      rw [← ENNReal.ofReal_mul (simplexNormalizer_pos n hu.1).le,
        ← ENNReal.ofReal_mul hc]
      congr 1
      rw [show (1 + (n : ℝ) / 2) - 1 = (n : ℝ) / 2 by ring,
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (sub_pos.mpr hu.2).le, ← Real.sqrt_eq_rpow]
      unfold simplexNormalizer
      ring
    _ = ENNReal.ofReal (Real.Gamma (1 / 2 : ℝ) ^ n / Real.Gamma (1 + (n : ℝ) / 2)) *
        ENNReal.ofReal (h ^ ((1 + (n : ℝ) / 2) + 1 / 2 - 1) *
          beta (1 + (n : ℝ) / 2) (1 / 2)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_beta_powers_scaled ha hb hh]
    _ = _ := by
      rw [← ENNReal.ofReal_mul hc]
      congr 1
      unfold beta simplexNormalizer
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      rw [show 1 + (n : ℝ) / 2 + 1 / 2 - 1 = ((n : ℝ) + 1) / 2 by ring,
        show 1 + (n : ℝ) / 2 + 1 / 2 = 1 + ((n : ℝ) + 1) / 2 by ring]
      field_simp

@[fun_prop] lemma measurable_simplexNormalizer (n : ℕ) : Measurable (simplexNormalizer n) := by
  unfold simplexNormalizer
  fun_prop

lemma lintegral_ofReal_simplexNormalizer_step (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫⁻ u in Ioo (0 : ℝ) h,
      ENNReal.ofReal (simplexNormalizer n u * (Real.sqrt (h - u))⁻¹)) =
      ENNReal.ofReal (simplexNormalizer (n + 1) h) := by
  calc
    _ = ∫⁻ u in Ioo (0 : ℝ) h, ENNReal.ofReal (simplexNormalizer n u) *
        ENNReal.ofReal ((Real.sqrt (h - u))⁻¹) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      exact ENNReal.ofReal_mul (simplexNormalizer_pos n hu.1).le
    _ = _ := lintegral_simplexNormalizer_step n hh

/-- The scalar recurrence is a genuine integrable integral, not a totalized value. -/
lemma integrableOn_simplexNormalizer_step (n : ℕ) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun u => simplexNormalizer n u * (Real.sqrt (h - u))⁻¹)
      (Ioo (0 : ℝ) h) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) h)]
      (fun u => simplexNormalizer n u * (Real.sqrt (h - u))⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (simplexNormalizer_pos n hu.1).le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine ⟨(show Measurable (fun u => simplexNormalizer n u * (Real.sqrt (h - u))⁻¹)
    from by fun_prop).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  rw [lintegral_ofReal_simplexNormalizer_step n hh]
  exact ENNReal.ofReal_lt_top

lemma integral_simplexNormalizer_step (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ u in Ioo (0 : ℝ) h, simplexNormalizer n u * (Real.sqrt (h - u))⁻¹) =
      simplexNormalizer (n + 1) h := by
  rw [integral_eq_lintegral_of_nonneg_ae,
    lintegral_ofReal_simplexNormalizer_step n hh,
    ENNReal.toReal_ofReal (simplexNormalizer_pos (n + 1) hh).le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (simplexNormalizer_pos n hu.1).le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · exact (integrableOn_simplexNormalizer_step n hh).aestronglyMeasurable

end SqrtDiffusion.Simulation
