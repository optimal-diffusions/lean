import DiffusionLower.Ambiguity.TwoGaussiansBasic
import DiffusionLower.Ambiguity.JensenShannon
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Standard-normal halfspace probabilities and a quantitative central bound

The CDF integral/primitive argument adapts the completed declarations
`Phi_integral` and `Phi_primitive` (spelled with Greek Phi upstream) from
openai/math, OAI/Combinatorics/SparsestCut/GaussianCDF.lean, revision
1581d4cbdd69a0faf34b2089614fe2a814316a6a, Apache-2.0. See B2-GAUSSIAN-REUSE.md.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower.TwoGaussians

/-- The actual standard-normal cumulative distribution function. -/
noncomputable def normalCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem normalCDF_integral (x : ℝ) :
    normalCDF x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  rw [normalCDF, cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral _ (by norm_num)]
  exact ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))

theorem normalCDF_primitive (x : ℝ) :
    normalCDF x = normalCDF 0 + ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t := by
  rw [normalCDF_integral, normalCDF_integral]
  have h := intervalIntegral.integral_Iic_sub_Iic
    ((integrable_gaussianPDFReal 0 1).integrableOn (s := Iic 0))
    ((integrable_gaussianPDFReal 0 1).integrableOn (s := Iic x))
  linarith

theorem standardGaussian_Ici (x : ℝ) :
    (gaussianReal 0 1).real (Ici x) = 1 - normalCDF x := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have h : (gaussianReal 0 1).real (Ici x) = (gaussianReal 0 1).real (Ioi x) := by
    unfold Measure.real
    rw [measure_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1)).symm]
  rw [h, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [normalCDF, cdf_eq_real]

theorem standardGaussian_Ici_neg (x : ℝ) :
    (gaussianReal 0 1).real (Ici (-x)) = normalCDF x := by
  have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  have h := map_measureReal_apply (μ := gaussianReal 0 1)
    (show Measurable (fun x : ℝ => -x) by fun_prop) (s := Iic x) measurableSet_Iic
  rw [hmap] at h
  have hp : (fun x : ℝ => -x) ⁻¹' Iic x = Ici (-x) := by
    ext t
    simp only [mem_preimage, mem_Iic, mem_Ici]
    constructor <;> intro ht <;> linarith
  rw [hp] at h
  rw [normalCDF, cdf_eq_real]
  exact h.symm

@[simp] theorem normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have h := standardGaussian_Ici_neg 0
  rw [neg_zero, standardGaussian_Ici] at h
  linarith

theorem normalCDF_ge_half {x : ℝ} (hx : 0 ≤ x) : 1 / 2 ≤ normalCDF x := by
  rw [← normalCDF_zero]
  exact monotone_cdf (gaussianReal 0 1) hx

/-- The halfspace detecting the sign of the literal first coordinate. -/
def positiveHalfspace {d : ℕ} (hd : 0 < d) : Set (Euc d) :=
  {x | 0 ≤ x ⟨0, hd⟩}

theorem measurableSet_positiveHalfspace {d : ℕ} (hd : 0 < d) :
    MeasurableSet (positiveHalfspace hd) := by
  unfold positiveHalfspace
  exact measurableSet_le measurable_const (by fun_prop)

/-- The positive target's halfspace probability is the literal normal CDF. -/
theorem gaussian_shift_halfspace {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    (esc : ℝ) :
    (gaussian δ (shift d hd δ esc)).real (positiveHalfspace hd) = normalCDF esc := by
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  rw [gaussian, smoothed_dirac,
    map_measureReal_apply (by fun_prop) (measurableSet_positiveHalfspace hd)]
  have hp : (fun g : Euc d => shift d hd δ esc + Real.sqrt δ • g) ⁻¹'
      positiveHalfspace hd = (fun g : Euc d => g ⟨0, hd⟩) ⁻¹' Ici (-esc) := by
    ext g
    simp only [positiveHalfspace, mem_preimage, mem_ofPred_eq, shift, firstUnit,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
      mul_one, mem_Ici]
    constructor <;> intro h <;> nlinarith
  rw [hp, ← map_measureReal_apply (show Measurable (fun g : Euc d => g ⟨0, hd⟩) by fun_prop)
    measurableSet_Ici, Ambiguity.stdGaussian_map_coordinate, standardGaussian_Ici_neg]

theorem gaussian_neg_shift_halfspace {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    (esc : ℝ) :
    (gaussian δ (-shift d hd δ esc)).real (positiveHalfspace hd) =
      1 - normalCDF esc := by
  have hshift : -shift d hd δ esc = shift d hd δ (-esc) := by
    simp [shift, neg_smul]
  rw [hshift, gaussian_shift_halfspace hd hδ]
  rw [← standardGaussian_Ici_neg, neg_neg, standardGaussian_Ici]

theorem gaussian_midpoint_halfspace {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    (esc : ℝ) :
    (Ambiguity.halfMixture (gaussian δ (shift d hd δ esc))
      (gaussian δ (-shift d hd δ esc))).real (positiveHalfspace hd) = 1 / 2 := by
  rw [Ambiguity.halfMixture, measureReal_add_apply
    (by simp only [Measure.smul_apply, smul_eq_mul]; finiteness)
    (by simp only [Measure.smul_apply, smul_eq_mul]; finiteness),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    gaussian_shift_halfspace hd hδ, gaussian_neg_shift_halfspace hd hδ]
  norm_num
  ring

/-- An explicit strictly positive lower bound for the standard-normal density on `[0,1]`. -/
noncomputable def centralDensity : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 / 2)

theorem centralDensity_pos : 0 < centralDensity := by unfold centralDensity; positivity

theorem centralDensity_le_pdf {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    centralDensity ≤ gaussianPDFReal 0 1 x := by
  have he : Real.exp (-1 / 2) ≤ Real.exp (-(x ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg x, mul_self_le_mul_self hx.1 hx.2]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity)
  simpa only [centralDensity, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero] using h

theorem normalCDF_gap_lower {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    centralDensity * x ≤ normalCDF x - 1 / 2 := by
  have h := intervalIntegral.integral_mono_on hx.1
    (intervalIntegrable_const (c := centralDensity))
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable (a := 0) (b := x))
    (fun t ht => centralDensity_le_pdf ⟨ht.1, ht.2.trans hx.2⟩)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  rw [normalCDF_primitive, normalCDF_zero]
  linarith

end DiffusionLower.TwoGaussians
