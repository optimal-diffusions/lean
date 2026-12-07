/-
Parts adapted from the Samplinglib contributors’ ClippedRenyiComparison.lean.
Apache License, Version 2.0. Licensed source and attribution:
https://github.com/DakeBU/Automization-Sampling-Optimisation-Geometry-Lib/blob/8a63c7ea9f9e3fa90106c8521b8f0e31ede95ffe/AutoSamplingTheory/ExampleCases/SmoothedPicardHMC/ClippedRenyiComparison.lean
Exact upstream Git blob: 67966a2522bc444442ce64379495c0e488c68884.
Historical port source: c1dfb53b3d403d67a6c5fd9acbf236ddd4603487 (identical upstream blob).
See companions/lower-20261204/third-party/Samplinglib/ for the license and notices.
Port changes: namespace, imports, visibility, and the pinned Mathlib measurability API.
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace DiffusionLower.Backup.ClippingPower

variable {X : Type*} [MeasurableSpace X]

private theorem exponential_domination (mu : Measure X) (D : X → ℝ)
    (hD : Measurable D) (c : ℝ)
    (hI : Integrable (fun x => Real.exp (c * |D x|)) mu)
    (a : ℝ) (ha : |a| ≤ c) :
    Integrable (fun x => Real.exp (a * D x)) mu := by
  refine hI.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    a * D x ≤ |a * D x| := le_abs_self _
    _ = |a| * |D x| := abs_mul _ _
    _ ≤ c * |D x| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)

private theorem power_mean_exponential (mu : Measure X) [IsProbabilityMeasure mu]
    (D : X → ℝ) (s : ℝ) (hs : 1 ≤ s)
    (hI : Integrable (fun x => Real.exp (D x)) mu)
    (hIs : Integrable (fun x => Real.exp (s * D x)) mu) :
    (∫ x, Real.exp (D x) ∂mu) ^ s ≤ ∫ x, Real.exp (s * D x) ∂mu := by
  have hPow : Integrable ((fun y : ℝ => y ^ s) ∘ (fun x => Real.exp (D x))) mu := by
    simpa only [Function.comp_def, ← Real.exp_mul, mul_comm] using hIs
  have hj := (convexOn_rpow hs).map_integral_le
    (Real.continuous_rpow_const (by linarith : 0 ≤ s)).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall fun x => (Real.exp_pos (D x)).le) hI hPow
  simpa only [← Real.exp_mul, mul_comm] using hj

private theorem integrable_of_exponential_abs (mu : Measure X) (D : X → ℝ)
    (hD : Measurable D) (c : ℝ) (hc : 1 ≤ c)
    (hI : Integrable (fun x => Real.exp (c * |D x|)) mu) : Integrable D mu := by
  refine hI.mono' hD.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  calc
    |D x| ≤ |D x| + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ Real.exp |D x| := Real.add_one_le_exp _
    _ ≤ Real.exp (c * |D x|) := Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (D x)])

private theorem exponential_mean (mu : Measure X) [IsProbabilityMeasure mu]
    (D : X → ℝ) (hD : Integrable D mu)
    (hI : Integrable (fun x => Real.exp (D x)) mu) :
    Real.exp (∫ x, D x ∂mu) ≤ ∫ x, Real.exp (D x) ∂mu := by
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hD hI

private theorem inverse_normalizer_power (mu : Measure X) [IsProbabilityMeasure mu]
    (D : X → ℝ) (hD : Integrable D mu)
    (hI : Integrable (fun x => Real.exp (D x)) mu)
    (s : ℝ) (hs : 0 ≤ s)
    (hIs : Integrable (fun x => Real.exp (-s * D x)) mu) :
    (∫ x, Real.exp (D x) ∂mu) ^ (-s) ≤ ∫ x, Real.exp (-s * D x) ∂mu := by
  have hj := exponential_mean mu D hD hI
  have hr := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hj (neg_nonpos.mpr hs)
  have hn := exponential_mean mu (fun x => -s * D x) (hD.const_mul (-s)) hIs
  rw [integral_const_mul] at hn
  calc
    (∫ x, Real.exp (D x) ∂mu) ^ (-s) ≤ (Real.exp (∫ x, D x ∂mu)) ^ (-s) := hr
    _ = Real.exp (-s * ∫ x, D x ∂mu) := by rw [← Real.exp_mul, mul_comm]
    _ ≤ ∫ x, Real.exp (-s * D x) ∂mu := hn

private theorem integral_exp_le_abs (mu : Measure X) (D : X → ℝ) (a c : ℝ)
    (ha : |a| ≤ c) (hI : Integrable (fun x => Real.exp (a * D x)) mu)
    (hJ : Integrable (fun x => Real.exp (c * |D x|)) mu) :
    ∫ x, Real.exp (a * D x) ∂mu ≤ ∫ x, Real.exp (c * |D x|) ∂mu := by
  apply integral_mono hI hJ
  intro x
  apply Real.exp_le_exp.mpr
  calc
    a * D x ≤ |a * D x| := le_abs_self _
    _ = |a| * |D x| := abs_mul _ _
    _ ≤ c * |D x| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)

private theorem exponential_mean_square (mu : Measure X) [IsProbabilityMeasure mu]
    (D : X → ℝ) (hI : Integrable (fun x => Real.exp (D x)) mu)
    (hJ : Integrable (fun x => Real.exp (2 * D x)) mu) :
    (∫ x, Real.exp (D x) ∂mu) ^ 2 ≤ ∫ x, Real.exp (2 * D x) ∂mu := by
  simpa only [Real.rpow_two] using power_mean_exponential mu D 2 (by norm_num) hI hJ

private theorem normalized_moments (mu : Measure X) [IsProbabilityMeasure mu]
    (D : X → ℝ) (hD : Measurable D) (ell : ℝ) (hell : 2 ≤ ell)
    (hH : Integrable (fun x => Real.exp (2 * ell * |D x|)) mu) :
    (∫ x, Real.exp (D x) ∂mu) ^ (ell - 1) *
      (∫ x, Real.exp (-(ell - 1) * D x) ∂mu) ≤
        ∫ x, Real.exp (2 * ell * |D x|) ∂mu ∧
    (∫ x, Real.exp (D x) ∂mu) ^ (-ell) *
      (∫ x, Real.exp (ell * D x) ∂mu) ≤
        ∫ x, Real.exp (2 * ell * |D x|) ∂mu := by
  have hi (a : ℝ) (ha : |a| ≤ 2 * ell) :
      Integrable (fun x => Real.exp (a * D x)) mu :=
    exponential_domination mu D hD (2 * ell) hH a ha
  have hj (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * ell) :
      Integrable (fun x => Real.exp (a * |D x|)) mu := by
    apply exponential_domination mu (fun x => |D x|) (by simpa only [Real.norm_eq_abs] using hD.norm) (2 * ell)
      (by simpa only [abs_abs] using hH) a
    simpa only [abs_of_nonneg ha0] using ha
  have hI : Integrable (fun x => Real.exp (D x)) mu := by
    simpa using hi 1 (by norm_num; linarith)
  have hDi := integrable_of_exponential_abs mu D hD (2 * ell) (by linarith) hH
  have hsq (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ ell) :
      (∫ x, Real.exp (a * |D x|) ∂mu) ^ 2 ≤
        ∫ x, Real.exp (2 * ell * |D x|) ∂mu := by
    have hJa := hj a ha0 (by linarith)
    have hJ2a := hj (2 * a) (by linarith) (by linarith)
    have hb := exponential_mean_square mu (fun x => a * |D x|) hJa
      (by simpa only [mul_assoc] using hJ2a)
    refine hb.trans (integral_mono (by simpa only [mul_assoc] using hJ2a) hH ?_)
    intro x
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg (D x)]
  have hpos (a : ℝ) : 0 ≤ ∫ x, Real.exp (a * D x) ∂mu := integral_nonneg fun _ => (Real.exp_pos _).le
  have hpabs (a : ℝ) : 0 ≤ ∫ x, Real.exp (a * |D x|) ∂mu := integral_nonneg fun _ => (Real.exp_pos _).le
  constructor
  · have ha : 1 ≤ ell - 1 := by linarith
    have hIa := hi (ell - 1) (by rw [abs_of_nonneg (by linarith : 0 ≤ ell - 1)]; linarith)
    have hIna := hi (-(ell - 1)) (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ ell - 1)]; linarith)
    have hJa := hj (ell - 1) (by linarith) (by linarith)
    have hz := (power_mean_exponential mu D (ell - 1) ha hI hIa).trans
      (integral_exp_le_abs mu D (ell - 1) (ell - 1) (by rw [abs_of_nonneg (by linarith)]) hIa hJa)
    have hn := integral_exp_le_abs mu D (-(ell - 1)) (ell - 1)
      (by rw [abs_neg, abs_of_nonneg (by linarith)]) hIna hJa
    calc
      _ ≤ (∫ x, Real.exp ((ell - 1) * |D x|) ∂mu) *
          (∫ x, Real.exp ((ell - 1) * |D x|) ∂mu) := mul_le_mul hz hn (hpos _) (hpabs _)
      _ = (∫ x, Real.exp ((ell - 1) * |D x|) ∂mu) ^ 2 := by ring
      _ ≤ _ := hsq (ell - 1) (by linarith) (by linarith)
  · have hIe := hi ell (by rw [abs_of_nonneg (by linarith : 0 ≤ ell)]; linarith)
    have hIne := hi (-ell) (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ ell)]; linarith)
    have hJe := hj ell (by linarith) (by linarith)
    have hz := (inverse_normalizer_power mu D hDi hI ell (by linarith) hIne).trans
      (integral_exp_le_abs mu D (-ell) ell (by rw [abs_neg, abs_of_nonneg (by linarith)]) hIne hJe)
    have hn := integral_exp_le_abs mu D ell ell (by rw [abs_of_nonneg (by linarith)]) hIe hJe
    calc
      _ ≤ (∫ x, Real.exp (ell * |D x|) ∂mu) *
          (∫ x, Real.exp (ell * |D x|) ∂mu) := mul_le_mul hz hn (hpos _) (hpabs _)
      _ = (∫ x, Real.exp (ell * |D x|) ∂mu) ^ 2 := by ring
      _ ≤ _ := hsq ell (by linarith) le_rfl

private theorem tilt_density_pair (mu : Measure X) [IsProbabilityMeasure mu]
    (D : X → ℝ) (hD : Measurable D)
    (hI : Integrable (fun x => Real.exp (D x)) mu) :
    ((fun x => ((mu.tilted D).rnDeriv mu x).toReal) =ᵐ[mu]
      fun x => Real.exp (D x) / ∫ y, Real.exp (D y) ∂mu) ∧
    ((fun x => (mu.rnDeriv (mu.tilted D) x).toReal) =ᵐ[mu.tilted D]
      fun x => Real.exp (-D x) * ∫ y, Real.exp (D y) ∂mu) := by
  constructor
  · filter_upwards [toReal_rnDeriv_tilted_left mu hD.aemeasurable,
      Measure.rnDeriv_self mu] with x hx hself
    simpa only [hself, ENNReal.toReal_one, mul_one] using hx
  · apply (tilted_absolutelyContinuous mu D).ae_eq
    filter_upwards [toReal_rnDeriv_tilted_right mu mu hI,
      Measure.rnDeriv_self mu] with x hx hself
    simpa only [hself, ENNReal.toReal_one, mul_one] using hx

private theorem forward_density_power (mu : Measure X) [IsProbabilityMeasure mu]
    (D : X → ℝ) (hD : Measurable D)
    (hI : Integrable (fun x => Real.exp (D x)) mu)
    (s : ℝ) (hIs : Integrable (fun x => Real.exp (s * D x)) mu) :
    Integrable (fun x => ((mu.tilted D).rnDeriv mu x).toReal ^ s) mu ∧
    (∫ x, ((mu.tilted D).rnDeriv mu x).toReal ^ s ∂mu) =
      (∫ x, Real.exp (D x) ∂mu) ^ (-s) * ∫ x, Real.exp (s * D x) ∂mu := by
  have hZ := integral_exp_pos hI
  have heq : (fun x => ((mu.tilted D).rnDeriv mu x).toReal ^ s) =ᵐ[mu]
      fun x => Real.exp (s * D x) * (∫ y, Real.exp (D y) ∂mu) ^ (-s) := by
    filter_upwards [(tilt_density_pair mu D hD hI).1] with x hx
    rw [hx, Real.div_rpow (Real.exp_pos _).le hZ.le, ← Real.exp_mul,
      mul_comm (D x) s, div_eq_mul_inv, ← Real.rpow_neg hZ.le s]
  refine ⟨(hIs.mul_const _).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_mul_const, mul_comm]

private theorem reverse_density_power (mu : Measure X) [IsProbabilityMeasure mu]
    (D : X → ℝ) (hD : Measurable D)
    (hI : Integrable (fun x => Real.exp (D x)) mu)
    (s : ℝ) (hIs : Integrable (fun x => Real.exp (-(s - 1) * D x)) mu) :
    Integrable (fun x => (mu.rnDeriv (mu.tilted D) x).toReal ^ s) (mu.tilted D) ∧
    (∫ x, (mu.rnDeriv (mu.tilted D) x).toReal ^ s ∂(mu.tilted D)) =
      (∫ x, Real.exp (D x) ∂mu) ^ (s - 1) *
        ∫ x, Real.exp (-(s - 1) * D x) ∂mu := by
  have hZ := integral_exp_pos hI
  have hexp (x : X) : Real.exp (D x) * Real.exp (-s * D x) =
      Real.exp (-(s - 1) * D x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hJ : Integrable (fun x => Real.exp (-s * D x)) (mu.tilted D) := by
    apply (integrable_tilted_iff hI _).mpr
    simpa only [smul_eq_mul, hexp] using hIs
  have heq : (fun x => (mu.rnDeriv (mu.tilted D) x).toReal ^ s) =ᵐ[mu.tilted D]
      fun x => Real.exp (-s * D x) * (∫ y, Real.exp (D y) ∂mu) ^ s := by
    filter_upwards [(tilt_density_pair mu D hD hI).2] with x hx
    rw [hx, Real.mul_rpow (Real.exp_pos _).le hZ.le, ← Real.exp_mul]
    congr 2
    ring
  have hmean : (∫ x, Real.exp (-s * D x) ∂(mu.tilted D)) =
      (∫ x, Real.exp (-(s - 1) * D x) ∂mu) / ∫ x, Real.exp (D x) ∂mu := by
    rw [integral_exp_tilted]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    dsimp
    congr 1
    ring
  refine ⟨(hJ.mul_const _).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_mul_const, hmean, Real.rpow_sub hZ,
    Real.rpow_one]
  ring

private theorem rn_power_lintegral (mu nu : Measure X) [SigmaFinite mu]
    (s : ℝ) (hs : 0 ≤ s)
    (hI : Integrable (fun x => (mu.rnDeriv nu x).toReal ^ s) nu) :
    ENNReal.ofReal (∫ x, (mu.rnDeriv nu x).toReal ^ s ∂nu) =
      ∫⁻ x, (mu.rnDeriv nu x) ^ s ∂nu := by
  rw [ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_ne_top mu nu] with x hx
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs, ENNReal.ofReal_toReal hx]

theorem tilt_power_bounds (mu : Measure X) [IsProbabilityMeasure mu]
    (D : X → ℝ) (hD : Measurable D) (ell : ℝ) (hell : 2 ≤ ell)
    (hJ : Integrable (fun x => Real.exp (2 * ell * |D x|) - 1) mu) :
    IsProbabilityMeasure (mu.tilted D) ∧ mu.tilted D ≪ mu ∧ mu ≪ mu.tilted D ∧
    Integrable (fun x => ((mu.tilted D).rnDeriv mu x).toReal ^ ell) mu ∧
    Integrable (fun x => (mu.rnDeriv (mu.tilted D) x).toReal ^ ell) (mu.tilted D) ∧
    (∫ x, ((mu.tilted D).rnDeriv mu x).toReal ^ ell ∂mu) - 1 ≤
      ∫ x, Real.exp (2 * ell * |D x|) - 1 ∂mu ∧
    (∫ x, (mu.rnDeriv (mu.tilted D) x).toReal ^ ell ∂(mu.tilted D)) - 1 ≤
      ∫ x, Real.exp (2 * ell * |D x|) - 1 ∂mu ∧
    (∫⁻ x, ((mu.tilted D).rnDeriv mu x) ^ ell ∂mu) ≤
      ENNReal.ofReal (1 + ∫ x, Real.exp (2 * ell * |D x|) - 1 ∂mu) ∧
    (∫⁻ x, (mu.rnDeriv (mu.tilted D) x) ^ ell ∂(mu.tilted D)) ≤
      ENNReal.ofReal (1 + ∫ x, Real.exp (2 * ell * |D x|) - 1 ∂mu) := by
  have hH : Integrable (fun x => Real.exp (2 * ell * |D x|)) mu := by
    convert! hJ.add (integrable_const 1) using 1
    funext x
    simp only [Pi.add_apply]
    ring
  have hi (a : ℝ) (ha : |a| ≤ 2 * ell) :
      Integrable (fun x => Real.exp (a * D x)) mu :=
    exponential_domination mu D hD (2 * ell) hH a ha
  have hI : Integrable (fun x => Real.exp (D x)) mu := by
    simpa using hi 1 (by norm_num; linarith)
  have hIe := hi ell (by rw [abs_of_nonneg (by linarith : 0 ≤ ell)]; linarith)
  have hIna := hi (-(ell - 1)) (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ ell - 1)]; linarith)
  have hf := forward_density_power mu D hD hI ell hIe
  have hr := reverse_density_power mu D hD hI ell hIna
  have hm := normalized_moments mu D hD ell hell hH
  have hsub : (∫ x, Real.exp (2 * ell * |D x|) - 1 ∂mu) =
      (∫ x, Real.exp (2 * ell * |D x|) ∂mu) - 1 := by
    rw [integral_sub hH (integrable_const 1)]
    simp
  have hfb : (∫ x, ((mu.tilted D).rnDeriv mu x).toReal ^ ell ∂mu) - 1 ≤
      ∫ x, Real.exp (2 * ell * |D x|) - 1 ∂mu := by
    rw [hf.2, hsub]
    exact sub_le_sub_right hm.2 1
  have hrb : (∫ x, (mu.rnDeriv (mu.tilted D) x).toReal ^ ell ∂(mu.tilted D)) - 1 ≤
      ∫ x, Real.exp (2 * ell * |D x|) - 1 ∂mu := by
    rw [hr.2, hsub]
    exact sub_le_sub_right hm.1 1
  have := isProbabilityMeasure_tilted hI
  refine ⟨inferInstance, tilted_absolutelyContinuous mu D, absolutelyContinuous_tilted hI,
    hf.1, hr.1, hfb, hrb, ?_, ?_⟩
  · rw [← rn_power_lintegral (mu.tilted D) mu ell (by linarith) hf.1]
    apply ENNReal.ofReal_le_ofReal
    linarith
  · rw [← rn_power_lintegral mu (mu.tilted D) ell (by linarith) hr.1]
    apply ENNReal.ofReal_le_ofReal
    linarith

end DiffusionLower.Backup.ClippingPower
