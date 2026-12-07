import SqrtDiffusion.Simulation.GammaBeta
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Group.Integral

/-!
# Gamma variables from actual Gaussian squares

The scalar square pushforward is proved by density and a one-dimensional
change of variables. Independent Gaussian pairs then use the proved gamma
sum law. These are distribution identities, without a square-law premise.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SqrtDiffusion.Simulation

private theorem lintegral_even (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (he : ∀ x, f (-x) = f x) :
    (∫⁻ x, f x) = ∫⁻ x in Ioi (0 : ℝ), 2 * f x := by
  have hn : (∫⁻ x in Iio (0 : ℝ), f x) = ∫⁻ x in Ioi (0 : ℝ), f x := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Iio (0 : ℝ)) measurableSet_Iio hf
    have hp : (Neg.neg : ℝ → ℝ) ⁻¹' Iio 0 = Ioi 0 := by
      ext x
      simp
    simpa only [hp, he] using h.symm
  rw [← lintegral_add_compl f (A := Ioi (0 : ℝ)) measurableSet_Ioi, compl_Ioi,
    ← restrict_Iio_eq_restrict_Iic, hn, ← lintegral_add_left hf f]
  congr 1
  funext x
  exact (two_mul (f x)).symm

private theorem gaussian_half_density (x : ℝ) :
    gaussianPDF 0 (1 / 2) x = ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(x^2))) := by
  change ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ *
    Real.exp (-(x - 0)^2 / (2 * (1 / 2)))) = _
  rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]
  norm_num

private theorem gaussian_half_gamma_square {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (2*x) * gammaPDF (1 / 2) 1 (x^2) = 2 * gaussianPDF 0 (1 / 2) x := by
  have h := gamma_square_density (d := 1) (by decide) hx
  norm_num only [Nat.cast_one, Nat.sub_self, pow_zero, ENNReal.ofReal_one, mul_one] at h
  rw [h, Real.Gamma_one_half_eq, gaussian_half_density,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- Squaring a centered Gaussian of variance one-half gives gamma shape one-half, rate one. -/
theorem gaussian_half_square_law :
    (gaussianReal 0 (1 / 2)).map (fun z : ℝ => z^2) = gammaMeasure (1 / 2) 1 := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hfs : Measurable (fun z : ℝ => f (z^2)) := hf.comp (by fun_prop)
  rw [lintegral_map hf (by fun_prop), gaussianReal_of_var_ne_zero _ (by norm_num),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hfs,
    lintegral_gamma_eq hf, lintegral_square]
  rw [lintegral_even _ ((measurable_gaussianPDF _ _).mul hfs) (by
    intro x
    change gaussianPDF 0 (1 / 2) (-x) * f ((-x)^2) =
      gaussianPDF 0 (1 / 2) x * f (x^2)
    rw [gaussian_half_density, gaussian_half_density]
    simp)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [← mul_assoc, gaussian_half_gamma_square hx, mul_assoc]
  rfl

/-- A standard normal square divided by two has the actual gamma shape-one-half law. -/
theorem gaussian_square_half_law :
    (gaussianReal 0 1).map (fun z : ℝ => z^2 / 2) = gammaMeasure (1 / 2) 1 := by
  have hv : (1 : ℝ≥0) / ⟨(Real.sqrt 2)^2, sq_nonneg _⟩ = 1 / 2 := by
    apply Subtype.ext
    change (1 : ℝ) / (Real.sqrt 2)^2 = 1 / 2
    norm_num [Real.sq_sqrt]
  have hm : (gaussianReal 0 1).map (fun z : ℝ => z / Real.sqrt 2) =
      gaussianReal 0 (1 / 2) := by
    rw [gaussianReal_map_div_const, zero_div]
    exact congrArg (gaussianReal 0) hv
  rw [← gaussian_half_square_law, ← hm, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [div_pow, Real.sq_sqrt]

/-- Two independent standard normal squares divided by two give gamma shape one, rate one. -/
theorem gaussian_pair_square_half_law :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun z : ℝ × ℝ => (z.1^2 + z.2^2) / 2) = gammaMeasure 1 1 := by
  have hs : MeasurePreserving (fun z : ℝ => z^2 / 2) (gaussianReal 0 1)
      (gammaMeasure (1 / 2) 1) := ⟨by fun_prop, gaussian_square_half_law⟩
  have hj := hs.prod hs
  have h := (gamma_sum_preserving (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)).comp hj
  convert h.map_eq using 1
  · congr 1
    funext z
    change (z.1^2 + z.2^2) / 2 = z.1^2 / 2 + z.2^2 / 2
    ring
  · norm_num

end SqrtDiffusion.Simulation
