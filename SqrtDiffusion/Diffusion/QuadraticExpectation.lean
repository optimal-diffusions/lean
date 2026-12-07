import SqrtDiffusion.Diffusion.IntervalEnergy
import SqrtDiffusion.Diffusion.BrownianQuadraticSum

/-! # Genuine scalar second-moment helpers for mesh expectations -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory
open scoped ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Convert a genuine L2 bound to its finite second-moment inequality. -/
theorem integral_sq_le_of_eLpNorm_two_le {f : Ω → ℝ} (hf : MemLp f 2 P)
    {M : ℝ} (hM : 0 ≤ M) (hb : eLpNorm f 2 P ≤ ENNReal.ofReal M) :
    (∫ ω, (f ω)^2 ∂P) ≤ M^2 := by
  have he : (eLpNorm f 2 P)^2 = ENNReal.ofReal (∫ ω, (f ω)^2 ∂P) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2:ℝ≥0)) (by norm_num) hf.aestronglyMeasurable
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Filter.Eventually.of_forall (fun ω => sq_nonneg (f ω)))]
    convert h using 1 <;> norm_num [ENNReal.rpow_two,ENNReal.ofReal_pow,ofReal_norm,Real.norm_eq_abs,sq_abs]
    apply lintegral_congr
    intro ω
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    simp [Real.norm_eq_abs]
  have hp := pow_le_pow_left₀ (show (0:ℝ≥0∞) ≤ eLpNorm f 2 P from bot_le) hb 2
  rw [he,← ENNReal.ofReal_pow hM] at hp
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp hp

/-- Real Cauchy–Schwarz with all actual integrability retained in the L2 inputs. -/
theorem integral_mul_le_sqrt_of_memLp_two {f g : Ω → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) :
    (∫ ω, f ω*g ω ∂P) ≤ Real.sqrt (∫ ω, (f ω)^2 ∂P)*Real.sqrt (∫ ω, (g ω)^2 ∂P) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow] using h

/-- An integrable nonnegative energy has a genuine L2 square root. -/
theorem memLp_sqrt_of_integrable_nonneg {A : Ω → ℝ} (hA : Integrable A P)
    (hA0 : ∀ ω, 0 ≤ A ω) : MemLp (fun ω => Real.sqrt (A ω)) 2 P := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable)).mpr
  simpa only [Real.sq_sqrt (hA0 _)] using hA

end SqrtDiffusion.Diffusion
