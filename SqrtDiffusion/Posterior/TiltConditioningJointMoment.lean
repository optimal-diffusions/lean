import SqrtDiffusion.Posterior.TiltConditioningGaussianTail

/-! # Actual joint Lp membership from genuine scalar Gaussian sections -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Posterior
variable {H Ω E : Type*} [MeasurableSpace H] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {ν : Measure H} {μ : Measure Ω} [SFinite ν] [SFinite μ]

omit [NormedSpace ℝ E] in
/-- This Fubini consumer preserves actual norm-p integrability, rather than
inferring it from a bound on a totalized integral. -/
theorem joint_memLp_bound_of_gaussian_sections (F : H × Ω → E) (hF : Measurable F)
    (p C : ℝ) (hp : 0 < p) (hC : 0 ≤ C) (L : Ω → ℝ) (hiL : Integrable L μ)
    (hsections : ∀ ω, Integrable (fun g => ‖F (g, ω)‖ ^ p) ν)
    (hmoment : ∀ ω, (∫ g, ‖F (g, ω)‖ ^ p ∂ν) ≤ L ω)
    (hbound : ∫ ω, L ω ∂μ ≤ C ^ p) :
    MemLp F (ENNReal.ofReal p) (ν.prod μ) ∧ eLpNorm F (ENNReal.ofReal p) (ν.prod μ) ≤ ENNReal.ofReal C := by
  have hmNorm : Measurable (fun z => ‖F z‖ ^ p) := hF.norm.pow_const p
  have hmInt : Measurable (fun ω => ∫ g, ‖F (g, ω)‖ ^ p ∂ν) :=
    hmNorm.stronglyMeasurable.integral_prod_left'.measurable
  have hiInt : Integrable (fun ω => ∫ g, ‖F (g, ω)‖ ^ p ∂ν) μ := hiL.mono' hmInt.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p)]
      exact hmoment ω)
  have hiJoint : Integrable (fun z => ‖F z‖ ^ p) (ν.prod μ) := by
    apply (integrable_prod_iff' hmNorm.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall hsections, ?_⟩
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using hiInt
  have hm : MemLp F (ENNReal.ofReal p) (ν.prod μ) := by
    apply (integrable_norm_rpow_iff hF.aestronglyMeasurable (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp.le] using hiJoint
  refine ⟨hm, ?_⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le]
  apply ENNReal.ofReal_le_ofReal
  have hb : (∫ z, ‖F z‖ ^ p ∂ν.prod μ) ≤ C ^ p := by
    rw [integral_prod_symm (fun z => ‖F z‖ ^ p) hiJoint]
    exact (integral_mono hiInt hiL hmoment).trans hbound
  have h := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) hb (by positivity : 0 ≤ p⁻¹)
  simpa only [Real.rpow_rpow_inv hC hp.ne'] using h

end SqrtDiffusion.Posterior
