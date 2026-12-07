import SqrtDiffusion.Posterior.TiltConditioningTransport

/-! # Restricted-mass Holder bounds for genuine Bochner tail integrals -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω H E : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure H}

/-- A true joint Lp moment controls the actual restricted Bochner integral,
retaining the exceptional mass to the power `1-1/p`. -/
theorem restricted_integral_memLp_bound [CompleteSpace E] (A : Set Ω)
    (F : H × Ω → E) (hFmeas : Measurable F) (p : ℝ) (hp : 1 < p)
    (hsections : ∀ g, Integrable (fun ω => F (g, ω)) (μ.restrict A))
    (hF : MemLp F (ENNReal.ofReal p) (ν.prod (μ.restrict A))) :
    MemLp (fun g => ∫ ω in A, F (g, ω) ∂μ) (ENNReal.ofReal p) ν ∧
      eLpNorm (fun g => ∫ ω in A, F (g, ω) ∂μ) (ENNReal.ofReal p) ν ≤
        μ A ^ (1 - 1 / p) * eLpNorm F (ENNReal.ofReal p) (ν.prod (μ.restrict A)) := by
  have hp0 : 0 < p := by linarith
  have hpinv : 0 ≤ 1 / p := by positivity
  have hstrong : AEStronglyMeasurable (fun g => ∫ ω in A, F (g, ω) ∂μ) ν :=
    hFmeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hpoint (g : H) : ‖∫ ω in A, F (g, ω) ∂μ‖ₑ ≤
      (∫⁻ ω, ‖F (g, ω)‖ₑ ^ p ∂μ.restrict A) ^ (1 / p) * μ A ^ (1 - 1 / p) := by
    have h := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := μ.restrict A)
      (p := 1) (q := p) (by norm_num) hp.le (hsections g).aestronglyMeasurable
    simp only [eLpNorm'_eq_lintegral_enorm, one_div_one, ENNReal.rpow_one,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
    exact (enorm_integral_le_lintegral_enorm _).trans h
  have hpow (g : H) : ‖∫ ω in A, F (g, ω) ∂μ‖ₑ ^ p ≤
      μ A ^ (p - 1) * (∫⁻ ω, ‖F (g, ω)‖ₑ ^ p ∂μ.restrict A) := by
    have h := ENNReal.rpow_le_rpow (hpoint g) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / p) * p = 1 by field_simp, ENNReal.rpow_one,
      show (1 - 1 / p) * p = p - 1 by field_simp, mul_comm] at h
    exact h
  have hprod : (∫⁻ g, ∫⁻ ω, ‖F (g, ω)‖ₑ ^ p ∂μ.restrict A ∂ν) =
      ∫⁻ x, ‖F x‖ₑ ^ p ∂ν.prod (μ.restrict A) := by
    exact (lintegral_prod (fun x => ‖F x‖ₑ ^ p) (by fun_prop)).symm
  have htotal : (∫⁻ g, ‖∫ ω in A, F (g, ω) ∂μ‖ₑ ^ p ∂ν) ≤
      μ A ^ (p - 1) * ∫⁻ x, ‖F x‖ₑ ^ p ∂ν.prod (μ.restrict A) := by
    apply (lintegral_mono hpow).trans_eq
    rw [lintegral_const_mul' _ _ (by finiteness), hprod]
  have hbound : eLpNorm (fun g => ∫ ω in A, F (g, ω) ∂μ) (ENNReal.ofReal p) ν ≤
      μ A ^ (1 - 1 / p) * eLpNorm F (ENNReal.ofReal p) (ν.prod (μ.restrict A)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top hstrong,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    have h := ENNReal.rpow_le_rpow htotal hpinv
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpinv, ← ENNReal.rpow_mul,
      show (p - 1) * (1 / p) = 1 - 1 / p by field_simp] at h
    exact h
  refine ⟨hbound.trans_lt ?_, hbound⟩
  apply ENNReal.mul_lt_top
  · apply ENNReal.rpow_lt_top_of_nonneg
    · exact sub_nonneg.mpr ((div_le_one hp0).2 hp.le)
    · exact measure_ne_top μ A
  · exact hF.eLpNorm_lt_top

end SqrtDiffusion.Posterior
