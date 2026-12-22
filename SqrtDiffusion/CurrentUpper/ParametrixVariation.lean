import SqrtDiffusion.CurrentUpper.ParametrixDensity
import SqrtDiffusion.Probability.TotalVariationDensity
import SqrtDiffusion.Diffusion.QuadraticExpectation

/-! The sharp physical density error controls the actual event-supremum TV. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Cauchy--Schwarz under a probability reference, with genuine square integrability. -/
theorem probability_integral_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (G : Measure Ω) [IsProbabilityMeasure G] (v : Ω → ℝ)
    (hm : AEStronglyMeasurable v G) (hi : Integrable (fun y => (v y)^2) G) :
    (∫ y,|v y| ∂G)≤Real.sqrt (∫ y,(v y)^2 ∂G) := by
  have hv : MemLp v 2 G := (memLp_two_iff_integrable_sq hm).2 hi
  have h := Diffusion.integral_mul_le_sqrt_of_memLp_two hv.norm
    (memLp_const (1:ℝ) : MemLp (fun _ : Ω => (1:ℝ)) 2 G)
    (fun _ => norm_nonneg _) (fun _ => zero_le_one)
  simpa only [Real.norm_eq_abs,mul_one,sq_abs,one_pow,integral_const,probReal_univ,
    smul_eq_mul,one_mul,Real.sqrt_one] using h

/-- An actual common density representation gives TV at most half the L2 error.
Nonnegativity is only needed almost everywhere, as for genuine law densities. -/
theorem totalVariation_of_square_error {Ω : Type*} [MeasurableSpace Ω]
    (G P Q : Measure Ω) [IsProbabilityMeasure G] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F K : Ω → ℝ) (hFm : Measurable F) (hKm : Measurable K)
    (hFn : ∀ᵐ y ∂G,0≤F y) (hKn : ∀ᵐ y ∂G,0≤K y)
    (hP : P=G.withDensity (fun y => ENNReal.ofReal (F y)))
    (hQ : Q=G.withDensity (fun y => ENNReal.ofReal (K y)))
    (hi : Integrable (fun y => (F y-K y)^2) G) :
    totalVariationDistance P Q≤Real.sqrt (∫ y,(F y-K y)^2 ∂G)/2 := by
  have hPG : P≪G := by rw [hP]; exact withDensity_absolutelyContinuous _ _
  have hQG : Q≪G := by rw [hQ]; exact withDensity_absolutelyContinuous _ _
  have hPF : P.rnDeriv G=ᵐ[G] fun y => ENNReal.ofReal (F y) := by
    rw [hP]; exact Measure.rnDeriv_withDensity G hFm.ennreal_ofReal
  have hQK : Q.rnDeriv G=ᵐ[G] fun y => ENNReal.ofReal (K y) := by
    rw [hQ]; exact Measure.rnDeriv_withDensity G hKm.ennreal_ofReal
  rw [totalVariationDistance_eq_integral_abs P Q G hPG hQG]
  have he : (fun y => |(P.rnDeriv G y).toReal-(Q.rnDeriv G y).toReal|)=ᵐ[G]
      (fun y => |F y-K y|) := by
    filter_upwards [hPF,hQK,hFn,hKn] with y hpf hqk hfn hkn
    rw [hpf,hqk,ENNReal.toReal_ofReal hfn,ENNReal.toReal_ofReal hkn]
  rw [integral_congr_ae he]
  exact div_le_div_of_nonneg_right
    (probability_integral_abs_le_sqrt G _ (hFm.sub hKm).aestronglyMeasurable hi) (by norm_num)

end SqrtDiffusion.CurrentUpper
