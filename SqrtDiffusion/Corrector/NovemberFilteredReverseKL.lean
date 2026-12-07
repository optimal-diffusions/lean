import SqrtDiffusion.Diffusion.FilteredEndpointTiltedMeasure
import SqrtDiffusion.Probability.RareMixture
import SqrtDiffusion.Probability.HellingerLikelihood
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Reverse KL of the actual bounded Girsanov tilt on an arbitrary
filtered space. Arbitrary-parameter exponential normalization supplies
the original Itô integral's zero mean directly by Jensen. -/

open MeasureTheory ProbabilityTheory InformationTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November

theorem integral_eq_zero_of_exp_quadratic_normalization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (I V : Ω → ℝ) (hI : Integrable I P) (hV : Integrable V P) (hV0 : ∀ w, 0 ≤ V w)
    (hn : ∀ k : ℝ, Integrable (fun w => Real.exp (k*I w-k^2/2*V w)) P ∧
      (∫ w, Real.exp (k*I w-k^2/2*V w) ∂P) = 1) :
    (∫ w, I w ∂P) = 0 := by
  let m := ∫ w, I w ∂P
  let q := ∫ w, V w ∂P
  have hq : 0 ≤ q := integral_nonneg hV0
  have hj (k : ℝ) : k*m-k^2/2*q ≤ 0 := by
    let f := fun w => k*I w-k^2/2*V w
    have hf : Integrable f P := (hI.const_mul k).sub (hV.const_mul (k^2/2))
    have he := convexOn_exp.map_integral_le (f := f) Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall (fun _ => mem_univ _)) hf (hn k).1
    rw [(hn k).2, ← Real.exp_zero] at he
    have hb := Real.exp_le_exp.mp he
    have hint : (∫ w, f w ∂P) = k*m-k^2/2*q := by
      dsimp [f,m,q]
      rw [integral_sub (hI.const_mul _) (hV.const_mul _),integral_const_mul,integral_const_mul]
    rwa [hint] at hb
  by_contra hm
  have hden : 0 < 1+q := by linarith
  have ht := hj (m/(1+q))
  have hh : (m/(1+q))*m-(m/(1+q))^2/2*q = (m^2*(q+2))/(2*(1+q)^2) := by
    field_simp [hden.ne']
    ring
  rw [hh] at ht
  have hpos : 0 < (m^2*(q+2))/(2*(1+q)^2) := by
    exact div_pos (mul_pos (sq_pos_of_ne_zero hm) (by linarith)) (by positivity)
  exact (not_lt_of_ge ht) hpos

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {P : Measure Ω} {B : Ω → VectorPath a b ι}

theorem filteredTilt_reverse_kl
    (hB : IsFilteredBrownianPath hab F P B)
    (Θ : Icc a b → Ω → EuclideanSpace ℝ ι) (hΘ : IsProgressive F Θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖Θ t ω‖ ≤ K) (k : ℝ) :
    Integrable (llr P (filteredEndpointTiltedMeasure hB Θ hΘ hK hb k)) P ∧
    klDiv P (filteredEndpointTiltedMeasure hB Θ hΘ hK hb k) =
      ENNReal.ofReal (k^2/2 *
        ∫ w, filteredFieldEnergy (a := a) (b := b) (intervalZero Θ) w ∂P) := by
  let : IsProbabilityMeasure P := hB.probability
  let T := filteredEndpointTiltedMeasure hB Θ hΘ hK hb k
  let : IsProbabilityMeasure T := isProbabilityMeasure_filteredEndpointTiltedMeasure hB Θ hΘ hK hb k
  let I := filteredEndpointIto (F := F) (hab := hab) (Q := P) (theta := Θ)
    (htheta := hΘ) (hK := hK) (hbound := hb) hB
  let V := filteredFieldEnergy (a := a) (b := b) (intervalZero Θ)
  let Z := filteredEndpointExponential hB Θ hΘ hK hb k
  have hPT : P ≪ T := (filteredEndpointTiltedMeasure_equivalent hB Θ hΘ hK hb k).2
  have hZ : Integrable Z P := (filteredEndpointExponential_normalization hB Θ hΘ hK hb k).1
  have hI : Integrable (fun w => I w) P := (Lp.memLp I).integrable (by norm_num)
  have hvB : ∀ t ∈ Icc a b, ∀ w, ‖intervalZero Θ t w‖ ≤ K := by
    intro t ht w
    simpa [intervalZero,ht] using hb ⟨t,ht⟩ w
  have hV : Integrable V P :=
    integrable_filteredFieldEnergy hab P (intervalZero Θ)
      (measurable_intervalZero Θ (measurable_process F hab Θ hΘ)) K hK hvB
  have hmean : (∫ w, I w ∂P) = 0 :=
    integral_eq_zero_of_exp_quadratic_normalization P (fun w => I w) V hI hV
      (fun w => integral_nonneg (fun _ => sq_nonneg _))
      (fun a => let h := filteredEndpointExponential_normalization hB Θ hΘ hK hb a
        ⟨h.1,h.2.1⟩)
  have hRN : (fun w => T.rnDeriv P w) =ᵐ[P] fun w => ENNReal.ofReal (Z w) :=
    Measure.rnDeriv_withDensity₀ P hZ.aemeasurable.ennreal_ofReal
  have hllr : llr P T =ᵐ[P] fun w => -(k*I w-k^2/2*V w) := by
    filter_upwards [SqrtDiffusion.Probability.llr_eq_neg_log_rnDeriv P T hPT, hRN] with w hw hD
    rw [hw,hD,ENNReal.toReal_ofReal (show 0 ≤ Z w from (Real.exp_pos _).le)]
    exact congrArg Neg.neg (Real.log_exp _)
  have hIntegrable : Integrable (llr P T) P :=
    (((hI.const_mul k).sub (hV.const_mul (k^2/2))).neg).congr hllr.symm
  refine ⟨hIntegrable,?_⟩
  change klDiv P T = ENNReal.ofReal (k^2/2 * ∫ w, V w ∂P)
  rw [klDiv_of_ac_of_integrable hPT hIntegrable, integral_congr_ae hllr,
    integral_neg, integral_sub (hI.const_mul k) (hV.const_mul (k^2/2)),
    integral_const_mul, integral_const_mul]
  simp [hmean]

/-- Squared Hellinger of the actual terminal tilt is bounded by half
its normalized drift energy under the original law. This is the
Hellinger estimate needed for the stopped-reversion comparison. -/
theorem filteredTilt_reverse_hellinger
    (hB : IsFilteredBrownianPath hab F P B)
    (Θ : Icc a b → Ω → EuclideanSpace ℝ ι) (hΘ : IsProgressive F Θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖Θ t ω‖ ≤ K) (k : ℝ) :
    let _ : IsProbabilityMeasure P := hB.probability
    let _ : IsProbabilityMeasure (filteredEndpointTiltedMeasure hB Θ hΘ hK hb k) :=
      isProbabilityMeasure_filteredEndpointTiltedMeasure hB Θ hΘ hK hb k
    SqrtDiffusion.squaredHellinger P (filteredEndpointTiltedMeasure hB Θ hΘ hK hb k) ≤
      k^2/2 * (∫ w, filteredFieldEnergy (a := a) (b := b) (intervalZero Θ) w ∂P) := by
  let : IsProbabilityMeasure P := hB.probability
  let T := filteredEndpointTiltedMeasure hB Θ hΘ hK hb k
  let : IsProbabilityMeasure T := isProbabilityMeasure_filteredEndpointTiltedMeasure hB Θ hΘ hK hb k
  let Z := filteredEndpointExponential hB Θ hΘ hK hb k
  let V := filteredFieldEnergy (a := a) (b := b) (intervalZero Θ)
  obtain ⟨hTP,hPT⟩ := filteredEndpointTiltedMeasure_equivalent hB Θ hΘ hK hb k
  obtain ⟨hi,hkl⟩ := filteredTilt_reverse_kl hB Θ hΘ hK hb k
  obtain ⟨hZ,hn,_⟩ := filteredEndpointExponential_normalization hB Θ hΘ hK hb k
  have hRN : (fun w => T.rnDeriv P w) =ᵐ[P] fun w => ENNReal.ofReal (Z w) :=
    Measure.rnDeriv_withDensity₀ P hZ.aemeasurable.ennreal_ofReal
  have hpos : ∀ w, 0 < Z w := filteredEndpointExponential_pos hB Θ hΘ hK hb k
  have hlog : llr P T =ᵐ[P] fun w => -Real.log (Z w) := by
    filter_upwards [SqrtDiffusion.Probability.llr_eq_neg_log_rnDeriv P T hPT,hRN] with w hw hD
    rw [hw,hD,ENNReal.toReal_ofReal (hpos w).le]
  have hi' : Integrable (fun w => Z w-1+llr P T w) P :=
    (hZ.sub (integrable_const 1)).add hi
  have hsq : Integrable (fun w => (Real.sqrt ((T.rnDeriv P w).toReal)-1)^2) P :=
    ((SqrtDiffusion.Probability.memLp_sqrtDensity T P).sub (memLp_const (1:ℝ))).integrable_sq
  have hcomp : SqrtDiffusion.squaredHellinger P T ≤ ∫ w, Z w-1+llr P T w ∂P := by
    rw [SqrtDiffusion.squaredHellinger_eq_integral_rnDeriv P T hTP]
    apply integral_mono_ae hsq hi'
    filter_upwards [hlog,hRN] with w hw hr
    rw [hw,hr,ENNReal.toReal_ofReal (hpos w).le]
    have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (hpos w))
    rw [Real.log_sqrt (hpos w).le] at hl
    have hs := Real.sq_sqrt (hpos w).le
    nlinarith
  have hVn : 0 ≤ ∫ w, V w ∂P := integral_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _)
  have hval : (klDiv P T).toReal = k^2/2 * (∫ w, V w ∂P) := by
    rw [hkl, ENNReal.toReal_ofReal (by positivity)]
  have hllr : (klDiv P T).toReal = ∫ w, llr P T w ∂P :=
    toReal_klDiv_of_measure_eq hPT (by simp)
  change Integrable Z P at hZ
  change Integrable (llr P T) P at hi
  change (∫ w, Z w ∂P) = 1 at hn
  rw [integral_add (f := fun w => Z w-1) (g := llr P T)
    (hZ.sub (integrable_const 1)) hi, integral_sub hZ (integrable_const 1), hn] at hcomp
  simpa [← hllr,hval] using hcomp

end SqrtDiffusion.Corrector.November
