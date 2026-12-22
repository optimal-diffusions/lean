import SqrtDiffusion.Diffusion.FilteredEndpointTiltedMeasure
import SqrtDiffusion.Diffusion.QuadraticExpectation

/-! Exact square-root event comparison for the actual normalized tilt. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

theorem density_event_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (Z : Ω → ℝ) (hZ : MemLp Z 2 Q) (hZ0 : ∀ w,0≤Z w)
    {C : ℝ} (hb : (∫ w,(Z w)^2 ∂Q)≤C) (A : Set Ω) (hA : MeasurableSet A) :
    (Q.withDensity (fun w => ENNReal.ofReal (Z w))).real A≤Real.sqrt (C*Q.real A) := by
  let chi : Ω → ℝ:=A.indicator (fun _ => 1)
  have hchi : MemLp chi 2 Q:=(memLp_const (1:ℝ)).indicator hA
  have hchi0 (w : Ω) : 0≤chi w:=by
    by_cases hw : w∈A <;> simp [chi,hw]
  have hprod : (fun w => Z w*chi w)=A.indicator Z := by
    funext w
    by_cases hw : w∈A <;> simp [chi,hw]
  have hsq : (fun w => (chi w)^2)=chi := by
    funext w
    by_cases hw : w∈A <;> simp [chi,hw]
  have hmass : (∫ w,chi w ∂Q)=Q.real A:=by simp [chi,integral_indicator hA]
  have hcs:=integral_mul_le_sqrt_of_memLp_two hZ hchi hZ0 hchi0
  rw [hprod,integral_indicator hA,hsq,hmass] at hcs
  have hi:=hZ.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hn : ∀ᵐ w ∂Q.restrict A,0≤Z w:=.of_forall hZ0
  change ((Q.withDensity (fun w => ENNReal.ofReal (Z w))) A).toReal≤_
  rw [withDensity_apply _ hA,← ofReal_integral_eq_lintegral_ofReal hi.integrableOn hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]
  calc
    _≤Real.sqrt (∫ w,(Z w)^2 ∂Q)*Real.sqrt (Q.real A):=hcs
    _≤Real.sqrt C*Real.sqrt (Q.real A):=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
    _=Real.sqrt (C*Q.real A):=(Real.sqrt_mul
      ((integral_nonneg fun w => sq_nonneg (Z w)).trans hb) _).symm

theorem filteredTilt_event_le_sqrt {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {a b K : ℝ} {hab : a≤b}
    {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B : Ω → VectorPath a b ι}
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t w,‖Theta t w‖≤K) (A : Set Ω) (hA : MeasurableSet A) :
    (filteredEndpointTiltedMeasure hB Theta hTheta hK hb 1).real A≤
      Real.sqrt (Real.exp (K^2*(b-a))*Q.real A) := by
  let : IsProbabilityMeasure Q:=hB.probability
  have H:=filteredEndpointExponential_secondMoment hB Theta hTheta hK hb 1
  simp only [one_pow,one_mul] at H
  exact density_event_le_sqrt Q _ H.1
    (fun w => (filteredEndpointExponential_pos hB Theta hTheta hK hb 1 w).le) H.2 A hA

end SqrtDiffusion.CurrentUpper
