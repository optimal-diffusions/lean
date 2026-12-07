import SqrtDiffusion.Diffusion.BrownianAdaptedBilinear
import SqrtDiffusion.Diffusion.ReverseAdapted
import SqrtDiffusion.Channel.CompactTestIntegrability

/-! # Actual compact-test Brownian contractions along the constructed path -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)
variable (μ : Measure H) [IsProbabilityMeasure μ]
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

theorem reverseHistory_gradient_brownian_increment (hx : Measurable x)
    {s t : Icc a b} (hst : s≤t) :
    Integrable (fun ω => fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω)
      (brownianVectorIncrement s t ω)) (μ.prod (vectorPathLaw hab ι)) ∧
      (∫ ω,fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω)
        (brownianVectorIncrement s t ω) ∂μ.prod (vectorPathLaw hab ι))=0 := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  exact brownianHistory_linearMap hab μ hst
    (fun ω => fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω))
    ((Channel.continuous_compactTest_fderiv hf).measurable.comp
      (adapted_reverseHistoryValue prior hD hm heta hab x hx s)) (fun ω => b₁ _)

theorem reverseHistory_gradient_scaled_brownian_increment (hx : Measurable x)
    {s t : Icc a b} (hst : s≤t) :
    Integrable (fun ω => fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω)
      (Real.sqrt (2*eta) • brownianVectorIncrement s t ω)) (μ.prod (vectorPathLaw hab ι)) ∧
      (∫ ω,fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω)
        (Real.sqrt (2*eta) • brownianVectorIncrement s t ω) ∂μ.prod (vectorPathLaw hab ι))=0 := by
  have h := reverseHistory_gradient_brownian_increment prior hD hm heta hab x μ hf hc hx hst
  have he : (fun ω : H × VectorPath a b ι => fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω)
      (Real.sqrt (2*eta) • brownianVectorIncrement s t ω))=
      fun ω => Real.sqrt (2*eta)*fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω)
        (brownianVectorIncrement s t ω) := by
    funext ω
    simp only [map_smul,smul_eq_mul]
  rw [he]
  exact ⟨h.1.const_mul _,by rw [integral_const_mul,h.2,mul_zero]⟩

theorem reverseHistory_hessian_brownian_increment (hx : Measurable x)
    {s t : Icc a b} (hst : s≤t) :
    Integrable (fun ω => fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
      (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω)) (μ.prod (vectorPathLaw hab ι)) ∧
      (∫ ω,fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
        (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω) ∂μ.prod (vectorPathLaw hab ι))=
        (t.val-s.val)*(∫ ω,Channel.compactTestLaplacian f (reverseHistoryValue prior hD hm heta hab x s ω)
          ∂μ.prod (vectorPathLaw hab ι)) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  exact brownianHistory_bilinearMap hab μ hst
    (fun ω => fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω))
    ((Channel.continuous_compactTest_hessian hf).measurable.comp
      (adapted_reverseHistoryValue prior hD hm heta hab x hx s)) (fun ω => b₂ _)

theorem reverseHistory_hessian_scaled_brownian_increment (hx : Measurable x)
    {s t : Icc a b} (hst : s≤t) :
    (∫ ω,(1/2:ℝ)*fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
      (Real.sqrt (2*eta) • brownianVectorIncrement s t ω)
      (Real.sqrt (2*eta) • brownianVectorIncrement s t ω) ∂μ.prod (vectorPathLaw hab ι))=
      eta*(t.val-s.val)*(∫ ω,Channel.compactTestLaplacian f (reverseHistoryValue prior hD hm heta hab x s ω)
        ∂μ.prod (vectorPathLaw hab ι)) := by
  simp only [map_smul,smul_apply,smul_eq_mul]
  have he (ω : H × VectorPath a b ι) :
      (1/2:ℝ)*(Real.sqrt (2*eta)*(Real.sqrt (2*eta)*fderiv ℝ (fderiv ℝ f)
        (reverseHistoryValue prior hD hm heta hab x s ω) (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω)))=
      eta*fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
        (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω) := by
    calc
      _ = (1/2:ℝ)*(Real.sqrt (2*eta))^2*fderiv ℝ (fderiv ℝ f)
          (reverseHistoryValue prior hD hm heta hab x s ω) (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω) := by ring
      _ = _ := by rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) heta)]; ring
  simp_rw [he]
  rw [integral_const_mul,(reverseHistory_hessian_brownian_increment prior hD hm heta hab x μ hf hc hx hst).2]
  ring

theorem integrable_reverseHistory_hessian_scaled_brownian_increment (hx : Measurable x)
    {s t : Icc a b} (hst : s≤t) :
    Integrable (fun ω => (1/2:ℝ)*fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
      (Real.sqrt (2*eta) • brownianVectorIncrement s t ω)
      (Real.sqrt (2*eta) • brownianVectorIncrement s t ω)) (μ.prod (vectorPathLaw hab ι)) := by
  have h := (reverseHistory_hessian_brownian_increment prior hD hm heta hab x μ hf hc hx hst).1.const_mul eta
  convert h using 1
  funext ω
  simp only [map_smul,smul_apply,smul_eq_mul]
  calc
    _ = (1/2:ℝ)*(Real.sqrt (2*eta))^2*fderiv ℝ (fderiv ℝ f)
        (reverseHistoryValue prior hD hm heta hab x s ω) (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω) := by ring
    _ = _ := by rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) heta)]; ring

end SqrtDiffusion.Diffusion
