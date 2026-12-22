import SqrtDiffusion.CurrentUpper.ClippingDensity

/-! Genuine integrability and sharp Cauchy--Schwarz transfer for unbounded
overflow energies under the actual terminal change of measure. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

theorem density_moment_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (Z φ : Ω → ℝ) (hZ : MemLp Z 2 Q) (hφ : MemLp φ 2 Q)
    (hZ0 : ∀ w,0≤Z w) (hφ0 : ∀ w,0≤φ w) {C : ℝ}
    (hb : (∫ w,(Z w)^2 ∂Q)≤C) :
    Integrable φ (Q.withDensity (fun w => ENNReal.ofReal (Z w))) ∧
      (∫ w,φ w ∂Q.withDensity (fun w => ENNReal.ofReal (Z w)))≤
        Real.sqrt (C*(∫ w,(φ w)^2 ∂Q)) := by
  have hm : AEMeasurable (fun w => ENNReal.ofReal (Z w)) Q:=hZ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfinite : ∀ᵐ w ∂Q,ENNReal.ofReal (Z w)<∞:=.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hi:=hZ.integrable_mul hφ
  change Integrable (fun w => Z w*φ w) Q at hi
  constructor
  · apply (integrable_withDensity_iff_integrable_smul₀' hm hfinite).mpr
    simpa only [ENNReal.toReal_ofReal (hZ0 _),smul_eq_mul,Pi.mul_apply] using hi
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hm hfinite]
    simp only [ENNReal.toReal_ofReal (hZ0 _),smul_eq_mul]
    calc
      _≤Real.sqrt (∫ w,(Z w)^2 ∂Q)*Real.sqrt (∫ w,(φ w)^2 ∂Q):=
        integral_mul_le_sqrt_of_memLp_two hZ hφ hZ0 hφ0
      _≤Real.sqrt C*Real.sqrt (∫ w,(φ w)^2 ∂Q):=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
      _=Real.sqrt (C*(∫ w,(φ w)^2 ∂Q)):=
        (Real.sqrt_mul ((integral_nonneg fun w => sq_nonneg (Z w)).trans hb) _).symm

theorem filteredTilt_moment_le_sqrt {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {a b K : ℝ} {hab : a≤b}
    {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B : Ω → VectorPath a b ι}
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t w,‖Theta t w‖≤K)
    (φ : Ω → ℝ) (hφ : MemLp φ 2 Q) (hφ0 : ∀ w,0≤φ w) :
    Integrable φ (filteredEndpointTiltedMeasure hB Theta hTheta hK hb 1) ∧
      (∫ w,φ w ∂filteredEndpointTiltedMeasure hB Theta hTheta hK hb 1)≤
        Real.sqrt (Real.exp (K^2*(b-a))*(∫ w,(φ w)^2 ∂Q)) := by
  have H:=filteredEndpointExponential_secondMoment hB Theta hTheta hK hb 1
  simp only [one_pow,one_mul] at H
  exact density_moment_le_sqrt Q _ φ H.1 hφ
    (fun w => (filteredEndpointExponential_pos hB Theta hTheta hK hb 1 w).le) hφ0 H.2

end SqrtDiffusion.CurrentUpper
