import SqrtDiffusion.CurrentUpper.ClippingMoment
import SqrtDiffusion.Corrector.NovemberClippedWeakTilt

/-! Sharp unbounded path-moment transfer between the actual weak laws. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Corrector.November
open scoped ENNReal
set_option maxHeartbeats 1600000 in
theorem weakClipped_path_moment_sqrt {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {h eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
    {fil : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B Z : Ω → VectorPath 0 h ι}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (heta : 0<eta)
    (hZ : IsWeakAdditiveSolution hh eta x b fil Q B Z)
    (hb : Measurable (fun p : Icc (0:ℝ) h × (EuclideanSpace ℝ ι) => b p.1 p.2))
    (hbLocal : IsLocallyBoundedDrift h b)
    (f : ℝ → (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)) (hf : Measurable (fun p : Icc (0:ℝ) h × (EuclideanSpace ℝ ι) => f p.1 p.2))
    (R : ℝ) (hR : 0≤R) (hbound : ∀ t : Icc (0:ℝ) h,∀ y,‖f t y‖≤R)
    {Ξ : Type*} [MeasurableSpace Ξ]
    {G : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ξ)}
    {P : Measure Ξ} {C Y : Ξ → VectorPath 0 h ι}
    (hY : IsWeakAdditiveSolution hh eta x (fun t y => b t y+f t y) G P C Y)
    (hcap : h*R^2/(2*eta)≤Real.log 2)
    (ψ : VectorPath 0 h ι → ℝ) (hψ : Measurable ψ) (hψ0 : ∀ w,0≤ψ w)
    (hψLp : MemLp ψ 2 (Q.map Z)) :
    Integrable ψ (P.map Y) ∧ (∫ w,ψ w ∂P.map Y)≤
      Real.sqrt (2*(∫ w,(ψ w)^2 ∂Q.map Z)) := by
  let Theta:=normalizedClippedField eta f Z
  let hTheta : IsProgressive fil Theta:=normalizedClippedField_progressive hZ f hf
  let K:=R/Real.sqrt (2*eta)
  have hK : 0≤K:=by dsimp [K]; positivity
  let hThetaK:=normalizedClippedField_bound (Z:=Z) heta f R hbound
  let T:=filteredEndpointTiltedMeasure hZ.brownian Theta hTheta hK hThetaK 1
  let W:=filteredCompensatedPath (hab:=hh) (B:=B) Theta hTheta hK hThetaK 1
  have ht : IsWeakAdditiveSolution hh eta x (fun t y => b t y+f t y) fil T W Z:=
    weakSolution_of_clipped_tilt heta hZ f hf R hR hbound
  have hlaw : T.map Z=P.map Y:=ht.uniqueness_in_law_relativeBorel heta (hb.add hf)
    (locallyBounded_add_bounded hbLocal f R hR hbound) hY
  have he : Real.exp (K^2*(h-0))≤2 := by
    have H : K^2*(h-0)≤Real.log 2:=by
      dsimp [K]
      simpa only [sub_zero,clipped_noise_energy_budget heta] using hcap
    exact (Real.exp_le_exp.mpr H).trans_eq (Real.exp_log (by norm_num : (0:ℝ)<2))
  rw [← hlaw]
  have hφ : MemLp (ψ ∘ Z) 2 Q:=hψLp.comp_of_map hZ.measurable.aemeasurable
  have H:=filteredTilt_moment_le_sqrt hZ.brownian Theta hTheta hK hThetaK
    (ψ ∘ Z) hφ (fun w => hψ0 (Z w))
  refine ⟨(integrable_map_measure hψ.aestronglyMeasurable hZ.measurable.aemeasurable).mpr H.1,?_⟩
  rw [integral_map hZ.measurable.aemeasurable hψ.aestronglyMeasurable,
    integral_map hZ.measurable.aemeasurable (hψ.pow_const 2).aestronglyMeasurable]
  exact H.2.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right he
    (integral_nonneg fun w => sq_nonneg (ψ (Z w)))))

end SqrtDiffusion.CurrentUpper
