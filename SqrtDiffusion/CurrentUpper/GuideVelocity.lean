import SqrtDiffusion.CurrentUpper.GuideReference

/-! Replacing the canonical derivative representative by the actual
right-cell predictor velocity preserves the reference forcing almost everywhere.
At eta=1 this is a pointwise cancellation, not a null-set pullback. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift

theorem guideForce_ae_of_velocity_eq {d : ℕ} {h eta : ℝ} (he0 : 0≤eta) (he1 : eta≤1)
    (cache : E d) (v speed : ℝ → E d)
    (he : ∀ᵐ u : ℝ,u∈Icc (0:ℝ) h → v u=speed u) :
    ∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → boundedGuideForce eta cache v t=boundedGuideForce eta cache speed t := by
  by_cases hη : eta=1
  · filter_upwards [] with t _
    simp only [boundedGuideForce,hη,forcing_one]
  · filter_upwards [ae_under_nonconstant_lag hη he] with t ht htI
    have hlag : lag eta t∈Icc (0:ℝ) h := by
      unfold lag
      constructor
      · exact mul_nonneg (sub_nonneg.mpr he1) htI.1
      · have H:=mul_le_mul_of_nonneg_right (by linarith only [he0] : 1-eta≤1) htI.1
        nlinarith only [H,htI.2]
    unfold boundedGuideForce
    have heq : v (lag eta t)=speed (lag eta t):=ht hlag
    rw [heq]

theorem weak_reference_force_congr {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {h eta : ℝ} (hh : 0≤h) (z : E d) (F G : ℝ → E d)
    {fil : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h (Fin d)}
    (hsol : IsWeakAdditiveSolution hh eta z (fun t y => F t-eta • y) fil Q B X)
    (he : ∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → F t=G t) :
    IsWeakAdditiveSolution hh eta z (fun t y => G t-eta • y) fil Q B X := by
  refine ⟨hsol.brownian,hsol.measurable,hsol.adapted,?_,?_⟩
  · filter_upwards [hsol.drift_integrable] with omega hi
    apply hi.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    filter_upwards [he] with t ht htI
    rw [uIoc_of_le hh] at htI
    rw [ht ⟨htI.1.le,htI.2⟩]
  · filter_upwards [hsol.equation] with omega hx
    intro t
    rw [hx t]
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with u hu huI
    rw [uIoc_of_le t.property.1] at huI
    rw [hu ⟨huI.1.le,huI.2.trans t.property.2⟩]

end SqrtDiffusion.CurrentUpper
