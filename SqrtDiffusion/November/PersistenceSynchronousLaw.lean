import SqrtDiffusion.November.PersistenceLawComparison

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
set_option maxHeartbeats 1600000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- For an arbitrary continuous affine reference path, invert its original
driver and solve the physical clipped equation with that same driver. -/
def physicalSynchronousClip (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s η R : ℝ) (hH : 0≤H) (hT : 0≤T) (hR : 0≤R) (z : E) :=
  let clipped := physicalClipFieldData π₀ hD hm s H η R T hH hR z
  let affine := physicalClipFieldData π₀ hD hm s H η 0 T hH le_rfl z
  (persistenceSolve hT clipped).toEquiv ∘ (persistenceSolve hT affine).symm

theorem physicalSynchronousClip_measurable (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s η R : ℝ) (hH : 0≤H) (hT : 0≤T) (hR : 0≤R) (z : E) :
    Measurable (physicalSynchronousClip π₀ hD hm s η R hH hT hR z) :=
  (persistenceSolve hT _).measurable.comp (persistenceSolve hT _).symm.measurable

/-- Pushforward of the actual physical (zero-feedback) Gaussian guide by
the synchronous clipped path map is exactly the named P_R on full path space. -/
theorem physicalSynchronousClip_law (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s η R : ℝ) (hH : 0≤H) (hT : 0≤T) (hR : 0≤R) (z : E) :
    (persistencePR π₀ hD hm s H η 0 T hH le_rfl hT z).map
      (physicalSynchronousClip π₀ hD hm s η R hH hT hR z)=persistencePR π₀ hD hm s H η R T hH hR hT z := by
  let clipped := physicalClipFieldData π₀ hD hm s H η R T hH hR z
  let affine := physicalClipFieldData π₀ hD hm s H η 0 T hH le_rfl z
  let n := persistenceNoisePath hT z (sqrt (2*η))
  have mn : Measurable n := measurable_persistenceNoisePath _ _ _
  change ((vectorPathLaw hT ι).map ((persistenceSolve hT affine) ∘ n)).map _=(vectorPathLaw hT ι).map ((persistenceSolve hT clipped) ∘ n)
  rw [Measure.map_map (physicalSynchronousClip_measurable π₀ hD hm s η R hH hT hR z) ((persistenceSolve hT affine).measurable.comp mn)]
  congr 1
  funext w
  change persistenceSolve hT clipped ((persistenceSolve hT affine).symm (persistenceSolve hT affine (n w)))=_
  rw [MeasurableEquiv.symm_apply_apply]
  rfl

theorem persistenceDriver_difference {T : ℝ} {b₁ b₂ : ℝ → E → E} (hT : 0≤T)
    (c₁ : Continuous (Function.uncurry b₁)) (c₂ : Continuous (Function.uncurry b₂))
    (X G : VectorPath 0 T ι) (same : persistenceDriver hT c₁ X=persistenceDriver hT c₂ G) (t : Icc 0 T) :
    X t-G t=∫ r in (0:ℝ)..t.val,b₁ r (forcingExtension hT X r)-b₂ r (forcingExtension hT G r) := by
  let f := fun r => b₁ r (forcingExtension hT X r)
  let g := fun r => b₂ r (forcingExtension hT G r)
  have cf : Continuous f := c₁.comp (continuous_id.prodMk (forcingExtension hT X).continuous)
  have cg : Continuous g := c₂.comp (continuous_id.prodMk (forcingExtension hT G).continuous)
  have eq := congrArg (fun w : VectorPath 0 T ι => w t) same
  change X t-(∫ r in (0:ℝ)..t.val,f r)=G t-(∫ r in (0:ℝ)..t.val,g r) at eq
  change X t-G t=∫ r in (0:ℝ)..t.val,f r-g r
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
  linear_combination (norm := abel) eq

theorem physicalSynchronousClip_equation (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s η R : ℝ) (hH : 0≤H) (hT : 0≤T) (hR : 0≤R)
    (z : E) (G : VectorPath 0 T ι) (t : Icc 0 T) :
    let X := physicalSynchronousClip π₀ hD hm s η R hH hT hR z G
    let XE := forcingExtension hT X
    let GE := forcingExtension hT G
    X t-G t=∫ r in (0:ℝ)..t.val,persistenceClipField π₀ hD hm s H η R hH z r (XE r)-η • (XE r-GE r) := by
  intro X XE GE
  let c := physicalClipFieldData π₀ hD hm s H η R T hH hR z
  let a := physicalClipFieldData π₀ hD hm s H η 0 T hH le_rfl z
  have same : persistenceDriver hT c.continuous X=persistenceDriver hT a.continuous G :=
    (persistenceSolve hT c).symm_apply_apply ((persistenceSolve hT a).symm G)
  apply (persistenceDriver_difference (b₁:=persistencePhysicalDrift π₀ hD hm s H η R hH z)
    (b₂:=persistencePhysicalDrift π₀ hD hm s H η 0 hH z) hT c.continuous a.continuous X G same t).trans
  apply intervalIntegral.integral_congr
  intro r _
  change persistencePhysicalDrift π₀ hD hm s H η R hH z r (XE r)-
    persistencePhysicalDrift π₀ hD hm s H η 0 hH z r (GE r)=_
  dsimp only [persistencePhysicalDrift]
  have zero : persistenceClipField π₀ hD hm s H η 0 hH z r (GE r)=0 := by simp [persistenceClipField,windowClip]
  rw [zero,add_zero,smul_sub];abel

end SqrtDiffusion.November
