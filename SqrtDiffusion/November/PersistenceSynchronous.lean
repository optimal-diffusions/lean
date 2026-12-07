import SqrtDiffusion.November.PersistenceClippedEndpoint

open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι

/-- Subtracting the clipped and Gaussian equations cancels their common
noise. Solving the resulting Volterra equation needs no stochastic integral. -/
theorem persistence_volterra_endpoint {T η : ℝ} (hT : 0≤T) (d f : ℝ → E)
    (hd : Continuous d) (hf : Continuous f)
    (eq : ∀ t∈Icc 0 T,d t=∫ r in (0:ℝ)..t,f r-η • d r) :
    d T=(exp (η*T))⁻¹ • ∫ r in (0:ℝ)..T,exp (η*r) • f r := by
  let g := fun r => f r-η • d r
  let D := fun t : ℝ => ∫ r in (0:ℝ)..t,g r
  have cg : Continuous g := hf.sub (hd.const_smul η)
  have c : Continuous (fun t => exp (η*t) • f t) := by fun_prop
  have deriv (t : ℝ) (ht : t∈uIcc 0 T) : HasDerivAt (fun r => exp (η*r) • D r) (exp (η*t) • f t) t := by
    have dD : HasDerivAt D (g t) t := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 t)
      cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
    have de : HasDerivAt (fun r => exp (η*r)) (exp (η*t)*η) t := by
      simpa using ((hasDerivAt_id t).const_mul η).exp
    have e : D t=d t := (eq t (uIcc_of_le hT ▸ ht)).symm
    convert de.smul dD using 1
    simp only [e,g,smul_sub,smul_smul]
    module
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (c.intervalIntegrable 0 T)
  rw [show D 0=0 by simp [D],smul_zero,sub_zero,show D T=d T from (eq T ⟨hT,le_rfl⟩).symm] at J
  rw [J,inv_smul_smul₀ (exp_ne_zero _) ]

/-- The synchronous Gaussian reference, continuously extended for time
outside the test interval by clamping only its Brownian evaluation. -/
def persistenceClockReference (π₀ : Measure E) [IsProbabilityMeasure π₀] {D s H η T : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hH : 0≤H) (hT : 0≤T)
    (he : 0≤η) (z : E) (w : VectorPath 0 (guideClock η T) ι) (t : ℝ) :=
  persistenceDecode π₀ hD hm s H η hH z t (w (windowClockTime he (projIcc 0 T hT t))-
    w (windowClockTime he ⟨0,le_rfl,hT⟩))

theorem continuous_persistenceClockReference (π₀ : Measure E) [IsProbabilityMeasure π₀] {D s H η T : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hT : 0≤T) (he : 0≤η) (z : E) (w : VectorPath 0 (guideClock η T) ι) :
    Continuous (persistenceClockReference (s:=s) π₀ hD hm hH hT he z w) := by
  have clk : Continuous (windowClockTime (T:=T) he) := by
    apply Continuous.subtype_mk
    dsimp [guideClock]
    fun_prop
  have noise := w.continuous.comp (clk.comp (continuous_projIcc (h:=hT)))
  have flow : Continuous (startFlow π₀ hD hm s H hH z) := (forcingExtension (le_add_of_nonneg_right hH)
    (reverseSolutionPath π₀ hD hm (eta:=0) le_rfl (le_add_of_nonneg_right hH) (z,0))).continuous.comp
      (continuous_const.add continuous_id)
  unfold persistenceClockReference persistenceDecode
  simp_rw [←exp_neg]
  unfold guideClock
  fun_prop

/-- Physical synchronous integral equation suffices for the clipped endpoint
bound. No likelihood, weak-convergence, or integrating-factor equation is
assumed of X. -/
theorem persistenceSynchronous_endpoint_high (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H T η R p threshold : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hπ : MemLp id 2 π₀)
    (hT : 0<T) (hH : T≤H) (he : 0<η) (hR : 0≤R) (hp : 0≤p) (z : E)
    (budget : (1+2*p)*(T*R^2/(2*η))≤1) (μ : Measure U) [IsProbabilityMeasure μ]
    (X : ℝ → U × VectorPath 0 (guideClock η T) ι → E)
    (adapt : ∀ t : Icc 0 T,Measurable[brownianHistoryFiltration (guideClock_nonneg he.le hT.le)
      (windowClockTime he.le t)] (X t))
    (paths : ∀ᵐ w ∂μ.prod (vectorPathLaw (guideClock_nonneg he.le hT.le) ι),Continuous (fun t => X t w)) :
    let nn := hT.le.trans hH
    let P := μ.prod (vectorPathLaw (guideClock_nonneg he.le hT.le) ι)
    let G := fun (w : U × VectorPath 0 (guideClock η T) ι) => persistenceClockReference (s:=s) π₀ hD hm nn hT.le he.le z w.2
    let high := {x | threshold<sqrt (covarianceEnergy π₀ (s+T) x)}
    (∀ᵐ w ∂P,∀ t∈Icc 0 T,X t w-G w t=∫ r in (0:ℝ)..t,
      persistenceClipField π₀ hD hm s H η R nn z r (X r w)-η • (X r w-G w r)) →
    (P.map (X T)) high≤windowExp 1*regularStartAffineEndpoint π₀ hD hm s H nn η T z high+windowExp (-p) := by
  intro nn P G high sync
  apply persistenceClipped_endpoint_high π₀ hD hm hπ hT hH he hR hp z budget μ X adapt paths
  filter_upwards [sync,paths] with w eq cx
  let d := fun t => X t w - G w t
  let f := fun t => persistenceClipField π₀ hD hm s H η R nn z t (X t w)
  have cd : Continuous d := cx.sub (continuous_persistenceClockReference π₀ hD hm nn hT.le he.le z w.2)
  have cf : Continuous f := (continuous_windowClip hR).comp ((((contDiff_posteriorMean_joint π₀).continuous.comp
    ((continuous_const.add continuous_id).prodMk cx)).const_smul (1+η)).sub
    (continuous_persistenceForce π₀ hD hm s H η nn z))
  have h := persistence_volterra_endpoint hT.le d f cd cf eq
  change X T w-G w T=_ at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  dsimp only [G,persistenceClockReference,persistenceDecode]
  rw [show projIcc 0 T hT.le T=⟨T,hT.le,le_rfl⟩ from Subtype.ext (by simp)]
  rw [←smul_add]
  congr 1
  dsimp only [f]
  abel

end SqrtDiffusion.November
