import SqrtDiffusion.November.PersistenceLiouville
import SqrtDiffusion.November.PersistenceStartJacobian

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1100000

/-- Pointwise Jacobian determinant and Fréchet differentiability of the real
guide, evaluated on the original deterministic flow. -/
theorem persistence_startFlow_det (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hv : v∈Icc 0 H) (z : E) :
    let Z := startFlow π₀ hD hm s H hH
    let f := fun y => Z y v
    DifferentiableAt ℝ f z ∧ (fderiv ℝ f z).toLinearMap.det=
      exp (∫ t in 0..v,operatorTrace (posteriorCovariance π₀ (s+t) (Z z t))) := by
  intro Z f
  obtain ⟨J,init,der,space⟩ := persistence_startFlow_jacobian π₀ (s:=s) hD hm hH z
  let C := fun t => posteriorCovariance π₀ (s+t) (Z z t)
  have cz : Continuous (Z z) := (continuous_startFlow_pair π₀ hD hm s H hH).comp (continuous_const.prodMk continuous_id)
  let pair := fun t : ℝ => (s+t,Z z t)
  let cov := fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2
  have hp : Continuous pair := (continuous_const.add continuous_id).prodMk cz
  have cc : Continuous C := Continuous.comp (g:=cov) (f:=pair) (occupation_contDiff_covariance π₀ (memLp_prior_of_nn_moment π₀ hm)).continuous hp
  have sp : HasFDerivAt f (J v) z := space v hv
  refine ⟨sp.differentiableAt,?_⟩
  rw [sp.fderiv]
  exact persistence_variation_det hH C J cc init der hv

/-- Exact transport of the channel marginal by the original deterministic
mean flow. Neither a reverse-prefix marginal nor a regular-start restriction
is needed for this identity. -/
theorem persistence_startFlow_transport (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hv : v∈Icc 0 H) :
    (outputLaw π₀ s).map (fun z => startFlow π₀ hD hm s H hH z v)=outputLaw π₀ (s+v) := by
  let f := fun z => startFlow π₀ hD hm s H hH z v
  have mf : Measurable f := (continuous_startFlow_start π₀ hD hm s H hH v).measurable
  let : IsProbabilityMeasure ((outputLaw π₀ s).map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  apply Measure.eq_of_le_of_isProbabilityMeasure (μ:=(outputLaw π₀ s).map f)
  apply persistence_transport_of_trace_volume π₀ hD hm hH hv univ MeasurableSet.univ (by simp) (fderiv ℝ f)
  · intro z _
    exact (persistence_startFlow_det π₀ (s:=s) hD hm hH hv z).1.hasFDerivAt.hasFDerivWithinAt
  · intro z _
    rw [(persistence_startFlow_det π₀ (s:=s) hD hm hH hv z).2,abs_of_pos (exp_pos _)]

end SqrtDiffusion.November
