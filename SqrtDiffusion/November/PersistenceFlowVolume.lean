import SqrtDiffusion.November.PersistenceFlowArea
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
set_option maxHeartbeats 700000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem shifted_normalizer (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    (s u : ℝ) (Z : ℝ→E) (dz : HasDerivAt Z (posteriorMean π₀ (s+u) (Z u)) u) :
    HasDerivAt (fun t => log (normalizer π₀ (s+t) (Z t))) (-operatorTrace (posteriorCovariance π₀ (s+u) (Z u))) u := by
  let path := fun t => Z (t-s)
  have d1 : HasDerivAt Z (posteriorMean π₀ (s+u) (path (s+u))) (s+u-s) := by simpa only [path,add_sub_cancel_left]
  have d2 : HasDerivAt path (posteriorMean π₀ (s+u) (path (s+u))) (s+u) := by
    simpa only [path,Function.comp_def,id_eq,one_smul] using d1.scomp (s+u) ((hasDerivAt_id (s+u)).sub_const s)
  simpa only [Function.comp_def,path,add_sub_cancel_left,mul_one] using
    (hasDerivAt_log_normalizer_along_mean π₀ hπ d2).comp u ((hasDerivAt_id u).const_add s)

/-- Exact density-side factor in the Liouville formula on the real guide. -/
theorem persistence_flow_normalizer_ratio (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hv : v∈Icc 0 H) (z : E) :
    let Z := startFlow π₀ hD hm s H hH z
    normalizer π₀ s z=exp (∫ u in 0..v,operatorTrace (posteriorCovariance π₀ (s+u) (Z u)))*
      normalizer π₀ (s+v) (Z v) := by
  intro Z
  have hπ := memLp_prior_of_nn_moment π₀ hm
  have z0 : Z 0=z := by
    dsimp only [Z,startFlow];rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith⟩)]
    exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (z,0)
  have cz : Continuous Z := by
    let hab : s≤s+H := le_add_of_nonneg_right hH
    let path := reverseSolutionPath π₀ hD hm (eta:=0) le_rfl hab (z,0)
    exact (forcingExtension hab path).continuous.comp (continuous_const.add continuous_id)
  let pair := fun u : ℝ => (s+u,Z u)
  have cp : Continuous pair := (continuous_const.add continuous_id).prodMk cz
  let f := fun t => log (normalizer π₀ (s+t) (Z t))
  let C := fun u => operatorTrace (posteriorCovariance π₀ (s+u) (Z u))
  have ln : Continuous (fun p : ℝ×E => log (normalizer π₀ p.1 p.2)) := by
    rw [continuous_iff_continuousAt];rintro ⟨u,y⟩
    exact (differentiableAt_log_normalizer_joint π₀ hπ u y).continuousAt
  have cf : Continuous f := Continuous.comp (g:=fun p : ℝ×E => log (normalizer π₀ p.1 p.2)) (f:=pair) ln cp
  let cov := fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2
  have cc := Continuous.comp (g:=cov) (f:=pair) (occupation_contDiff_covariance π₀ hπ).continuous cp
  have lin : Continuous (fun M : E→L[ℝ]E => operatorTrace M) := operatorTrace.continuous
  have ctr := Continuous.comp (f:=cov ∘ pair) (g:=fun M : E→L[ℝ]E => operatorTrace M) lin cc
  have d u (hu : u∈Ioo 0 v) : HasDerivAt f (-C u) u := by
    have h : u∈Ioo 0 H := ⟨hu.1,hu.2.trans_le hv.2⟩
    exact shifted_normalizer π₀ hπ s u Z ((startFlow_deriv π₀ hD hm s H hH z ⟨h.1.le,h.2.le⟩).hasDerivAt (Icc_mem_nhds h.1 h.2))
  have mC : Continuous C := ctr
  have id := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=f) (f':=fun u => -C u) hv.1 cf.continuousOn d (mC.neg.intervalIntegrable 0 v)
  rw [intervalIntegral.integral_neg] at id
  have sum : log (normalizer π₀ s z)=(∫ u in 0..v,C u)+log (normalizer π₀ (s+v) (Z v)) := by
    dsimp only [f] at id;rw [add_zero,z0] at id;linarith only [id]
  have eq := congrArg exp sum
  simpa only [exp_log (normalizer_pos π₀ _ _),exp_add] using eq

/-- Only the spatial volume expansion of the real flow remains in this
transport adapter. Its exact density compensation and injectivity are proved. -/
theorem persistence_transport_of_trace_volume (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hv : v∈Icc 0 H) (S : Set E) (mS : MeasurableSet S) (full : ∀ᵐ z ∂(volume : Measure E),z∈S)
    (J : E→E→L[ℝ]E) :
    let Z := startFlow π₀ hD hm s H hH
    (∀ z∈S,HasFDerivWithinAt (fun y => Z y v) (J z) S z) →
    (∀ z∈S,exp (∫ u in 0..v,operatorTrace (posteriorCovariance π₀ (s+u) (Z z u)))≤|(J z).toLinearMap.det|) →
    (outputLaw π₀ s).map (fun z => Z z v)≤outputLaw π₀ (s+v) := by
  intro Z der vol
  apply persistence_flow_transport_of_jacobian π₀ hD hm hH hv S mS full J der
  intro z hz
  exact (persistence_flow_normalizer_ratio π₀ (s:=s) hD hm hH hv z).trans_le
    (mul_le_mul_of_nonneg_right (vol z hz) (normalizer_pos π₀ _ _).le)
end SqrtDiffusion.November
