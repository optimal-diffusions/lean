import SqrtDiffusion.November.PersistenceStoppedSnapshot
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The real probability flow is expansive at every pair, even off the
regular set. Positive posterior covariance supplies the sign. -/
theorem persistence_flow_expansive (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hv : v∈Icc 0 H) (z w : E) :
    let Z := startFlow π₀ hD hm s H hH
    ‖z-w‖≤‖Z z v-Z w v‖ := by
  intro Z
  let f := fun t => ‖Z z t-Z w t‖^2
  let f' := fun t => 2*⟪Z z t-Z w t,posteriorMean π₀ (s+t) (Z z t)-posteriorMean π₀ (s+t) (Z w t)⟫_ℝ
  have hd (t) (ht : t∈Icc 0 H) : HasDerivWithinAt f (f' t) (Icc 0 H) t :=
    ((startFlow_deriv π₀ hD hm s H hH z ht).sub (startFlow_deriv π₀ hD hm s H hH w ht)).norm_sq
  have mon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 H) (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset) (fun t _ => mul_nonneg (by norm_num)
      (persistence_mean_monotone π₀ (memLp_prior_of_nn_moment π₀ hm) (s+t) (Z w t) (Z z t)))
  have z0 x : Z x 0=x := by
    dsimp only [Z,startFlow];rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith⟩)]
    exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (x,0)
  have l := mon (left_mem_Icc.mpr hH) hv hv.1
  dsimp only [f] at l;rw [z0,z0] at l
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp l

/-- Area-formula reduction for the true flow. The derivative is required
only on the given measurable full-volume set. No surjectivity premise. -/
theorem persistence_flow_transport_of_jacobian (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hv : v∈Icc 0 H) (S : Set E) (mS : MeasurableSet S) (full : ∀ᵐ z ∂(volume : Measure E),z∈S)
    (J : E→E→L[ℝ]E) :
    let Z := fun z => startFlow π₀ hD hm s H hH z v
    (∀ z∈S,HasFDerivWithinAt Z (J z) S z) →
    (∀ z∈S,normalizer π₀ s z≤|(J z).toLinearMap.det| * normalizer π₀ (s+v) (Z z)) →
    (outputLaw π₀ s).map Z≤outputLaw π₀ (s+v) := by
  intro Z der jac
  have mZ := (continuous_startFlow_start π₀ hD hm s H hH v).measurable
  have inj : Function.Injective Z := by
    intro z w eq
    have h := persistence_flow_expansive π₀ (s:=s) hD hm hH hv z w
    change ‖z-w‖≤‖Z z-Z w‖ at h
    rw [eq,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  apply Measure.le_iff.mpr
  intro B mB
  let A := Z ⁻¹' B
  let f := fun z => ENNReal.ofReal (outputDensity π₀ s z)
  let g := fun z => ENNReal.ofReal (outputDensity π₀ (s+v) z)
  have mA : MeasurableSet A := mZ mB
  rw [Measure.map_apply mZ mB,outputLaw_eq_withDensity,outputLaw_eq_withDensity,withDensity_apply _ mA,withDensity_apply _ mB]
  change (∫⁻ z in A,f z)≤∫⁻ z in B,g z
  have ae : A∩S=ᵐ[(volume : Measure E)] A := by filter_upwards [full] with z hz;simp [hz]
  rw [←Measure.restrict_congr_set ae]
  let Df := fun z => ENNReal.ofReal |(J z).toLinearMap.det|
  calc
    _ ≤ ∫⁻ z in A∩S,Df z*g (Z z) := by
      apply setLIntegral_mono' (mA.inter mS);intro z hz
      dsimp only [f,Df,g,outputDensity];rw [←ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ gaussianConstant ι*(|(J z).toLinearMap.det| * normalizer π₀ (s+v) (Z z)) :=
          mul_le_mul_of_nonneg_left (jac z hz.2) gaussianConstant_pos.le
        _ = _ := by ring
    _ = ∫⁻ y in Z '' (A∩S),g y := (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (mA.inter mS)
      (fun z hz => (der z hz.2).mono inter_subset_right) inj.injOn g).symm
    _ ≤ _ := by
      have sub : Z '' (A∩S)⊆B := fun _ ⟨x,hx,eq⟩ => eq ▸ hx.1
      exact lintegral_mono' (Measure.restrict_mono sub le_rfl) le_rfl
end SqrtDiffusion.November
