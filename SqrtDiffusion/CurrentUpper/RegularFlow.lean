import SqrtDiffusion.CurrentUpper.Regularity
import SqrtDiffusion.CurrentUpper.EulerNeighborhood
import SqrtDiffusion.CurrentUpper.SpatialShift
import SqrtDiffusion.Diffusion.ReverseDriftRegularity

/-! Deterministic controls at every literal regular point, including zero,
independent of the smaller probabilistic Picard retention event. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
set_option maxHeartbeats 100000
set_option Elab.async false
open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal RealInnerProductSpace
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {Dprior s h ell D lev Creg : ℝ} (hDprior : 0≤Dprior)
variable (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
variable (hh : 0<h) (z : EuclideanSpace ℝ ι)
variable (hz : RegularPoint prior (s:=s) hDprior hm hh ell D lev Creg z)

include hz in
/-- Source order zero, including the exact zero initial velocity. -/
theorem regular_velocity_bound {τ : ℝ} (hτ : τ∈Icc 0 h) :
    ‖exactCenteredVelocity prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z τ‖≤Real.sqrt lev := by
  by_cases ht : τ=0
  · subst τ
    rw [exactCenteredVelocity_zero]
    simpa only [norm_zero] using Real.sqrt_nonneg lev
  · have hp : τ∈Ioc 0 h := ⟨lt_of_le_of_ne hτ.1 (Ne.symm ht),hτ.2⟩
    simpa only [iteratedDerivWithin_zero,Nat.factorial_zero,Nat.cast_one,mul_one,pow_zero] using hz.higher 0 τ hp

include hz in
/-- Integrate the genuine centered velocity to get the source Euler-line
displacement bound on the full closed time interval. -/
theorem regular_displacement_bound {τ : ℝ} (hτ : τ∈Icc 0 h) :
    ‖exactCenteredDisplacement prior (s:=s) hDprior hm hh.le z τ‖≤τ*Real.sqrt lev := by
  have hd := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => exactCenteredDisplacement_hasDerivWithinAt prior hDprior hm hh z ht)
    (fun t ht => regular_velocity_bound prior hDprior hm hh z hz ht)
    (show (0:ℝ)∈Icc 0 h from ⟨le_rfl,hh.le⟩) hτ
  have hzero : exactCenteredDisplacement prior (s:=s) hDprior hm hh.le z 0=0 := by
    change exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z 0-z-
      (Real.exp 0-1) • SqrtDiffusion.Channel.posteriorMean prior s z=0
    simp only [exactElapsed_initial,sub_self,Real.exp_zero,zero_smul]
  rw [hzero,sub_zero,sub_zero,Real.norm_of_nonneg hτ.1,mul_comm] at hd
  exact hd

include hz in
/-- The source covariance control extends to time zero by continuity of the
actual channel covariance along the same physical flow. -/
theorem regular_covariance_closed {τ : ℝ} (hτ : τ∈Icc 0 h) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+τ)
      (exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z τ)))≤Creg*lev := by
  let path := exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z
  have hpath : Continuous path :=
    (SqrtDiffusion.Diffusion.forcingExtension (le_add_of_nonneg_right (a:=s) hh.le)
      (exactFlow prior hDprior hm
        (le_add_of_nonneg_right (a:=s) hh.le) z)).continuous.comp
      (continuous_const.add continuous_id)
  have hpair : Continuous (fun t : ℝ => (s+t,path t)) :=
    (continuous_const.add continuous_id).prodMk hpath
  have hraw := (SqrtDiffusion.Diffusion.continuous_posteriorCovariance_joint prior
    (SqrtDiffusion.Diffusion.memLp_prior_of_nn_moment prior hm)).comp hpair
  have hcov : Continuous (fun t : ℝ => SqrtDiffusion.Channel.posteriorCovariance prior (s+t) (path t)) := by
    simpa only [Function.comp_def] using hraw
  have he (i j : ι) : Continuous (fun t => channelCovarianceMatrix prior (s+t) (path t) i j) :=
    (hcov.clm_apply (continuous_const (y:=EuclideanSpace.basisFun ι ℝ i))).inner
      (continuous_const (y:=EuclideanSpace.basisFun ι ℝ j))
  have hf : Continuous (fun t => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+t) (path t)))) := by
    apply Real.continuous_sqrt.comp
    unfold frobeniusSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (he i j).pow 2
  have hclosure : closure (Ioc (0:ℝ) h)=Icc 0 h := closure_Ioc hh.ne
  have hc : ∀ t ∈ Ioc (0:ℝ) h, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+t) (path t))) ≤ Creg*lev := hz.covariance
  have hcont : ContinuousOn (fun t => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+t) (path t)))) (closure (Ioc 0 h)) := hf.continuousOn
  have hclosed := le_on_closure hc hcont continuousOn_const
  exact hclosed (by rwa [hclosure])

/-- The actual exact flow is precisely the Euler point with its centered
displacement; this identity does not use a retained Picard representation. -/
theorem exact_flow_eq_euler_displacement (τ : ℝ) :
    exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z τ =
      channelEulerPoint prior s τ z (exactCenteredDisplacement prior (s:=s) hDprior hm hh.le z τ) := by
  unfold channelEulerPoint exactCenteredDisplacement exactElapsed
  abel

include hz in
/-- Apply the standalone Euler lemma at every point of a regular flow. -/
theorem regular_flow_radial_moment (hD : 1≤D) (hlev : 0≤lev)
    (hshort : h≤eulerNeighborhoodTime) (hsize : h^2*lev≤1)
    {τ : ℝ} (hτ : τ∈Icc 0 h) :
    let y := exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z τ
    Integrable (fun w => Real.exp (eulerNeighborhoodExponent*
      ‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2))
      (SqrtDiffusion.Channel.posterior prior (s+τ) y) ∧
    (∫ w,Real.exp (eulerNeighborhoodExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2)
      ∂SqrtDiffusion.Channel.posterior prior (s+τ) y)≤Real.exp ((2*eulerNeighborhoodConstant)*D) := by
  let Δ := exactCenteredDisplacement prior (s:=s) hDprior hm hh.le z τ
  have hd := regular_displacement_bound prior hDprior hm hh z hz hτ
  have hd' : ‖Δ‖≤h*Real.sqrt lev := hd.trans (mul_le_mul_of_nonneg_right hτ.2 (Real.sqrt_nonneg lev))
  have hdSq : ‖Δ‖^2≤1 := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) hd' 2
    rw [mul_pow,Real.sq_sqrt hlev] at hs
    exact hs.trans hsize
  have he := euler_neighborhood prior s z Δ (zero_le_one.trans hD) hz.good hτ.1 (hτ.2.trans hshort)
  rw [← exact_flow_eq_euler_displacement prior hDprior hm hh z τ] at he
  refine ⟨he.2.2.1,he.2.2.2.1.trans (Real.exp_le_exp.2 ?_)⟩
  have hC := eulerNeighborhood_constants_pos.2.2.le
  have hm := mul_le_mul_of_nonneg_left (hdSq.trans hD) hC
  nlinarith only [hm]

end SqrtDiffusion.CurrentUpper
