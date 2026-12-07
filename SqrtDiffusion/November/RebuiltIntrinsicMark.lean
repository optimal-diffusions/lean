import SqrtDiffusion.November.RebuiltIntrinsicTilt

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem exp_mean_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hi : Integrable f μ) (he : Integrable (exp ∘ f) μ) :
    exp (∫ x,f x ∂μ) ≤ ∫ x,exp (f x) ∂μ :=
  convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (ae_of_all μ fun x ↦ mem_univ (f x)) hi he

/-- Physical tilted posterior moment, squared fluctuation about the original
mean plus the absolute projected fluctuation. -/
def rebuiltTiltTheta (π₀ : Measure E) [IsProbabilityMeasure π₀] (s u : ℝ) (z : E) :=
  ∫ x,posteriorTheta π₀ u z x ∂posterior π₀ (u+log s) (s • z)

/-- The intrinsic exponential moment controls both signs of V and the
posterior moment under the noisier Gaussian channel with its true normalization. -/
theorem rebuilt_intrinsic_mark (π₀ : Measure E) [IsProbabilityMeasure π₀] {s : ℝ}
    (hs : 0<s) (prec : s^2=1-(1/64:ℝ)) (u : ℝ) (z : E) :
    let M := posteriorThetaExponentialMoment π₀ u z
    let H := operatorTrace (posteriorCovariance π₀ u z)
    let V := occupationPotential π₀ (1/64) s u z
    1≤M ∧ H+|V|+rebuiltTiltTheta π₀ s u z ≤ 256*log M := by
  intro M H V
  let ν := posterior π₀ u z
  let ν' := posterior π₀ (u+log s) (s • z)
  let U := posteriorFluctuation π₀ u z
  let θ := posteriorTheta π₀ u z
  let χ := rebuiltChi π₀ u z
  let L := exp (-‖z-posteriorMean π₀ u z‖^2/128)*occupationNoiseRatio π₀ s u z
  have Lp : 0<L := mul_pos (exp_pos _) (div_pos (normalizer_pos π₀ _ _) (normalizer_pos π₀ _ _))
  have h0 : 0≤H := trace_posteriorCovariance_nonneg π₀ u z
  have pot : V=H-64*log L := rebuilt_tilt_potential π₀ s u z
  have upper : V≤H/2 := occupation_potential_le_half_trace π₀ (1/64) s u hs (by norm_num) prec z
  have lpos : 0≤log L := by linarith only [pot,upper,h0]
  have l1 : 1≤L := by rw [←exp_log Lp]; exact one_le_exp_iff.mpr lpos
  have md : Measurable (fun x : E ↦ (z,x)) := measurable_const.prodMk measurable_id
  have mθ := (measurable_posteriorTheta_fixed π₀ u).comp md
  have mdU : Measurable (fun x : E ↦ ((u,z),x)) := measurable_const.prodMk measurable_id
  have mU := (measurable_posteriorFluctuation π₀).comp mdU
  have mc : Measurable χ := ((mU.norm.pow_const 2).div_const 2 |>.sub (measurable_const.inner mU)).div_const 64
  have tn x : 0≤θ x := add_nonneg (sq_nonneg _) (abs_nonneg _)
  have cb x : χ x ≤ θ x/64 := by
    change (‖U x‖^2/2-_) /64 ≤ (‖U x‖^2+_)/64
    linarith only [neg_le_abs ⟪z-posteriorMean π₀ u z,U x⟫_ℝ,sq_nonneg ‖U x‖]
  have big := integrable_posterior_theta_exp π₀ u z
  let w := fun x ↦ exp (χ x)
  let y := fun x ↦ exp (θ x/64)
  have yi x : 1≤y x := one_le_exp_iff.mpr (div_nonneg (tn x) (by norm_num))
  have cmp x : w x*y x ≤ exp ((1/32:ℝ)*θ x) := by
    change exp _*exp _≤_
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith only [cb x])
  have wi x : w x≤w x*y x := by simpa using mul_le_mul_of_nonneg_left (yi x) (exp_pos (χ x)).le
  have iy : Integrable (fun x ↦ w x*y x) ν := big.mono' (mc.exp.mul (mθ.div_const 64).exp).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)).le.trans (cmp x))
  have iw : Integrable w ν := big.mono' mc.exp.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (exp_pos _).le).le.trans ((wi x).trans (cmp x)))
  have eqw : (∫ x,w x ∂ν)=L := by
    simpa only [mul_one,integral_const,probReal_univ,one_smul] using rebuilt_tilt_integral π₀ hs prec u z (fun _ ↦ (1:ℝ))
  have small : L≤M := eqw.ge.trans (integral_mono iw big (fun x ↦ (wi x).trans (cmp x)))
  have bnd := integral_mono iy big cmp
  have idy : (∫ x,w x*y x ∂ν)=L*∫ x,y x ∂ν' := rebuilt_tilt_integral π₀ hs prec u z y
  have pos : 0<L*(∫ x,y x ∂ν') := by rw [←idy]; exact Lp.trans_le (eqw.ge.trans (integral_mono iw iy wi))
  have yp : 0<∫ x,y x ∂ν' := pos_of_mul_pos_right pos Lp.le
  have iY : Integrable y ν' := Integrable.of_integral_ne_zero yp.ne'
  have top : (∫ x,y x ∂ν')≤M := by
    rw [idy] at bnd
    exact (le_mul_of_one_le_left yp.le l1).trans bnd
  have us := (occupation_tilted_signal_moments π₀ u s hs z).1
  have it : Integrable θ ν' := us.integrable_norm_pow'.add (((us.integrable (by norm_num)).const_inner (𝕜 := ℝ) (z-posteriorMean π₀ u z)).abs)
  have j := (exp_mean_le ν' (fun x ↦ θ x/64) (it.div_const 64) iY).trans top
  have m1 := l1.trans small
  have mp := lt_of_lt_of_le zero_lt_one m1
  rw [←le_log_iff_exp_le mp,integral_div] at j
  have tilted : rebuiltTiltTheta π₀ s u z≤64*log M := by change (∫ x,θ x ∂ν')≤_;linarith only [j]
  let X := fun x ↦ ‖U x‖^2
  have ix : Integrable X ν := (memLp_posteriorFluctuation π₀ u z 2).integrable_norm_pow'
  have xb x : exp (X x/32) ≤ exp ((1/32:ℝ)*θ x) := by
    apply exp_le_exp.mpr
    change ‖U x‖^2/32≤(1/32:ℝ)*(‖U x‖^2+_)
    linarith only [abs_nonneg ⟪z-posteriorMean π₀ u z,U x⟫_ℝ]
  have ei : Integrable (fun x ↦ exp (X x/32)) ν := big.mono' ((mU.norm.pow_const 2).div_const 32).exp.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (exp_pos _).le).le.trans (xb x))
  have jx := (exp_mean_le ν (fun x ↦ X x/32) (ix.div_const 32) ei).trans (integral_mono ei big xb)
  change exp (∫ x,X x/32 ∂ν) ≤ M at jx
  rw [←le_log_iff_exp_le mp,integral_div] at jx
  have eh : (∫ x,X x ∂ν)=H := integral_posteriorFluctuation_norm_sq π₀ u z
  have cl := Real.log_le_log Lp small
  have hl := Real.log_nonneg m1
  refine ⟨m1,?_⟩
  rcases le_total 0 V with h|h
  · rw [abs_of_nonneg h];linarith only [upper,jx,eh,tilted,hl]
  · rw [abs_of_nonpos h];linarith only [pot,cl,tilted,hl]

end SqrtDiffusion.November
