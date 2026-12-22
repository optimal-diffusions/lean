import SqrtDiffusion.Channel.PosteriorThetaConditional
import SqrtDiffusion.Posterior.ExponentialMomentMean

/-! Current `lem:typical`, with the absolute constants c_g=1/32 and C_g=16.
All posterior exponential integrability is supplied for every point; good
points are never defined through an undefined or totalized divergent moment. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Channel SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {u δ : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2)

include hδ hu in
/-- The exact averaged exponential-moment assertion of `lem:typical`. -/
theorem posterior_typical_average :
    (∫ z, posteriorThetaExponentialMoment prior u z ∂outputLaw prior u) ≤
      Real.exp (16*intrinsicDimension (Fintype.card ι) δ prior.support) := by
  rw [integral_posteriorThetaExponentialMoment]
  exact joint_theta_exp_le_intrinsic prior hδ hu

include hδ hu in
/-- The logarithmic tail assertion, with the stated exceptional mass. -/
theorem posterior_typical_log_tail (k : ℝ) :
    (outputLaw prior u).real {z |
      16*intrinsicDimension (Fintype.card ι) δ prior.support+k <
        Real.log (posteriorThetaExponentialMoment prior u z)} ≤ Real.exp (-k) := by
  have hsub : {z | 16*intrinsicDimension (Fintype.card ι) δ prior.support+k <
        Real.log (posteriorThetaExponentialMoment prior u z)} ⊆
      {z | Real.exp (16*intrinsicDimension (Fintype.card ι) δ prior.support+k) ≤
        posteriorThetaExponentialMoment prior u z} := by
    intro z hz
    have hp : 0 < posteriorThetaExponentialMoment prior u z :=
      integral_exp_pos (integrable_posterior_theta_exp prior u z)
    exact (Real.exp_lt_exp.2 hz).le.trans_eq (Real.exp_log hp)
  exact (measureReal_mono hsub).trans (posteriorThetaExponentialMoment_markov prior hδ hu k)

include hδ hu in
/-- With D=dstar+ell, non-good points have mass at most exp(-ell). -/
theorem posterior_typical_good_tail {ell : ℝ} (hell : 0 ≤ ell) :
    (outputLaw prior u).real {z |
      Real.exp (16*(intrinsicDimension (Fintype.card ι) δ prior.support+ell)) <
        posteriorThetaExponentialMoment prior u z} ≤ Real.exp (-ell) := by
  have hsub : {z | Real.exp (16*(intrinsicDimension (Fintype.card ι) δ prior.support+ell)) <
      posteriorThetaExponentialMoment prior u z} ⊆
      {z | Real.exp (16*intrinsicDimension (Fintype.card ι) δ prior.support+16*ell) ≤
        posteriorThetaExponentialMoment prior u z} := by
    intro z hz
    change Real.exp (16*(intrinsicDimension (Fintype.card ι) δ prior.support+ell)) <
      posteriorThetaExponentialMoment prior u z at hz
    change Real.exp (16*intrinsicDimension (Fintype.card ι) δ prior.support+16*ell) ≤
      posteriorThetaExponentialMoment prior u z
    convert hz.le using 1
    congr 1
    ring
  refine (measureReal_mono hsub).trans
    ((posteriorThetaExponentialMoment_markov prior hδ hu (16*ell)).trans ?_)
  exact Real.exp_le_exp.2 (by linarith)

set_option maxHeartbeats 1000000 in
/-- The covariance trace conclusion at every good point, without an
additional prior-moment hypothesis. -/
theorem posterior_trace_at_good_point (z : EuclideanSpace ℝ ι) {D : ℝ}
    (hgood : posteriorThetaExponentialMoment prior u z ≤ Real.exp (16*D)) :
    operatorTrace (posteriorCovariance prior u z) ≤ 512*D := by
  have hm : Measurable (posteriorTheta prior u z) := by
    unfold posteriorTheta posteriorFluctuation
    fun_prop
  have hΘ : ∀ x, 0 ≤ posteriorTheta prior u z x := by
    intro x
    unfold posteriorTheta
    positivity
  obtain ⟨hI, hmean⟩ := integrable_and_integral_le_of_exp_bound hm hΘ
    (by norm_num : (0 : ℝ) < 1/32) (integrable_posterior_theta_exp prior u z) hgood
  have hnorm := (memLp_posteriorFluctuation prior u z 2).integrable_norm_pow'
  rw [← integral_posteriorFluctuation_norm_sq]
  refine (integral_mono hnorm hI (fun x => ?_)).trans ?_
  · unfold posteriorTheta
    exact le_add_of_nonneg_right (abs_nonneg _)
  · convert hmean using 1
    ring

end SqrtDiffusion.CurrentUpper
