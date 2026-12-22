import SqrtDiffusion.Channel.NovemberOccupationMarginal
import SqrtDiffusion.Posterior.ChannelPosteriorKL

/-! The exactly normalized noisier posterior in the November covariance
occupation appendix and its actual finite KL potential on arbitrary priors. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Channel.Occupation
variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

def H (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z : V) :=
  Matrix.trace (channelCovarianceMatrix π u z)
def chi (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z x : V) :=
  ‖posteriorFluctuation π u z x‖^2/2-⟪z-posteriorMean π u z,posteriorFluctuation π u z x⟫
def noisier (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z : V) (ε : ℝ) : Measure V :=
  posterior π (u+Real.log (Real.sqrt (1-ε))) (Real.sqrt (1-ε) • z)
def partition (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z : V) (ε : ℝ) :=
  ∫ x,Real.exp (ε*chi π u z x) ∂posterior π u z
def potential (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z : V) (ε : ℝ) :=
  H π u z/2-(InformationTheory.klDiv (posterior π u z) (noisier π u z ε)).toReal/ε

/-- By scaling both the observation and the signal, the noisier law has
exactly likelihood precision 1-ε at the original (u,z). -/
theorem noisier_unnormalized (u ε : ℝ) (hε : ε < 1) (z x : V) :
    quadraticWeight (Real.exp (u+Real.log (Real.sqrt (1-ε)))) (Real.sqrt (1-ε) • z) x =
    Real.exp (-(1-ε)*‖z-Real.exp u • x‖^2/2) := by
  let v := Real.sqrt (1-ε)
  have hv : 0 < v := Real.sqrt_pos.mpr (sub_pos.mpr hε)
  unfold quadraticWeight
  rw [Real.exp_add,Real.exp_log hv]
  change Real.exp (-‖v • z - (Real.exp u*v) • x‖^2/2) = _
  rw [mul_comm (Real.exp u) v,mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,show v^2 = 1-ε from Real.sq_sqrt (sub_nonneg.mpr hε.le)]
  congr 1; ring

private theorem noisier_exponent (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z : V)
    {ε : ℝ} (hε : ε < 1) :
    let v := Real.sqrt (1-ε)
    channelEulerTiltExponent π u ((u+Real.log v)-u) z (channelPosteriorPairDisplacement π u (u+Real.log v) z (v • z)) =
      fun x => ε*chi π u z x := by
  let v := Real.sqrt (1-ε)
  have hv : 0 < v := Real.sqrt_pos.mpr (sub_pos.mpr hε)
  have he : Real.exp ((u+Real.log v)-u) = v := by rw [add_sub_cancel_left,Real.exp_log hv]
  have hsq : v^2 = 1-ε := Real.sq_sqrt (sub_nonneg.mpr hε.le)
  have hΔ : channelPosteriorPairDisplacement π u (u+Real.log v) z (v • z) =
      (v-1) • (z-posteriorMean π u z) := by unfold channelPosteriorPairDisplacement; rw [he]; module
  dsimp only
  change channelEulerTiltExponent π u ((u+Real.log v)-u) z (channelPosteriorPairDisplacement π u (u+Real.log v) z (v • z)) = _
  rw [hΔ]
  funext x
  unfold channelEulerTiltExponent channelEulerExponent chi
  rw [he,smul_smul,← add_smul,show v-1+v*(v-1) = -ε from by nlinarith only [hsq],
    inner_smul_left, hsq]
  simp only [RCLike.conj_to_real]
  ring

theorem noisier_eq_tilted (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z : V)
    {ε : ℝ} (hε : ε < 1) :
    noisier π u z ε = (posterior π u z).tilted (fun x => ε*chi π u z x) := by
  unfold noisier; rw [posterior_pair_eq_tilted, noisier_exponent π u z hε]

theorem integral_chi (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z : V) :
    (∫ x,chi π u z x ∂posterior π u z) = H π u z/2 := by
  have hu := (memLp_posteriorFluctuation π u z 2).integrable (by norm_num)
  have hu' := (memLp_posteriorFluctuation π u z 2).integrable_norm_pow'
  unfold chi H
  rw [integral_sub (hu'.div_const _) (hu.const_inner _),integral_div,integral_inner hu,
    integral_posteriorFluctuation,inner_zero_right,sub_zero,posteriorTrace_eq_centered_secondMoment]

/-- The normalizer correction is exact, and the divergence really is
finite: no `toReal ∞=0` convention is used to create a potential. -/
theorem noisier_finite_KL (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z : V)
    {ε : ℝ} (hε : ε < 1) :
    InformationTheory.klDiv (posterior π u z) (noisier π u z ε) ≠ ∞ ∧
    (InformationTheory.klDiv (posterior π u z) (noisier π u z ε)).toReal =
      Real.log (partition π u z ε)-ε*H π u z/2 := by
  refine ⟨klDiv_posterior_pair_ne_top π _ _ _ _, ?_⟩
  unfold noisier partition
  rw [toReal_klDiv_posterior_pair, noisier_exponent π u z hε, integral_const_mul,integral_chi]
  ring

theorem potential_formula_sign (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) (z : V)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    potential π u z ε = H π u z-Real.log (partition π u z ε)/ε ∧
      potential π u z ε ≤ H π u z/2 := by
  constructor
  · unfold potential
    rw [(noisier_finite_KL π u z hε1).2]
    field_simp [hε.ne']; ring
  · unfold potential
    exact sub_le_self _ (div_nonneg ENNReal.toReal_nonneg hε.le)

end SqrtDiffusion.Channel.Occupation
