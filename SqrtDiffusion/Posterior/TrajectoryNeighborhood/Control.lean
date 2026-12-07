import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Bridge

/-!
# Trajectory neighbourhood, part (a)/(b) at one time: hull control for `H_u`

Assembly of `HullInterpolation` (M3: tested points to the interpolation lemma, common centre) and
`TiltedHullControl` (M4: Euler-offset tilt) for the likelihood `H_u = hullLikelihood`.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]

/-- The uniform KL threshold for the fixed sector constant `K = 2` and cap `σ₀ = 2/5`.  Every
coefficient family of this module (the hull coefficients, their radial rescalings by `χ` with
`|χ - 1| ≤ 1/30`, and the nearby real vectors of the analyticity domain) lies in this sector and
cap. -/
def trajKLThreshold : ℝ := interpolationUniformKLThreshold 2 (2 / 5)

theorem trajKLThreshold_pos : 0 < trajKLThreshold :=
  interpolationUniformKLThreshold_pos (by norm_num) (by norm_num)

theorem trajKLThreshold_le_half : trajKLThreshold ≤ 1 / 2 :=
  interpolationUniformKLThreshold_le_half _ _

/-- **Hypotheses at the tested points.**  Tested nominal points `(u_i, x_i)` (the auxiliary points
of the update, all at the Euler look-ahead time), relative to the starting point `(s,z)`:
times `u_i ≥ s`; covariances `|C_{u_i}(x_i)|_F ≤ L` at every tested point and at `(s,z)`; the
exponential moment bound `eq:exp-moment` (exponent `θ`, bound `e^D`) at every tested point and at
`(s,z)`; scale factors `e^{u_i-s} ≤ V`; displacements `|x_i - Z^E(u_i)| ≤ δ`; and the reverse KL sum
`∑_i KL(ν_{s,z} ‖ ν_{u_i,x_i})` at most `trajKLThreshold` (the manuscript's
`KL ≲ 𝔏₂^{-1}` with `n ≲_log 1`). -/
structure TrajectoryTested (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (L θ D V δ : ℝ) : Prop where
  time_ge : ∀ i, s ≤ u i
  one_le_L : 1 ≤ L
  theta_pos : 0 < θ
  theta_le_one : θ ≤ 1
  one_le_D : 1 ≤ D
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L
  cov_tested : ∀ i, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (u i) (x i))) ≤ L
  exp_start : PosteriorExpMoment prior s z θ D
  exp_tested : ∀ i, PosteriorExpMoment prior (u i) (x i) θ D
  scale : ∀ i, Real.exp (u i - s) ≤ V
  disp : ∀ i, ‖channelPosteriorPairDisplacement prior s (u i) z (x i)‖ ≤ δ
  kl : ∑ i, InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i)) ≤ ENNReal.ofReal trajKLThreshold

/-- The common-centre exponent `θ' = 2θ/5` of `eq:common-exp-moment`. -/
def trajExpExponent (θ : ℝ) : ℝ := 2 * θ / 5

/-- The common-centre bound `D' = D + θ' B` of `eq:common-exp-moment`. -/
def trajExpBound (L θ D V δ : ℝ) : ℝ :=
  D + trajExpExponent θ *
    commonCentreOffset trajKLThreshold L θ D (commonCentreWidth trajKLThreshold L V δ)

theorem trajExpBound_ge {L θ D V δ : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    D ≤ trajExpBound L θ D V δ := by
  have hB := commonCentreOffset_nonneg (θ := θ) (D := D)
    (W := commonCentreWidth trajKLThreshold L V δ) trajKLThreshold_pos.le hL
  have : 0 ≤ trajExpExponent θ := by unfold trajExpExponent; positivity
  unfold trajExpBound
  nlinarith [mul_nonneg this hB]

variable {prior}
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L θ D V δ : ℝ}

theorem TrajectoryTested.toTestedHyp (h : TrajectoryTested prior s z u x L θ D V δ) :
    PosteriorTestedHyp prior s z Finset.univ u x L trajKLThreshold :=
  { time_ge := fun i _ => h.time_ge i
    L_nonneg := by linarith [h.one_le_L]
    cov_start := h.cov_start
    cov_tested := fun i _ => h.cov_tested i
    J_nonneg := trajKLThreshold_pos.le
    J_le_half := trajKLThreshold_le_half
    kl_le := h.kl }

theorem TrajectoryTested.theta_exp_pos (h : TrajectoryTested prior s z u x L θ D V δ) :
    0 < trajExpExponent θ := by
  have := h.theta_pos; unfold trajExpExponent; positivity

theorem TrajectoryTested.theta_exp_le_one (h : TrajectoryTested prior s z u x L θ D V δ) :
    trajExpExponent θ ≤ 1 := by
  have := h.theta_le_one; unfold trajExpExponent; linarith

theorem TrajectoryTested.one_le_expBound (h : TrajectoryTested prior s z u x L θ D V δ) :
    1 ≤ trajExpBound L θ D V δ :=
  h.one_le_D.trans (trajExpBound_ge h.theta_pos (by linarith [h.one_le_L]))

/-- **`eq:common-exp-moment`** for the tested family, in the form used by `TiltedHullControl`:
centre `m_s`, residual `r_s`, exponent `θ' = 2θ/5`, bound `e^{D'}`, under `ν_{s,z}` and under every
tested posterior. -/
theorem TrajectoryTested.common_exp (h : TrajectoryTested prior s z u x L θ D V δ) :
    (Integrable (fun y => Real.exp (trajExpExponent θ * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior s z) ∧
      (∫ y, Real.exp (trajExpExponent θ * channelExpMomentStatistic prior s z y)
        ∂Channel.posterior prior s z) ≤ Real.exp (trajExpBound L θ D V δ)) ∧
    ∀ i, Integrable (fun y => Real.exp (trajExpExponent θ * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior (u i) (x i)) ∧
      (∫ y, Real.exp (trajExpExponent θ * channelExpMomentStatistic prior s z y)
        ∂Channel.posterior prior (u i) (x i)) ≤ Real.exp (trajExpBound L θ D V δ) := by
  have := h.toTestedHyp.common_exp_moment_family h.theta_pos h.theta_le_one
    (by linarith [h.one_le_D]) h.exp_start (fun i _ => h.exp_tested i) (fun i _ => h.scale i)
    (fun i _ => h.disp i)
  exact ⟨this.1, fun i => this.2 i (Finset.mem_univ i)⟩

/-- Admissible hull coefficients at one time: non-negative real parts, imaginary parts at most the
real parts, total weight of norm at most `2001/6000 < 1/2` (so `∑ Re σ_i ≤ 2001/6000`), and the
Euler-offset coefficient of norm at most `cbar`. -/
structure HullCoefficients (σ : κ → ℂ) (c : ℂ) (cbar : ℝ) : Prop where
  re_nonneg : ∀ i, 0 ≤ (σ i).re
  im_le : ∀ i, |(σ i).im| ≤ (σ i).re
  mass : ‖∑ i, σ i‖ ≤ 2001 / 6000
  c_le : ‖c‖ ≤ cbar

theorem HullCoefficients.sum_re_le {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (h : HullCoefficients σ c cbar) :
    ∑ i, (σ i).re ≤ 2001 / 6000 := by
  have h1 : ∑ i, (σ i).re = (∑ i, σ i).re := by simp [Complex.re_sum]
  rw [h1]
  exact (Complex.re_le_norm _).trans h.mass

theorem TrajectoryTested.interpolationRegime (h : TrajectoryTested prior s z u x L θ D V δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar) :
    InterpolationRegime (Channel.posterior prior s z) Finset.univ σ
      (fun i => Channel.posterior prior (u i) (x i)) 2 (2 / 5) :=
  { absolutelyContinuous := fun i _ => posterior_absolutelyContinuous_posterior prior s (u i) z (x i)
    K_nonneg := by norm_num
    cap := by norm_num
    re_nonneg := fun i _ => hσ.re_nonneg i
    im_le := fun i _ => (hσ.im_le i).trans (by linarith [hσ.re_nonneg i])
    mass_le := by simpa using hσ.sum_re_le.trans (by norm_num)
    kl_small := h.kl }

theorem TrajectoryTested.interpolationHyp (h : TrajectoryTested prior s z u x L θ D V δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar) :
    PosteriorInterpolationHyp prior s z Finset.univ u x σ 2 (2 / 5) L :=
  { time_ge := fun i _ => h.time_ge i
    K_nonneg := by norm_num
    cap := by norm_num
    re_nonneg := fun i _ => hσ.re_nonneg i
    im_le := fun i _ => (hσ.im_le i).trans (by linarith [hσ.re_nonneg i])
    mass_le := by simpa using hσ.sum_re_le.trans (by norm_num)
    L_nonneg := by linarith [h.one_le_L]
    cov_start := h.cov_start
    cov_tested := fun i _ => h.cov_tested i
    kl_small := h.kl }

end SqrtDiffusion.Posterior
