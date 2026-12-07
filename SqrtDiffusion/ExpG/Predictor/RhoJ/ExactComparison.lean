import SqrtDiffusion.Predictor.RhoJ.ExactComparison
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoRowChordControl
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseJeffreysBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartCovarianceBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.ExpG.Parameters.CoarseWeightedRadialBudget
import SqrtDiffusion.ExpG.Posterior.ConvexResidualMoment
import SqrtDiffusion.ExpG.Posterior.HellingerCommonCentre
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.RealHullJeffreys
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAllAuxiliaryCoefficient
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliaryInjectivity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegmentChangeOfVariables
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegmentDensity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySegmentDomination
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseAuxiliarySignedTraceBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCandidateDensity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCandidatePushforward
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCanonicalJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCompleteTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexCorrection
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexDerivativeBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexFieldDerivative
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexJacobianInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexTraceBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseComplexTraceData
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseDensityRemainder
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFiniteContraction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusPrefix
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullAbsoluteMoments
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseInjectivity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseSignedDensity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTimeJacobian
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoRowChordControl
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoRowFamily
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoRowSecant
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartChord
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartChordDerivative
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartChordMoments
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCoefficientRecurrence
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCoefficientStability
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartContinuationRebase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCovarianceCore
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartMomentInputs
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartOffsetStartup
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartSecant
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartSecantReal
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseVectorTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseWeightedKL
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Predictor.RhoJ.ExactCoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-!
# The exact-score comparison construction at `ρ_J` (`prop:approximate-exact-counterpart`)

The direct exact-score recurrence of `eq:direct-picard-update`, with auxiliary points formed with
`ρ_J = 1 + c_ρ/J` (`rhoJ cρ J`), under the certificate hypotheses `RhoGood` at the starting point,
the Euler look-ahead point and the auxiliary points of the first `m` rows.  `S` is a measurable set
of such starting points and `μ ≤ q_s` a restricted measure of starting points.

* `rhoJ_comparison_domination` (part (a)): the images of `μ.restrict S` under the Euler look-ahead
  map, every auxiliary-point map, its segment to the Euler look-ahead point, and every candidate
  value at a real time are bounded by an explicit constant multiple of `q_u`.
* `rhoJ_comparison_posterior` (part (b)): covariance on the ellipses `E_{ρ_J}(I_ι)`, covariance and
  exponential moment at real times, auxiliary displacement and scaled coefficient bounds.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution Posterior Parameters Predictor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (cρ : ℝ) [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (m : ℕ) (hm : m≤J)
variable (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
  (hSg : ∀ x ∈ S, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 x m)
variable (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ ≤ Channel.outputLaw prior s)

variable (ϑ) in
/-- The distortion budget of the Euler look-ahead map, from the starting covariance and trace
(`trace ≤ 16 d₁/ϑ` at the exponent `ϑ`). -/
def eulerLookaheadBudget (h d1 L : ℝ) : ℝ := (Real.exp (3*h)-1)^2/2*(16*d1/ϑ+9*(12*L)^2)

include p h3 in
theorem eulerLookaheadBudget_le_one : eulerLookaheadBudget ϑ h d1 L ≤ 1 := by
  have hh := p.step_pos
  have hb8 := p.b_large
  have hθ := p.theta_pos
  have hlo : 1 / 1000000 ≤ ϑ := by have := p.theta_lo; unfold thetaLo at this; linarith
  have hinv : 1/ϑ ≤ 1000000 := by rw [div_le_iff₀ hθ]; linarith
  have hb5 : (32768:ℝ) ≤ b^5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) (hb8.trans' (by norm_num) : 8 ≤ b) 5
    norm_num at this
    linarith
  have hb4 : (4096:ℝ) ≤ b^4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) (hb8.trans' (by norm_num) : 8 ≤ b) 4
    norm_num at this
    linarith
  have hb5' : (800000000:ℝ) * 100 ≤ b^5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 800000000) hb8 5
    have h1 : (800000000:ℝ) ≤ (800000000:ℝ)^5 := by norm_num
    linarith
  have hbp := p.b_pos
  have hL := p.tolerance_pos
  have hexp : Real.exp (3*h) - 1 ≤ 2*(3*h) := by
    refine Posterior.exp_sub_one_le_two_mul (by linarith) ?_
    linarith [Real.log_two_lt_d9]
  have h0 : 0 ≤ Real.exp (3*h) - 1 := by linarith [Real.one_le_exp (by linarith : 0 ≤ 3*h)]
  have hsq : (Real.exp (3*h)-1)^2 ≤ 36*h^2 := by
    have := pow_le_pow_left₀ h0 hexp 2
    nlinarith
  have hd := p.step_square
  have hhL := p.product
  have hd1 := p.intrinsic
  unfold eulerLookaheadBudget
  have hq : 0 ≤ 16*d1/ϑ+9*(12*L)^2 := by positivity
  have hdd : 16*d1/ϑ ≤ 16000000*d1 := by
    have : 16*d1/ϑ = 16*d1*(1/ϑ) := by ring
    rw [this]
    nlinarith
  calc (Real.exp (3*h)-1)^2/2*(16*d1/ϑ+9*(12*L)^2)
      ≤ (36*h^2)/2*(16*d1/ϑ+9*(12*L)^2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by norm_num)) hq
    _ ≤ (36*h^2)/2*(16000000*d1+9*(12*L)^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = 288000000*(h^2*d1)+ 23328*(h*L)^2 := by ring
    _ ≤ 288000000*(1/b^5)+23328*(1/b^4)^2 := by
        rw [hhL]
        have := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 288000000)
        simp only [one_div, inv_pow] at this ⊢
        nlinarith
    _ ≤ 1 := by
        have h1 : 1/b^5 ≤ 1/(800000000*100) := one_div_le_one_div_of_le (by norm_num) hb5'
        have h2 : 1/b^4 ≤ 1/4096 := one_div_le_one_div_of_le (by norm_num) hb4
        have h3' : (1/b^4)^2 ≤ (1/4096)^2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        nlinarith

include hprior p h3 hC heps hepsL hm hS hSg hμ

/-- **Domination of the exact-score nominal points** (`prop:approximate-exact-counterpart`(a), at
`ρ_J`).  Before any test at the new point, the restricted law of the point is at most a constant
multiple of `q_u`: at the Euler look-ahead point, at the auxiliary points and on their segments from
the Euler look-ahead point, and at the candidate values at real times. -/
theorem rhoJ_comparison_domination :
    (μ.restrict S).map (eulerMap prior s (3*h)) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (s+3*h) ∧
    (∀ k : Fin J, k.val ≤ m → ∀ a : HullIndex J, ∀ θ ∈ Icc (0:ℝ) 1,
      (μ.restrict S).map (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ) ≤
        ENNReal.ofReal (Real.exp (3/2)) • Channel.outputLaw prior (s+3*h)) ∧
    (∀ k : Fin J, k.val ≤ m → ∀ u ∈ Icc s (s+h),
      (μ.restrict S).map (canonicalCoarsePicard prior hJ s h (k.val+1) u) ≤
        ENNReal.ofReal (Real.exp (lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*
          coarseTrajectoryQ J b/h)*(u-s)+1)) • Channel.outputLaw prior u) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  refine ⟨?_, ?_, ?_⟩
  · have hb := Oracle.eulerMap_pushforward_le prior hp s (3*h) (by linarith [p.step_pos]) hS hμ
      (B := eulerLookaheadBudget ϑ h d1 L) ?_
    · refine hb.trans ?_
      refine Measure.le_iff.2 fun B hB => ?_
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (eulerLookaheadBudget_le_one h Cstar L b d1 p h3))) _
    · intro x hx
      have hg := hSg x hx
      have htr := posteriorTrace_le_of_nominalMoment prior hg.theta_pos hg.exp_start
      have hf : frobeniusSq (channelCovMat prior s x) ≤ 9*(12*L)^2 := by
        have h0 : 0 ≤ frobeniusSq (channelCovMat prior s x) := by unfold frobeniusSq; positivity
        have h1 := Real.sq_sqrt h0
        have h2 := Real.sqrt_nonneg (frobeniusSq (channelCovMat prior s x))
        have h3' : Real.sqrt (frobeniusSq (channelCovMat prior s x)) ≤ 12*L := hg.cov_start
        nlinarith
      unfold eulerLookaheadBudget
      refine mul_le_mul_of_nonneg_left (add_le_add htr ?_) (by positivity)
      linarith
  · intro k hk a θ hθ
    have hf := measurable_coarseAuxiliarySegment cρ prior hp hJ s h Cstar (k,a) θ
    have h1 : (μ.restrict S).map (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ) ≤
        ((Channel.outputLaw prior s).restrict S).map
          (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ) :=
      Measure.map_mono (Measure.restrict_mono (subset_refl S) hμ) hf
    exact h1.trans (coarseAuxiliarySegment_kept_outputLaw_le cρ prior hprior hJ s h Cstar eps L b d1
      p h3 hC heps hepsL m hm S hS hSg k hk a θ hθ)
  · intro k hk u hu
    exact coarseCandidate_pushforward_carrier cρ prior hprior hJ s h Cstar eps L b d1 p h3 hC heps
      hepsL m hm k hk u hu hS hSg μ hμ


omit hprior hS hSg hμ in
/-- **Posterior bounds along the exact-score iterates** (`prop:approximate-exact-counterpart`(b),
at `ρ_J`), at a starting point `x` with the certificates `RhoGood` for the first `m` rows: for every
iterate `n ≤ m`,

* the covariance of the analytic extension of `Z^{[n]}` from each panel is bounded by `632 · 12 L`
  at every point of the Bernstein ellipse `E_{ρ_J}(I_ι)` (`panelEllipse … (rhoJ cρ J)`);
* the covariance at real times is bounded by `7584 L`, and the exponential moment bound holds;

and for every auxiliary point of row `k ≤ m`, the displacement from the Euler look-ahead point is at
most `δ = coarseTrajectoryDelta J b h L Cstar` (`≲_log h √(L/𝔏₂)`), every scaled Chebyshev
coefficient being bounded through `ρ_J^r ‖c_{ι,r}‖ ≤ 54 · coarseTrajectoryFieldBound J b L`. -/
theorem rhoJ_comparison_posterior (x : EuclideanSpace ℝ ι)
    (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 x m) :
    (∀ n : ℕ, n ≤ m → ∀ q : Fin J, ∀ u : ℂ,
      u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ)
        (rhoJ cρ J) →
      complexFrobeniusNorm (coarseHullCovariance cρ prior J s h Cstar x
        (coarsePriorCoefficient prior hJ s h x n) q u) ≤ 632*(12*L)) ∧
    (∀ n : ℕ, n ≤ m → ∀ q : Fin J, ∀ t : ℝ, t ∈ directCoarsePanel J s h q →
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
        (canonicalCoarsePicard prior hJ s h n t x))) ≤ 7584*L) ∧
    (∀ n : ℕ, n ≤ m → ∀ q : Fin J, ∀ t : ℝ, t ∈ directCoarsePanel J s h q →
      PosteriorExpMoment prior t (canonicalCoarsePicard prior hJ s h n t x) ((ϑ/60))
        (3*(coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4)+
          (4/3*coarseContractionFirstBound (J := J) h b L)^2)) ∧
    (∀ k : Fin J, k.val ≤ m → ∀ a : HullIndex J,
      ‖coarseAuxPerturbation cρ prior hJ s h Cstar (k,a) x‖ ≤ coarseTrajectoryDelta J b h L Cstar) ∧
    (∀ n : ℕ, n ≤ m → ∀ q r : Fin J,
      (rhoJ cρ J)^r.val * ‖coarsePicardCoefficient prior hJ s h x n q r‖ ≤
        54*coarseTrajectoryFieldBound J b L) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hfam := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 x m hg p h3 hC
    heps hepsL hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn q u hu
    exact coarseHullCovariance_norm_le cρ prior J s h Cstar x (coarsePriorCoefficient prior hJ s h x n)
      q (by omega) p.step_pos h3 hC (hfam n hn) p.tilt_guard hu
  · intro n hn q t ht
    exact coarseTrajectory_prefix_covariance cρ prior hJ s h Cstar eps L b d1 x m hg p h3 hC heps
      hepsL hm n hn q ht
  · intro n hn q t ht
    exact coarseTrajectory_prefix_real_moment cρ prior hJ s h Cstar eps L b d1 x m hg p h3 hC heps
      hepsL hm n hn q ht
  · intro k hk a
    exact coarseAuxPerturbation_prefix_norm cρ prior hJ s h Cstar eps L b d1 x m hg p h3 hC heps
      hepsL hm k hk a
  · intro n hn q r
    exact coarsePicardCoefficient_bound cρ prior hJ s h x Cstar b d1 L p h3 hC n (hfam n hn) q r


omit hS hSg hμ in
/-- The remaining two bounds of `eq:scaled-coefficient-bounds` for the auxiliary displacement
`Δ = h β_g` and its segments `θ Δ`, `0 ≤ θ ≤ 1` (the hypotheses of `lem:perturbed-euler-density`):
`|D_x Δ|_F ≤ 1/4` and `|r_s · Δ - tr D_x Δ| ≤ 1/2`, with `r_s = x - m_s(x)`. -/
theorem rhoJ_comparison_distortion (x : EuclideanSpace ℝ ι)
    (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 x m) :
    ∀ k : Fin J, k.val ≤ m → ∀ a : HullIndex J, ∀ θ ∈ Icc (0:ℝ) 1,
      Real.sqrt (clmFrobeniusSq (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) x)) ≤ 1/4 ∧
      |inner ℝ (x - Channel.posteriorMean prior s x)
          (θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k,a) x) -
        Channel.operatorTrace (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) x)| ≤ 1/2 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  intro k hk a θ hθ
  exact ⟨(coarseAuxiliarySegment_derivative_small cρ prior hJ s h Cstar eps L b d1 x m hg p h3 hC
      heps hepsL hm k hk a hθ).1,
    coarseAuxSegmentPerturbation_signedTrace_abs_le_half cρ prior hJ s h Cstar eps L b d1 x m hg p
      h3 hC heps hepsL hp hm k hk a hθ⟩

end SqrtDiffusion.RhoJ.ExpG

