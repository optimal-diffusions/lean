import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCertMeasure
import SqrtDiffusion.Tests.ApproxMoment.V3AntitheticStart

/-!
# `main_upper_v3` with the forward KL program: the fresh-draw budget of an antithetic second moment stage

Retarget of `DirApproxPropMom.lean` (plan: `docs/implementation/T5-v3-kl-chain.md`, Section 1.3).  At a retained history the
nominal point `x`, its anchor and the cache of a second moment stage are fixed: in `main_upper_v3` the cache is the raw evaluation
`m̂_s(z)` and the anchor is `e^{u−s}m̂_s(z)`, both functions of the history; there is **no anchor draw and no anchor exception**.  The
fresh draw of the stage is the direction array `G ∈ (Fin J_cov → E)` of law `Measure.pi (stdGaussian E)`
(`dirApproxV3KLGaussProbes`), read through the antithetic pairs `(G_i, −G_i)`.  With the side conditions

* the exponential moment bound `PosteriorExpMoment prior u x c K` at the tested point (history; supplied by
  `Posterior.forwardMoments_nominal` from the starting moment, `dirKL_nominal_moments`);
* the anchor accuracy `|anchor − m_u(x)| ≤ R` (history; `forwardMoments_nominal`, second conclusion);
* the prescribed returned-estimate errors `covarianceReturnedErrorBoundsA` at the `2 J_cov` probe queries `±G_i` (draw);

a false acceptance (accepted, side conditions, `|A_{u,x}|_F > 11κL`) can only happen on the explicit set
`Tests.approxMomGaussianBadA`, of probability at most `(2^{-p} + 2e^{-J_cov/16}) + κ_p^{-p}` (`dirKLMomBad_measure_le`),
whatever the history: the pointwise bound `δ_σ` demanded by `dirKL_union_flag_le`.  The starting slot uses
`Tests.approxMomV3AStart_gaussian_guarantee` (covariance component only).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
universe u

/-- The absolute constants of the Gaussian exceptional events of the second moment stages: tail exponent `p`, conditioning
constants `C₀`, `rate`, `D`, `B`, radius `R` of the anchor accuracy, tail multiplier `κ_p`, prescribed returned-estimate error
`c_cov √a L`, and the exponents and levels `(c_s, K_s)` of the starting moment and `(c_f, K_f)` of the forward moments. -/
structure DirKLConsts where
  p : ℝ
  C₀ : ℝ
  rate : ℝ
  D : ℝ
  B : ℝ
  R : ℝ
  κp : ℝ
  cCov : ℝ
  cs : ℝ
  Ks : ℝ
  cf : ℝ
  Kf : ℝ

/-- The numerical guards of `approxMomA_gaussian_guarantee` and `approxMomV3AStart_gaussian_guarantee` at the exponent `c` and
level `K` of the exponential moment bound.  They are parameter-level inequalities; none is verified against the schedule here. -/
structure DirKLMomGuards (P : DirApproxParams) (k : DirKLConsts) (c K : ℝ) : Prop where
  hJ : 0 < P.Jcov
  ha : 0 < P.a
  hp : 2 ≤ k.p
  hc : 0 < c
  hrate : 0 ≤ k.rate
  hD : 1 ≤ k.D
  hK1 : 1 ≤ K
  hKD : K ≤ k.C₀ * k.D
  hprec : P.a * k.p ^ 2 * k.D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c k.C₀ k.rate)
  hB : 0 ≤ k.B
  hfloor : Real.exp (-k.B * k.p) ≤ P.a
  hR : 0 ≤ k.R
  hlikelihood : P.a * k.p * k.R ^ 2 ≤ 1 / 4
  hcut : 8 * K / c ≤ k.R ^ 2
  hκp : 1 < k.κp
  hRrad : k.R ≤ Real.sqrt (Posterior.conditioningCoarseRadiusSq
    (Posterior.conditioningRadiusCoefficient c k.C₀ k.rate) k.D k.p)
  hL : 1 ≤ P.L
  hCov : 0 ≤ k.cCov
  hκ : 0 < P.κmom
  hθ : Tests.covarianceTestThetaA P.a k.p c k.C₀ k.rate k.D k.B ≤ 1 / 8
  hE : Tests.covarianceTestAdditiveErrorA k.p k.rate k.cCov P.L ≤ P.κmom * P.L / 4
  hρ : (Tests.approxMomProbeOffset P.a k.p c k.R k.cCov P.L k.κp +
    Tests.approxMomProbeSlope P.a k.p c k.κp * (9 * P.κmom * P.L)) ^ 2 ≤ P.κmom * P.L / 8

/-- The failure probability of the Gaussian exceptional events of one second moment stage (no anchor exception). -/
def dirKLMomBudget (P : DirApproxParams) (k : DirKLConsts) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (-k.p) + 2 * Real.exp (-(P.Jcov : ℝ) / 16)) + ENNReal.ofReal k.κp ^ (-k.p)

section Fiber

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (k : DirKLConsts)

/-- **Localization, anchor and score side conditions of a second moment stage**, on a nominal point `x` at time `u` with
`anchor` and the slot's own direction array `G`. -/
def DirKLMomSide (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c K u : ℝ)
    (x anchor : EuclideanSpace ℝ ι) (G : Fin P.Jcov → EuclideanSpace ℝ ι) : Prop :=
  PosteriorExpMoment prior u x c K ∧ ‖anchor - Channel.posteriorMean prior u x‖ ≤ k.R ∧
    Tests.covarianceReturnedErrorBoundsA prior field u P.a k.cCov P.L x anchor P.Jcov G

/-- **The fresh-draw exceptional set of a second moment stage** at a fixed nominal point (exponent `c`). -/
def dirKLMomBad (c u : ℝ) (x anchor : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov) :
    Set (Fin P.Jcov → EuclideanSpace ℝ ι) :=
  Tests.approxMomGaussianBadA prior u P.a k.p c k.C₀ k.rate k.D k.B k.R k.κp x anchor P.Jcov i₀

/-- The exceptional set when the localization and anchor conditions hold at the tested point, and the empty set otherwise. -/
def dirKLMomBadOrEmpty (c K u : ℝ) (x anchor : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov) :
    Set (Fin P.Jcov → EuclideanSpace ℝ ι) :=
  if PosteriorExpMoment prior u x c K ∧ ‖anchor - Channel.posteriorMean prior u x‖ ≤ k.R then
    dirKLMomBad prior P k c u x anchor i₀ else ∅

variable {prior P k}

/-- **Soundness off the exceptional set.**  A draw `G` of a second moment stage at a nominal point `x` (time
`u = s + log v`, `1 ≤ v ≤ 2`) with anchor and cache, which accepts, satisfies the returned-error bounds and violates the
conclusion `|A_{u,x}|_F ≤ 11κL`, lies in `dirKLMomBad`. -/
theorem dirKL_mom_flag_subset {c K : ℝ} (hG : DirKLMomGuards P k c K)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (s v u : ℝ) (hu : u = s + Real.log v) (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (x anchor cache : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov)
    (hloc : PosteriorExpMoment prior u x c K) (hanc : ‖anchor - Channel.posteriorMean prior u x‖ ≤ k.R)
    (G : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hacc : Tests.approxMomStatisticA field s v P.a x anchor cache P.Jcov i₀ G ≤ P.κmom * P.L)
    (hret : Tests.covarianceReturnedErrorBoundsA prior field u P.a k.cCov P.L x anchor P.Jcov G)
    (hnot : ¬ Tests.approxMomTarget prior s v cache x ≤ 11 * (P.κmom * P.L)) :
    G ∈ dirKLMomBad prior P k c u x anchor i₀ := by
  subst hu
  by_contra hg
  have hanc' : ‖anchor - Channel.posteriorMean prior (s + Real.log v) x‖ ≤ Real.sqrt
      (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c k.C₀ k.rate) k.D k.p) :=
    hanc.trans hG.hRrad
  have hguar := (Tests.approxMomA_gaussian_guarantee prior field s v P.a k.p c K k.C₀ k.rate k.D k.B
    k.R k.κp k.cCov P.κmom P.L x anchor cache hv1 hv2 hG.ha hG.hp hG.hc hG.hrate hG.hD hG.hK1 hG.hKD
    hloc.1 hloc.2 hG.hprec hG.hB hG.hfloor hanc' hG.hR hG.hlikelihood hG.hcut hG.hκp hanc P.Jcov hG.hJ i₀
    hG.hL hG.hCov hG.hκ hG.hθ hG.hE hG.hρ).2 G hg hret
  exact hnot (hguar.1 hacc)

/-- **Starting point.**  A draw that accepts (`Ŝ_cov ≤ κL`), satisfies the returned-error bounds and violates `|C_s(z)|_F ≤ 3κL`
lies in the exceptional set `covarianceGaussianBadA` (probability at most `2^{-p} + 2e^{-J_cov/16}`); the anchor is the
cache, `|cache − m_s(z)| ≤ R`. -/
theorem dirKL_start_flag_subset {c K : ℝ} (hG : DirKLMomGuards P k c K)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hloc : PosteriorExpMoment prior s z c K) (hanc : ‖cache - Channel.posteriorMean prior s z‖ ≤ k.R)
    (G : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hacc : Tests.covarianceEstimateStatisticA field s P.a z cache P.Jcov G ≤ P.κmom * P.L)
    (hret : Tests.covarianceReturnedErrorBoundsA prior field s P.a k.cCov P.L z cache P.Jcov G)
    (hnot : ¬ Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (P.κmom * P.L)) :
    G ∈ Tests.covarianceGaussianBadA prior s P.a k.p c k.C₀ k.rate k.D k.B z cache P.Jcov := by
  by_contra hg
  have hanc' : ‖cache - Channel.posteriorMean prior s z‖ ≤ Real.sqrt
      (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c k.C₀ k.rate) k.D k.p) :=
    hanc.trans hG.hRrad
  have hguar := Tests.approxMomV3AStart_gaussian_guarantee prior field s P.a k.p c K k.C₀ k.rate k.D k.B
    k.cCov P.κmom P.L k.R z cache hG.ha hG.hp hG.hc hG.hrate hG.hD hG.hK1 hG.hKD hloc.1 hloc.2 hG.hprec
    hG.hB hG.hfloor hanc hanc' P.Jcov hG.hJ hG.hL hG.hCov hG.hκ hG.hθ hG.hE
  have := (hguar.2 G hg hret).1 hacc
  exact hnot (by linarith [this.1])

/-- **Mass of the exceptional set**: at most `(2^{-p} + 2e^{-J_cov/16}) + κ_p^{-p}` whatever the nominal point (under the
exponential moment bound and the anchor accuracy at it). -/
theorem dirKLMomBad_measure_le {c K : ℝ} (hG : DirKLMomGuards P k c K) (u : ℝ)
    (x anchor : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov)
    (hloc : PosteriorExpMoment prior u x c K) (hanc : ‖anchor - Channel.posteriorMean prior u x‖ ≤ k.R) :
    dirApproxV3KLGaussProbes ι P.Jcov (dirKLMomBad prior P k c u x anchor i₀) ≤ dirKLMomBudget P k := by
  have hanc' : ‖anchor - Channel.posteriorMean prior u x‖ ≤ Real.sqrt
      (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c k.C₀ k.rate) k.D k.p) :=
    hanc.trans hG.hRrad
  exact Tests.approxMomGaussianBadA_measure_le prior u P.a k.p c K k.C₀ k.rate k.D k.B k.R k.κp x anchor
    hG.ha hG.hp hG.hc hG.hrate hG.hD hG.hK1 hG.hKD hloc.1 hloc.2 hG.hprec hG.hB hG.hfloor hanc' hG.hR
    hG.hlikelihood hG.hcut hG.hκp hanc P.Jcov hG.hJ i₀

theorem dirKLMomBadOrEmpty_measure_le {c K : ℝ} (hG : DirKLMomGuards P k c K) (u : ℝ)
    (x anchor : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov) :
    dirApproxV3KLGaussProbes ι P.Jcov (dirKLMomBadOrEmpty prior P k c K u x anchor i₀) ≤ dirKLMomBudget P k := by
  unfold dirKLMomBadOrEmpty
  split_ifs with hloc
  · exact dirKLMomBad_measure_le hG u x anchor i₀ hloc.1 hloc.2
  · simp

theorem dirKLMomBadOrEmpty_of_mem {c K u : ℝ} {x anchor : EuclideanSpace ℝ ι} {i₀ : Fin P.Jcov}
    {G : Fin P.Jcov → EuclideanSpace ℝ ι} (hloc : PosteriorExpMoment prior u x c K)
    (hanc : ‖anchor - Channel.posteriorMean prior u x‖ ≤ k.R) (hg : G ∈ dirKLMomBad prior P k c u x anchor i₀) :
    G ∈ dirKLMomBadOrEmpty prior P k c K u x anchor i₀ := by
  unfold dirKLMomBadOrEmpty
  simp only [hloc, hanc, and_self, ↓reduceIte]
  exact hg

/-- The starting-point exceptional set has mass at most `2^{-p} + 2e^{-J_cov/16}` (so at most `dirKLMomBudget`). -/
theorem dirKLStartBad_measure_le {c K : ℝ} (hG : DirKLMomGuards P k c K) (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hloc : PosteriorExpMoment prior s z c K) (hanc : ‖cache - Channel.posteriorMean prior s z‖ ≤ k.R) :
    dirApproxV3KLGaussProbes ι P.Jcov (Tests.covarianceGaussianBadA prior s P.a k.p c k.C₀ k.rate k.D k.B z cache
      P.Jcov) ≤ dirKLMomBudget P k := by
  have hanc' : ‖cache - Channel.posteriorMean prior s z‖ ≤ Real.sqrt
      (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c k.C₀ k.rate) k.D k.p) :=
    hanc.trans hG.hRrad
  have := Tests.covarianceGaussianBadA_measure_le prior s P.a k.p c K k.C₀ k.rate k.D z cache hG.ha hG.hp hG.hc
    hG.hrate hG.hD hG.hK1 hG.hKD hloc.1 hloc.2 hG.hprec k.B hG.hB hG.hfloor hanc' P.Jcov hG.hJ
  exact this.trans le_self_add

end Fiber

end SqrtDiffusion.Algorithm.DirectApprox
