import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropRounds
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxV3KLCertTransfer
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxPropRounds
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseStartupResidual
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Bounds
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Covariance
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Guards
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Package
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Startup
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResAnalytic
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResCoarse
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResNodal
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResProgram
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResStartup

/-!
# `main_upper_v3` with the forward KL program: the deterministic induction over the Picard rounds

Retarget of `DirApproxPropRounds.lean` (plan: `docs/implementation/T5-v3-kl-chain.md`, Section 1.4).  The auxiliary displacement
(`dirProp_auxShift_le`), the one-step data bound (`dirProp_round_shift_le`), the coefficient arrays `dirPropArr` and the hull identity
`dirProp_prev_eq_hull` of the v2 file are reused unchanged: none mentions Jeffreys.  Only the base case and the step of the induction
used `hmixed` (the Jeffreys bound at the Euler point); here `hKL` is the forward KL certificate
`KL(ν_{s,z} ‖ ν_{s+3h,Z^E(u₊)}) ≤ k₀`, through `dirKL_positiveTested_of_scale_tested` (exponent `ϑ`, level `16 𝔡₁`; the level is generic
through `CoarseTrajectoryScale.rescale_level`, see `T5-exp-generic.md`).  The moments at the auxiliary points `hexp` are discharged by the caller with
`dirKL_aux_moment_preserving` (displacement `r` of `dirProp_round_shift_le`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes

section Induction

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)

include p in
/-- **The induction over the rounds** (deterministic).  Let `F k` be the field of round `k` (the realized
estimates) and `prev k` its previous iterate (`prev 0` the computed Euler curve, `prev (k+1)` the update of
round `k`).  Suppose

* the starting test, the Euler look-ahead test and the mixed-time test accepted with their soundness conclusions
  (`|C_s(z)|_F ≤ 3κL`, cache error `E_c`, `|A|_F ≤ 11κL` at the Euler point, `J ≤ j₀`), with the exponential
  moment bounds at `(s,z)` and at the Euler point;
* for every round `k < K` the auxiliary tests of `arr (k+1)` accepted (`|A|_F ≤ 11κL` at its `2 J²` points) with
  the exponential moment bounds there;
* the nodal estimate errors of every round `k < K` along `prev k` are at most `ε_n`;
* the numerical margins on `r = 2 C_* e^{c_ρ} J² h (2 √(128 C(2) Q (12 L)) + 2E_c + ε_n)`.

Then the exact posteriors at the computed auxiliary points of `arr k` satisfy `PositiveTrajectoryTested` with
`(12 L, 16 𝔡₁, Q, δ)` for every `k ≤ K`, `δ = coarseTrajectoryDelta`. -/
theorem dirKL_rounds_tested_of_scale (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (κ Ec j0 εn : ℝ) (K : ℕ) (hκ : κ ≤ 3 / 11)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L))
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) ≤ 11 * (κ * L))
    (hKL : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))).toReal ≤ j0)
    (hexp_start : PosteriorExpMoment prior s z (ϑ) (16 * d1))
    (hexp_euler : PosteriorExpMoment prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) (ϑ) (16 * d1))
    (hAuxA : ∀ k < K, ∀ pt : HullIndex (N + 1), Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev (k + 1))
        pt) ≤ 11 * (κ * L))
    (hexp : ∀ k < K, ∀ pt : HullIndex (N + 1), PosteriorExpMoment prior (s + 3 * h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev (k + 1))
        pt) (ϑ) (16 * d1))
    (hest : ∀ k < K, ∀ q j : Fin (N + 1),
      ‖F k (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
          (prev k (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)) -
        Channel.posteriorMean prior
          (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)
          (prev k (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εn)
    (hδ : (Real.exp (3 * h) - 1) * Ec +
        2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
            2 * Ec + εn) ≤ coarseTrajectoryDelta (N + 1) b h L Cstar)
    (hrate : j0 + 6 * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
            2 * Ec + εn)) * Real.sqrt (11 * (κ * L)) +
        2 * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
            2 * Ec + εn)) * Ec ≤ 4 / b)
    (hεn : 0 ≤ εn) :
    ∀ k ≤ K, PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev k))
      (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar) := by
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hr0 : 0 ≤ 2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
        2 * Ec + εn) := by
    have := p.step_pos.le
    have : (0 : ℝ) ≤ Cstar := by linarith
    positivity
  have hδ0 := p.delta_nonneg
  -- the base case: the zero array
  have hzero : ∀ pt : HullIndex (N + 1),
      directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev 0) pt =
        Tests.cachedEulerPoint z mhat (Real.exp (3 * h)) := by
    intro pt
    rw [directComputedAuxPoint_eq_euler_add]
    simp [dirPropArr, dirCertAuxShift]
  have hbase : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev 0))
      (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar) := by
    refine (dirKL_positiveTested_of_scale prior p.toCoarseTrajectoryScale (ϑ) s (rhoJ cρ (N + 1)) z mhat _ κ Ec j0 0
      p.computed_three_h_le_log_two hκ hstart hcache hEulerA (fun pt => by rw [hzero pt]; exact hEulerA)
      hKL hexp_start (fun pt => by rw [hzero pt]; exact hexp_euler)
      (fun pt => by simp [dirPropArr, dirCertAuxShift]) le_rfl ?_ ?_).toExpG p.theta_pos p.theta_hi
    · have := hδ
      linarith
    · have hs : 0 ≤ Real.sqrt (11 * (κ * L)) := Real.sqrt_nonneg _
      have h1 := mul_nonneg hr0 hs
      have h2 := mul_nonneg hr0 hEc0
      nlinarith
  intro k hk
  induction k with
  | zero => exact hbase
  | succ j ih =>
    have hjK : j < K := hk
    have hT := ih hjK.le
    set r := 2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
        2 * Ec + εn) with hr
    have hshift := fun pt => dirProp_round_shift_le prior hN p (s := s) (z := z) (mhat := mhat) (Ec := Ec)
      (εn := εn) hC hc0 hc1 hδ0 le_rfl hT hcache hEc
      (F := F j) (previous := prev j)
      (fun q t ht => dirProp_prev_eq_hull hN p.step_pos z mhat F prev hprev0 hprevS j q ht)
      (hest j hjK) pt
    exact (dirKL_positiveTested_of_scale prior p.toCoarseTrajectoryScale (ϑ) s (rhoJ cρ (N + 1)) z mhat _ κ Ec j0 r
      p.computed_three_h_le_log_two hκ hstart hcache hEulerA (hAuxA j hjK) hKL hexp_start (hexp j hjK)
      hshift hr0 hδ hrate).toExpG p.theta_pos p.theta_hi

end Induction

end SqrtDiffusion.RhoJ.ExpG

