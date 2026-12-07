import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropRounds
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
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
# Direct route, propagation: the deterministic induction over the Picard rounds

Manuscript: `predictor_approximate_scores.tex`, `lem:propagation`, paragraphs "Nodal estimates for the next
update", "Displacements and coefficients" and "New tests and certificates", on the direct construction.

The induction is over the rounds of the coarse step.  Write `arr k` for the Chebyshev coefficient array of the
centered nodal data of round `k - 1` (`arr 0 = 0`, `arr (k+1) = dirResCoeff (F k) (prev k)`); the iterate
`prev k` is the Euler curve plus the hull displacement of `arr k` on every panel.  The posterior tests at the
`2 J²` computed auxiliary points of `arr k` certify `prev k`
(`PositiveTrajectoryTested … (directComputedAuxPoint … (arr k))`).

* `dirProp_auxShift_le`: nodal data of size `B` give the auxiliary displacement `2 C_* e^{c_ρ} J² h B` from the
  Euler look-ahead point (the Chebyshev coefficient bound `ρ_J^r |c_r| ≤ 2 e^{c_ρ} ‖f‖`).
* `dirProp_round_shift_le`: **one step.**  The tests certifying `prev k`, the cache error and the nodal estimate
  errors `≤ ε_n` of round `k` bound the centered nodal data of round `k` by
  `B = 2 √(128 C(2) Q (12 L)) + 2 E_c + ε_n` (`dirRes_data_bound_of_previous`) and therefore the auxiliary
  displacement of `arr (k+1)` by `r = 2 C_* e^{c_ρ} J² h B`, uniformly in `k`.
* `dirProp_rounds_tested_of_scale`: **the induction.**  If the tests at the auxiliary points of `arr (k+1)`
  accepted with their soundness conclusions (`|A|_F ≤ 11 κ L`), the exponential moment bounds hold there, and the
  nodal estimate errors of every round `k < K` are at most `ε_n`, then `PositiveTrajectoryTested` holds for
  `arr k` with the *same* constants `(12 L, 16 𝔡₁, Q, δ)` for every `k ≤ K`.

Everything is deterministic; the tests, exponential moments and nodal estimate errors are hypotheses, supplied
outside the first exception by `DirApproxPropStage.lean` (tests) and the score error assumption
(`T5-direct-propagation.md`).  The Lipschitz hypothesis `hLip` of the stability lemmas is **not** needed here:
the data bound comes from the hull along the previous iterate, not from comparison with the exact-score
iterate.  The program-level identification `arr (k+1) = coarseCoefficient (dirApproxVRoundData k)` is
`coarseCoefficient_eq_lobatto` (`DirResProgram.lean`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes

section Shift

variable {ι : Type*} [Fintype ι]

end Shift

section Step

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
  (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)
  {z mhat : EuclideanSpace ℝ ι} {Ec εn : ℝ}

include p in
/-- **One step of the induction.**  The tests certifying the previous iterate (for the coefficient array `d'`),
the cache error and the nodal estimate errors `≤ ε_n` of the round field `F` along `previous` bound the
auxiliary displacement of the next coefficient array `dirResCoeff … F previous` by
`2 C_* e^{c_ρ} J² h (2 √(128 C(2) Q (12 L)) + 2 E_c + ε_n)`. -/
theorem dirProp_round_shift_le {δ : ℝ} (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ coarseTrajectoryDelta (N + 1) b h L Cstar)
    {d' : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat d') (12 * L) (16 * d1)
      (coarseTrajectoryQ (N + 1) b) δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}
    (hprev : ∀ q : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h q,
      previous t = directEulerCurve s z mhat t + hullRealDisplacement (N + 1) s h d' q t)
    (hest : ∀ q j : Fin (N + 1),
      ‖F (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
          (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)) -
        Channel.posteriorMean prior
          (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)
          (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εn) (k : HullIndex (N + 1)) :
    ‖dirCertAuxShift (N + 1) h Cstar (rhoJ cρ (N + 1)) (dirResCoeff hN s h mhat F previous) k‖ ≤
      2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
          2 * Ec + εn) := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hdata := dirRes_data_bound_of_previous prior hN p.step_pos p.computed_three_h_le_log_two hC hr.1 hr.2
    hT hmhat (p.computed_tilt_guard hδ0 hδ hEc) (p.computed_epsilon_sq_guard hδ0 hδ hEc) hprev hest
  have := dirProp_auxShift_le hN (Cstar := Cstar) (cρ := cρ) p.step_pos.le (by linarith) hc0 (dirResData hN s h mhat F previous) hdata k
  exact this

end Step

section Induction

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}

variable (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)

end Induction

end SqrtDiffusion.RhoJ.ExpG

