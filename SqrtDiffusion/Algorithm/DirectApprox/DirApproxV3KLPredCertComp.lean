import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertNodes
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertAux

/-!
# `prop:predictor-certificate` (iii): completeness with the hypotheses of the manuscript

`docs/implementation/T5-v3-predcert.md`.  `dirKLPred_completeness_nodes`: the completeness transfer under the exact-score comparison hypotheses of `prop:predictor-certificate` (iii) only:
the second moments and forward KL at the exact points, with `θ c = κ/8000`, and the exact-score residual at the validation nodes.  The distance of the exact auxiliary points
from the Euler look-ahead point (`dirKLPred_exactAux_dist`) is derived.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

section Comp

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hlo hhi hprior hscore hass hu

/-- **`prop:predictor-certificate` (iii): completeness before the first exception.**  For a history before the first exception (`dirKLPredGood`, outside the false rejection events of the second
moment tests and of the forward KL test) such that the exact-score comparison has
* starting covariance `|C_s(z)|_F ≤ θ c L_h`,
* forward KL from the starting posterior to the Euler look-ahead posterior at most `θ c/𝔏₂`,
* second moment `|E_{ν_{u,x}}[(e^s X_0 - m_s(z))(e^s X_0 - m_s(z))ᵀ]|_F ≤ θ c L_h` at the Euler look-ahead point and at every auxiliary point,

with `θ c = κ/8000`, and the exact-score residual of the final candidate at the validation nodes (both one-sided derivatives at shared endpoints) is at most `ε_h/(C log J_val)`,
`C = 2 C_est` (`eq:completeness-hypotheses`), then the coarse step accepts: every test accepts.  The distance `≤ 1/4` of the exact auxiliary points from the Euler look-ahead point is derived
(`dirKLPred_exactAux_dist`). -/
theorem dirKLPred_completeness_nodes (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hgood : q ∈ dirKLPredGood S h prior score s)
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score (klSched S h) (1 / (8 * S.L2)))
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ S.X.κ * S.tol h / 8000)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
      (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000)
    (hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ S.X.κ / (8000 * S.L2))
    (hauxX : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
        (dirKLExactAux S prior s h q.1 kk pp) ≤ S.X.κ * S.tol h / 8000)
    {r' : ℝ} (hr' : r' ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)))
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ j : Fin ((schedParams S h).Nval + 1),
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i)
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j) →
      ‖d - Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
        (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j))‖ ≤ r') :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  let A0 := dirKLPredInputs0 G hlo hhi prior hprior score hscore s umax εsc hass hu
  have hmS : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) :=
    (hgood .startCov (dirKLPred_reach_start score s q)).1.1.1
  have hL2 := S.L2_pos
  have hκ0 := S.X.κ_pos
  have hκ1 := S.X.κ_le
  have hBx0 : 1 / S.L2 ^ 3 ≤ S.X.κ * S.tol h / 8000 := by
    have h1 := kappa_tol_ge G hlo hhi
    have h2 : 1 / S.L2 ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := L2_huge S
      nlinarith [pow_pos hL2 2]
    linarith
  have hε0 : 0 ≤ S.X.κ / (8000 * S.L2) := by positivity
  have hε1 : S.X.κ / (8000 * S.L2) ≤ 1 / (100 * S.L2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact dirKLAsm_completeness_of_exact_derived_nodes S prior 0 s score G.compBounds A0 hlo hhi q hgood hrej hrejKL
    (exactCompSched G hlo hhi prior s score q hBx0 le_rfl hε0 hε1 (r := 1 / 4)
      (by have := S.sched.common.one_lt_d1; nlinarith) hmS hstartX hlookX hKLX hauxX
      (fun kk pp => dirKLPred_exactAux_dist G hlo hhi prior s q.1 hmS hstartX hlookX hKLX hauxX kk pp))
    (fun _ _ => rfl) (le_of_eq rfl) hr' hexact

end Comp

end SqrtDiffusion.Algorithm.DirectApprox
