import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExcProb

/-!
# `prop:predictor-certificate` and `prop:first-exception` for the approximate-score coarse step: the manuscript's first exception

`docs/implementation/T5-v3-firstexc.md`.  `predictor_certificate_approx_firstExc` states (i) and (iii) of `prop:predictor-certificate` outside `dirKLMsException`
(`DirApproxV3KLFirstExcDef`: the failure of the starting posterior moment bound, of a randomization bound, or of a prescribed score error bound, `global_accuracy.tex` l. 114),
and the per-step probability of this event (`DirApproxV3KLFirstExcProb`):

`(μ ⊗ ν)(dirKLMsException) ≤ e^{-𝔏₁} + dirKLPredScoreBound S h ε_sc + dirKLMsRandBound S h μ`.

This replaces `dirKLPredFirstException` of `predictor_certificate_approx`, which contains `Goodᶜ` (and so the localization at later nominal points, in particular `dirKLKLLocFull`
with the conclusion of the last Euler slot) and whose probability is not bounded.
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

section Main

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
  (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hκ hκmix hκlow hF hhi hprior hscore hass hu

/-- **`prop:predictor-certificate` with the manuscript's first exception** (coarse local step on `[s, s + h]`, `h_f < h ≤ h_c`, the parameters of `eq:schedule`).  The setting is that of
`predictor_certificate_approx`, with the additional schedule hypothesis `κ_mix ≥ 1/4 + 4/𝔏₁` (used only for the probability of the false rejection of the forward KL test) and, in (ii),
the starting time `s ≤ u_max = -½ log δ` and the covering bound `dim_δ(π) ≤ d⋆` (used only for the starting posterior moment bound).

* **(i)** For every history outside `dirKLMsException`, an accepted candidate satisfies the conclusions of `predictor_certificate_approx` (i).
* **(ii)** For every finite `μ ≤ q_s` (a starting weight `w ∈ [0,1]` against `q_s` is `μ = q_s.withDensity w`), `(μ ⊗ ν)(dirKLMsException)` is at most
  `e^{-𝔏₁} + dirKLPredScoreBound S h ε_sc + dirKLMsRandBound S h μ`: the starting posterior moment bound, the prescribed score error bounds (`𝔏₂⁹ h̄ ε_sc²/η`) and the exceptional
  events of randomization.
* **(iii)** For every history outside `dirKLMsException` whose exact-score comparison satisfies the hypotheses of `predictor_certificate_approx` (iii), the coarse step accepts. -/
theorem predictor_certificate_approx_firstExc :
    -- (i)
    (∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLMsException S h prior score s →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true →
      ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.Ec h ∧
      (∀ u ∈ Icc s (s + h),
        PosteriorExpMoment prior u (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2) (schedParams S h).K u) (dirKLPredTheta / 90)
          (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) ∧
        Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirKLPrev (schedParams S h)
          (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2) (schedParams S h).K u))) ≤
          632 * (12 * S.tol h)) ∧
      (∀ i : Fin (NN S + 1), ∀ t ∈ directCoarsePanel (NN S + 1) s h i, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
        HasDerivWithinAt (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2) (schedParams S h).K) d (directCoarsePanel (NN S + 1) s h i) t →
        ‖d - Channel.posteriorMean prior t (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2) (schedParams S h).K t)‖ ≤ S.eps h)) ∧
    -- (ii)
    (∀ (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsFiniteMeasure μ], μ ≤ Channel.outputLaw prior s →
      s ≤ -Real.log S.data.delta / 2 →
      Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar →
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d))) (dirKLMsException S h prior score s) ≤
        ENNReal.ofReal (Real.exp (-S.L1)) + dirKLPredScoreBound S h εsc + dirKLMsRandBound S h μ) ∧
    -- (iii)
    (∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLMsException S h prior score s →
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ S.X.κ * S.tol h / 8000 →
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
        (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000 →
      Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ S.X.κ / (8000 * S.L2) →
      (∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
        Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
          (dirKLExactAux S prior s h q.1 kk pp) ≤ S.X.κ * S.tol h / 8000) →
      ∀ {r' : ℝ}, r' ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) →
      (∀ i : Fin (schedParams S h).J, ∀ j : Fin ((schedParams S h).Nval + 1),
        ∀ d : EuclideanSpace ℝ (Fin S.data.d),
        HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
          (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i)
          (dirApproxValNode (schedParams_Nval_pos S h) s h i j) →
        ‖d - Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
          (directCoarsePicard (schedParams_two_le_J S h) s h q.1
          (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K
          (dirApproxValNode (schedParams_Nval_pos S h) s h i j))‖ ≤ r') →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true) := by
  have hlo : S.hF ≤ h := hF.le
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hacc
    have hAcc := dirKLMs_acc_of_accepted hacc (S.prec_pos h)
    exact dirKLPred_certificates G hlo hhi prior hprior score hscore s umax εsc hass hu hF q
      (dirKLMs_good_of_accepted G hlo hhi prior score s q hq hAcc) hacc
  · intro μ _ hmu hs hd
    exact dirKLMs_exception_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu hκlow umax εsc hass hu hs hd
  · intro q hq hstartX hlookX hKLX hauxX r' hr' hexact
    have hgood := dirKLMs_good_of_completeness G hlo hhi prior score s q hq hstartX hlookX hKLX hauxX
    have hq' := hq
    simp only [dirKLMsException, dirKLMsRandomization, dirKLMsFalseRejection, mem_union, not_or] at hq'
    exact dirKLPred_completeness_nodes G hlo hhi prior hprior score hscore s umax εsc hass hu q hgood hq'.2.1.2.1
      hq'.2.1.2.2 hstartX hlookX hKLX hauxX hr' hexact

end Main

end SqrtDiffusion.Algorithm.DirectApprox
