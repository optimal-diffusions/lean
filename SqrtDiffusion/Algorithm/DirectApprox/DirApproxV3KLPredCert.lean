import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertComp

/-!
# `prop:predictor-certificate`: the predictor certificate for the approximate-score coarse step

`docs/implementation/T5-v3-predcert.md`.  The theorem `predictor_certificate_approx` states `prop:predictor-certificate` (i)-(iii) for the coarse local step of the forward KL
program (`dirApproxV3KLCoarsePotential`) on a general admissible schedule `S : DirApproxSchedData` with `DirKLSchedCal S`, `κ ≤ 1/64`, `κ_mix ≤ 1`, every coarse step size `h_f < h ≤ h_c`, every
prior with finite second moment, every score satisfying the score error assumption `eq:score-assumption-normalized` and every restricted measure `μ ≤ q_s` of starting points.

* `dirKLPredFirstException`: the first exception (localization, anchor accuracy, prescribed score error bounds, false decisions, false rejections, the density comparison);
* `predictor_certificate_approx`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

section Exception

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

/-- **The first exception** of the coarse local step (`sec:predictor-certificates`, *Exceptional events*): the union of
* `dirKLPredFirstExceptionGood`: the failure of the exponential moment bound `eq:exp-moment` at the starting point or at a nominal point (localization), of the anchor accuracy, of the prescribed score
  error bounds `eq:prescribed-score-error` (the cache `E_c`, the probes, the node and validation estimates, the median of the forward KL statistic), and the false acceptances of the second
  moment tests, of the Picard node and validation estimates, and of the forward KL test (the concentration and Markov events of randomization);
* the false rejections of the second moment tests and of the forward KL test (the same concentration events, on the completeness side);
* the failure `(dirKLPredRetAll)ᶜ` of the density comparison of `lem:gaussian-query`. -/
def dirKLPredFirstException : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  dirKLPredFirstExceptionGood S h prior score s ∪
    (⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (S.Ec h) σ) ∪
    dirKLKLRejFlag prior (schedParams S h) s h score (klSched S h) (1 / (8 * S.L2)) ∪
    (dirKLPredRetAll S h prior score s)ᶜ

variable {S h prior score s}

/-- Outside the first exception, a history is before the first exception of localization, of the prescribed score error bounds and of the false decisions, and outside the false
rejection events. -/
theorem dirKLPred_of_not_firstException {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hq : q ∉ dirKLPredFirstException S h prior score s) :
    q ∈ dirKLPredGood S h prior score s ∧
      q ∉ (⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
        dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (S.Ec h) σ) ∧
      q ∉ dirKLKLRejFlag prior (schedParams S h) s h score (klSched S h) (1 / (8 * S.L2)) := by
  simp only [dirKLPredFirstException, mem_union, not_or] at hq
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hq
  refine ⟨?_, h2, h3⟩
  by_contra hcon
  exact h1 (by rw [← dirKLPredGood_compl_eq]; exact hcon)

end Exception

section Main

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hκ hκmix hF hhi hprior hscore hass hu

/-- **`prop:predictor-certificate`: the predictor certificate under approximate scores** (coarse local step on `[s, s + h]`, `h_f < h ≤ h_c`, the parameters of `eq:schedule`).

Setting.  `S : DirApproxSchedData` with the extra calibration `G : DirKLSchedCal S` of the early constants, `κ ≤ 1/64`, `κ_mix ≤ 1`; a prior with finite second moment; an approximate
score `score` (measurable) satisfying the score error assumption `eq:score-assumption-normalized` up to time `u_max` with constant `ε_sc`, with `s + 3h + log b ≤ u_max` (all query times of the
step lie in its range).  The history space is the starting point `z` and the seed `f` of the step (`μ ⊗ dirApproxV3KLSeedLaw`).

* **(i)** Before the first exception (`dirKLPredFirstException`), an accepted candidate `Z^P = Z^{[K_Pic]}` has, for every `u ∈ [s, s + h]`, the real posterior exponential moment bound
  `eq:exp-moment` with level `1000 J³ 𝔡₁ 𝔏₂²` (`𝔏₁^C 𝔡₁`) and exponent `ϑ/90`, `|C_u(Z^P(u))|_F ≤ 7584 L_h` (`≲ L_h`), and `eq:predictor-bounds`
  `|d - m_t(Z^P(t))| ≤ ε_h` for every one-sided derivative `d` on every panel (and the cache error `≤ E_c`).
* **(ii)** For every restricted measure `μ ≤ q_s` of starting points (a starting weight `w ∈ [0,1]` against `q_s`), the `μ ⊗ ν`-mass of a first prescribed score exception
  `dirKLPredFirstScoreException`, on the retention event of the density comparison `dirKLPredRetAll`, is at most `dirKLPredScoreBound S h ε_sc` (the explicit `𝔏₂⁹ h̄ ε_sc²/η`-terms), and
  the complement of the retention event has mass at most `dirKLPredRandBound S h μ` (`≲ μ(univ) e^{-𝔏₁/2}`, the exceptional events of randomization of the density comparison).
* **(iii)** Before the first exception, suppose that the exact-score comparison has starting covariance at most `θ c L_h`, forward KL from the starting posterior to the Euler look-ahead
  posterior at most `θ c/𝔏₂`, second moment `|E_{ν_{u,x}}[(e^s X_0 - m_s(z))(e^s X_0 - m_s(z))ᵀ]|_F ≤ θ c L_h` at the Euler look-ahead point and at every auxiliary point, with `θ c = κ/8000`,
  and the exact-score residual of the final candidate at the validation nodes (both one-sided derivatives at shared endpoints) is at most `ε_h/(C log J_val)`, `C = 2 C_est` (`eq:completeness-hypotheses`).  Then the coarse step accepts (every test accepts and the residual
  test accepts).  The distance `≤ 1/4` of the exact auxiliary points from the Euler look-ahead point is derived (`dirKLPred_exactAux_dist`). -/
theorem predictor_certificate_approx :
    -- (i)
    (∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLPredFirstException S h prior score s →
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
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        (dirKLPredFirstScoreException S h prior score s ∩ dirKLPredRetAll S h prior score s) ≤
          dirKLPredScoreBound S h εsc ∧
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d))) (dirKLPredRetAll S h prior score s)ᶜ ≤
        dirKLPredRandBound S h μ) ∧
    -- (iii)
    (∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLPredFirstException S h prior score s →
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
    exact dirKLPred_certificates G hlo hhi prior hprior score hscore s umax εsc hass hu hF q
      (dirKLPred_of_not_firstException hq).1 hacc
  · intro μ _ hmu
    exact ⟨dirKLPred_firstScoreFailure G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu,
      dirKLPred_retAll_compl_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu⟩
  · intro q hq hstartX hlookX hKLX hauxX r' hr' hexact
    obtain ⟨hgood, hrej, hrejKL⟩ := dirKLPred_of_not_firstException hq
    exact dirKLPred_completeness_nodes G hlo hhi prior hprior score hscore s umax εsc hass hu q hgood hrej hrejKL hstartX
      hlookX hKLX hauxX hr' hexact

end Main

end SqrtDiffusion.Algorithm.DirectApprox
