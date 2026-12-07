import SqrtDiffusion.Tests.ApproxMoment.Decision
import SqrtDiffusion.Tests.MeanEstimateHistory
import SqrtDiffusion.Oracle.QueryLawTransfer

/-! # `main_upper_v3`: the starting-point statements for the raw cache

`lem:approximate-moment-test` (v3), last paragraph: at the starting point `(s, z)` only `Ŝ_cov` is tested, with probes centred
at the **raw cache** `m̂_s^cache = m̂_s(z)`, which is fixed before the probes and never overwritten.  Its prescribed error `E_h`
bounds `|A_{s,z}|_F ≤ |C_s(z)|_F + E_h²`.  Compared with the v2 statements `approxMomStart_*` (`Decision.lean`, `History.lean`,
`ComputedAnchor.lean`) there is no retained probe, no `approxMomProbeBad` tail event, and no dependence of the cache on the
accepted test: the anchor of the covariance run is a (measurable) function of the starting point, hence the fixed-anchor
statements of `Tests.covarianceTest_gaussian_guarantee` and `Tests.covarianceHistory_falseDecision_probability_le` apply.

* `approxMomV3Start_target_le`: `|A_{s,z}|_F ≤ |C_s(z)|_F + E²` for a cache with `‖cache - m_s(z)‖ ≤ E`;
* `approxMomV3Start_gaussian_guarantee`: Gaussian event bound, and outside it and under the returned-error bounds, acceptance
  `Ŝ_cov ≤ κL` gives `|C_s(z)|_F ≤ 3κL` and `|A_{s,z}|_F ≤ 3κL + E²`, while `|C_s(z)|_F ≤ κL/4` forces acceptance;
* `approxMomV3Cache_error_probability`: the raw cache error `‖m̂_s(z) - m_s(z)‖ ≤ E_h` fails with probability at most
  `C_dom ε_sc² / E_h²` under a restricted measure dominated by `C_dom q_s` (Markov), with no test decision involved;
* `approxMomV3Start_history_falseDecision_probability_le`: the history form of the starting decision with the anchor the raw
  evaluation `m̂_s(barX + Δ)`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- **Second moment norm at the starting point for any cache of error at most `E`**:
`|A_{s,z}|_F ≤ |C_s(z)|_F + E²` (`approxMomMatrix_certificates` at `v = 1`). -/
theorem approxMomV3Start_target_le (prior : Measure E) [IsProbabilityMeasure prior] (s : ℝ) (z cache : E)
    (Eerr : ℝ) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Eerr) :
    approxMomTarget prior s 1 cache z ≤
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) + Eerr ^ 2 := by
  have hcert := approxMomMatrix_certificates prior s 1 cache z
  rw [frobenius_testedBaseCovariance] at hcert
  have h1 : (1 : ℝ)⁻¹ ^ 2 * Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior (s + Real.log 1) z)) =
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) := by simp
  have hoff : ‖approxMomOffset prior s 1 cache z‖ ≤ Eerr := by
    have : approxMomOffset prior s 1 cache z = Channel.posteriorMean prior s z - cache := by
      unfold approxMomOffset testedBaseMean
      simp
    rw [this, norm_sub_rev]
    exact hcache
  have hsq : ‖approxMomOffset prior s 1 cache z‖ ^ 2 ≤ Eerr ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hoff 2
  have h2 := hcert.2.2
  rw [h1] at h2
  linarith

/-- **Starting test with the raw cache, Gaussian guarantee.**  The probes are centred at `cache`, with `‖cache - m_s(z)‖ ≤ E`
(the prescribed raw score error; here `anchor = cache`).  The Gaussian event (covariance component only) has probability
at most `2^{-p} + 2e^{-J/16}`, and outside it and under the returned-error bounds: acceptance `Ŝ_cov ≤ κL` gives
`|C_s(z)|_F ≤ 3κL` and `|A_{s,z}|_F ≤ 3κL + E²`; `|C_s(z)|_F ≤ κL/4` forces acceptance. -/
theorem approxMomV3Start_gaussian_guarantee [DecidableEq ι] (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s a p c K C₀ rate D B cCov κ L Eerr : ℝ) (z cache : E)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
    (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
      (z - Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z y)))
      (Channel.posterior prior s z))
    (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
      (z - Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z y))
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
      (Posterior.conditioningRadiusCoefficient c C₀ rate)) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Eerr)
    (hanchor : ‖cache - Channel.posteriorMean prior s z‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J) (hL : 1 ≤ L) (hCov : 0 ≤ cCov) (hκ : 0 < κ)
    (hθ : covarianceTestTheta a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveError p rate cCov L ≤ κ * L / 4) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ))
        (covarianceGaussianBad prior s a p c C₀ rate D B z cache J) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) ∧
    ∀ gs : Fin J → E × E,
      gs ∉ covarianceGaussianBad prior s a p c C₀ rate D B z cache J →
      covarianceReturnedErrorBounds prior field s a cCov L z cache J gs →
      (covarianceEstimateStatistic field s a z cache J gs ≤ κ * L →
        Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ 3 * κ * L ∧
        approxMomTarget prior s 1 cache z ≤ 3 * κ * L + Eerr ^ 2) ∧
      (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ κ * L / 4 →
        covarianceEstimateStatistic field s a z cache J gs ≤ κ * L) := by
  have hg := covarianceTest_gaussian_guarantee prior s a p c K C₀ rate D z cache ha hp hc hrate hD hK1 hKD
    hexp hK hprec B hB hfloor hanchor J hJ field L cCov κ hL hCov hκ hθ hE
  refine ⟨hg.1, fun gs hgood hret => ?_⟩
  obtain ⟨hs, hc'⟩ := hg.2 gs hgood hret
  have ht := approxMomV3Start_target_le prior s z cache Eerr hcache
  refine ⟨fun hacc => ⟨hs hacc, ?_⟩, hc'⟩
  have := hs hacc
  linarith

/-- **Raw cache accuracy from the score error assumption.**  Under a restricted measure of starting points dominated by
`C_dom q_s` and the score error assumption `∫ |m̂_s - m_s|² dq_s ≤ errBudget`, the raw cache `m̂_s(z)` has error above
`E_h` with probability at most `C_dom · errBudget / E_h²`.  No test decision is involved (Markov's inequality). -/
theorem approxMomV3Cache_error_probability (μ : Measure H) (retained : Set H) (z : H → E)
    (hz : Measurable z) (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (s : ℝ) (Cdom errBudget : ℝ≥0∞)
    (hdom : Oracle.restrictedQueryLaw μ retained z ≤ Cdom • Channel.outputLaw prior s)
    (herror : (∫⁻ y, ENNReal.ofReal (‖meanHistoryScoreError prior field s y‖ ^ 2)
      ∂Channel.outputLaw prior s) ≤ errBudget) (Eh : ℝ) (hEh : 0 < Eh) :
    (μ.restrict retained) {h | Eh < ‖field s (z h) - Channel.posteriorMean prior s (z h)‖} ≤
      (Cdom * errBudget) / ENNReal.ofReal (Eh ^ 2) :=
  Oracle.restricted_query_error_probability μ retained z hz (Channel.outputLaw prior s) Cdom errBudget hdom
    (meanHistoryScoreError prior field s) (measurable_meanHistoryScoreError prior field hf s) Eh hEh herror

/-- **History form of the starting decision.**  The starting point is the nominal point `barX + Δ` and the anchor is the raw
evaluation `β h = m̂_s(barX h + Δ h)` (a measurable function of the history, fixed before the probes).  Same budget as the
fixed-anchor covariance history theorem `covarianceHistory_falseDecision_probability_le`: there is no retained-probe
term and no first-stage split. -/
theorem approxMomV3Start_history_falseDecision_probability_le [DecidableEq ι] (μ : Measure H)
    [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p c K C₀ rate D B cCov κ L Lret cRet Cnom T eps2 : ℝ)
    (barX Δ : H → E) (hx : Measurable barX) (hΔ : Measurable Δ)
    (hfs : Measurable (field u))
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
    (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
      (barX h + Δ h - Channel.posteriorMean prior u (barX h + Δ h))
      (Channel.posteriorFluctuation prior u (barX h + Δ h) y)))
      (Channel.posterior prior u (barX h + Δ h)))
    (hK : ∀ᵐ h ∂μ, (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
      (barX h + Δ h - Channel.posteriorMean prior u (barX h + Δ h))
      (Channel.posteriorFluctuation prior u (barX h + Δ h) y))
      ∂Channel.posterior prior u (barX h + Δ h)) ≤ Real.exp K)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
      (Posterior.conditioningRadiusCoefficient c C₀ rate)) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ∀ᵐ h ∂μ, ‖field u (barX h + Δ h) - Channel.posteriorMean prior u (barX h + Δ h)‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J) (hL : 1 ≤ L) (hcCov : 0 < cCov) (hκ : 0 < κ)
    (hθ : covarianceTestTheta a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveError p rate cCov L ≤ κ * L / 4)
    (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T)
    (hsmall : ∀ᵐ h ∂μ, ‖Oracle.estimateHistoryShift prior u a barX Δ (fun h => field u (barX h + Δ h)) h‖ ^ 2 ≤
      cRet / Lret)
    (htrace : ∀ᵐ h ∂μ, a * Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (hf : Measurable (field (u + Real.log (Oracle.queryScale a))))
    (hint : Integrable (fun y => ‖covarianceHistoryScoreError prior field u a y‖ ^ 2)
      (Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))))
    (_heps2 : 0 ≤ eps2)
    (herr : (∫ y, ‖covarianceHistoryScoreError prior field u a y‖ ^ 2
      ∂Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))) ≤ eps2) :
    (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ))) (falseDecision
      (fun q => covarianceEstimateStatistic field u a (barX q.1 + Δ q.1) (field u (barX q.1 + Δ q.1)) J q.2)
      (fun q => Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (barX q.1 + Δ q.1))))
      κ L (κ / 4) (3 * κ)) ≤
      μ Set.univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
      2 * (J : ℝ≥0∞) * covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps2 :=
  covarianceHistory_falseDecision_probability_le μ prior field u a p c K C₀ rate D B cCov κ L Lret cRet Cnom T
    eps2 barX Δ (fun h => field u (barX h + Δ h)) hx hΔ (hfs.comp (hx.add hΔ)) ha hp hc hrate hD hK1 hKD
    hexp hK hprec hB hfloor hanchor J hJ hL hcCov hκ hθ hE hLret hcRet hCnom hT hsmall htrace hnom hf hint
    _heps2 herr

end SqrtDiffusion.Tests
