import SqrtDiffusion.Tests.CovarianceTest
import SqrtDiffusion.Tests.CovarianceRun

/-! # The covariance test with antithetic probes (`main_upper_v3`, `lem:approximate-moment-test`)

The v3 manuscript draws `J_cov` independent standard Gaussian directions `G_i` and uses the antithetic pairs `G_i^± = ±G_i`
with the paired difference `D̂m_i = (m̂_i^{est,+} - m̂_i^{est,-}) / (2 √a)`, a finite difference estimate of `C_u(x) G_i` with the
direction `G_i ~ N(0, I)` itself.  The existing covariance test (`runCovarianceCached`, `pairedCovarianceProbe`,
`covarianceEstimateStatistic`) divides by `√(2a)`, the normalization for two *independent* probes `(g₁, g₂)` whose Gaussian
direction is `(g₁ - g₂)/√2`.  Evaluated at the pair `(G, -G)` it is therefore exactly `√2` times the manuscript's statistic
(`antitheticCovarianceProbe_eq_paired`, `runCovarianceAntithetic_statistic_eq`), with the implied direction `√2 G ~ N(0, 2I)`.

This file restates the test on the **direction-array law** `Measure.pi (fun _ : Fin J => stdGaussian E)`:

* `runCovarianceAntithetic`: the cached run with antithetic seeds, built from `runCovarianceCached` at `(G_i, -G_i)` by the
  rescaling of `probes` and `statistic` by `(√2)⁻¹`; the points and the returned estimates are those of the pair run;
* the Gaussian event is proved from the one-sided normalized error bound (`normalizedCovarianceProbeError_coarse_bound`) and the
  invariance of `stdGaussian` under `G ↦ -G`: `antitheticCovarianceProbeError = (e(G) - e(-G))/2`, so the budget is the
  one-sided budget, not `√2` times it;
* the ideal event is `gaussian_probe_moment_half_double` on the direction array itself (no rotation);
* `covarianceTestA_gaussian_guarantee`: outside the bad event and under the returned-error bounds, `Ŝ_cov ≤ κL` gives
  `|C_u(x)|_F ≤ 3κL` and `|C_u(x)|_F ≤ κL/4` forces acceptance, with the additive error `2 e^{-rate p} + c_cov L` (no `√2`).
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

omit [DecidableEq ι] in
/-- The standard Gaussian law is invariant under `g ↦ -g`. -/
theorem stdGaussian_measurePreserving_neg : MeasurePreserving (fun g : E => -g) γ γ := by
  have hm : MeasurePreserving (fun z : E × E => (-1 : ℝ) • z.1 + (0 : ℝ) • z.2) ((γ).prod γ) γ :=
    Posterior.measurePreserving_gaussianMix (-1) 0 (by norm_num)
  refine ⟨measurable_neg, ?_⟩
  have hfst : (((γ).prod γ).map Prod.fst) = γ := by
    rw [Measure.map_fst_prod]; simp
  calc Measure.map (fun g : E => -g) γ
      = Measure.map (fun g : E => -g) (((γ).prod γ).map Prod.fst) := by rw [hfst]
    _ = Measure.map ((fun g : E => -g) ∘ Prod.fst) ((γ).prod γ) :=
        Measure.map_map measurable_neg measurable_fst
    _ = Measure.map (fun z : E × E => (-1 : ℝ) • z.1 + (0 : ℝ) • z.2) ((γ).prod γ) := by
        congr 1; funext z; simp
    _ = γ := hm.map_eq

/-! ### The antithetic run -/

omit [DecidableEq ι] in
/-- The antithetic normalization `(2√a)⁻¹` of the probe in place of `(√(2a))⁻¹`: the stored probes and the statistic of a
paired run at `(G, -G)` are divided by `√2`. -/
def covarianceRunAntithetic {J : ℕ} (r : CovarianceRun (ι := ι) J) : CovarianceRun (ι := ι) J :=
  { r with probes := fun i => (Real.sqrt 2)⁻¹ • r.probes i, statistic := (Real.sqrt 2)⁻¹ * r.statistic }

omit [DecidableEq ι] in
/-- **The cached covariance run with antithetic seeds `G_i^± = ±G_i`**, probes `(m̂⁺ - m̂⁻)/(2√a)`: `2J` score evaluations. -/
def runCovarianceAntithetic (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ) (G : Fin J → E) :
    CovarianceRun (ι := ι) J :=
  covarianceRunAntithetic (runCovarianceCached field u a x anchor J (fun i => (G i, -G i)))

omit [DecidableEq ι] in
/-- The antithetic probe `(m̂⁺ - m̂⁻)/(2√a)`. -/
def antitheticCovarianceProbe (field : ℝ → E → E) (u a : ℝ) (x anchor G : E) : E :=
  (2 * Real.sqrt a)⁻¹ • (covarianceProbeEstimate field u a x anchor G -
    covarianceProbeEstimate field u a x anchor (-G))

omit [DecidableEq ι] in
/-- **The existing paired probe at `(G, -G)` is `√2` times the antithetic probe.** -/
theorem antitheticCovarianceProbe_eq_paired (field : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x anchor G : E) :
    pairedCovarianceProbe field u a x anchor (G, -G) =
      Real.sqrt 2 • antitheticCovarianceProbe field u a x anchor G := by
  unfold pairedCovarianceProbe antitheticCovarianceProbe
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt (2 * a) = Real.sqrt 2 * Real.sqrt a := Real.sqrt_mul (by norm_num) a
  have hapos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hpos2 : 0 < Real.sqrt 2 := by positivity
  rw [hs, smul_smul]
  congr 1
  field_simp
  linarith

omit [DecidableEq ι] in
theorem runCovarianceAntithetic_probes (field : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x anchor : E) (J : ℕ)
    (G : Fin J → E) (i : Fin J) :
    (runCovarianceAntithetic field u a x anchor J G).probes i =
      antitheticCovarianceProbe field u a x anchor (G i) := by
  have h := antitheticCovarianceProbe_eq_paired field u a ha x anchor (G i)
  have hpos2 : 0 < Real.sqrt 2 := by positivity
  change (Real.sqrt 2)⁻¹ • pairedCovarianceProbe field u a x anchor (G i, -G i) = _
  rw [h, smul_smul, inv_mul_cancel₀ hpos2.ne', one_smul]

omit [DecidableEq ι] in
/-- The statistic of the antithetic run is the root mean square of the antithetic probes. -/
theorem runCovarianceAntithetic_statistic_eq (field : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x anchor : E)
    (J : ℕ) (G : Fin J → E) :
    (runCovarianceAntithetic field u a x anchor J G).statistic =
      rootMeanSquare J (fun i G => antitheticCovarianceProbe field u a x anchor (G i)) G := by
  have hpos2 : 0 < Real.sqrt 2 := by positivity
  unfold runCovarianceAntithetic covarianceRunAntithetic rootMeanSquare
  change (Real.sqrt 2)⁻¹ * Real.sqrt ((J : ℝ)⁻¹ * ∑ i, ‖pairedCovarianceProbe field u a x anchor (G i, -G i)‖ ^ 2) = _
  have hnorm : ∀ i, ‖antitheticCovarianceProbe field u a x anchor (G i)‖ ^ 2 =
      ((Real.sqrt 2)⁻¹) ^ 2 * ‖pairedCovarianceProbe field u a x anchor (G i, -G i)‖ ^ 2 := by
    intro i
    rw [antitheticCovarianceProbe_eq_paired field u a ha x anchor (G i), norm_smul, Real.norm_eq_abs,
      abs_of_pos hpos2]
    field_simp
  simp only [hnorm, ← Finset.mul_sum]
  rw [show (J : ℝ)⁻¹ * (((Real.sqrt 2)⁻¹) ^ 2 * ∑ i, ‖pairedCovarianceProbe field u a x anchor (G i, -G i)‖ ^ 2) =
      ((Real.sqrt 2)⁻¹) ^ 2 * ((J : ℝ)⁻¹ * ∑ i, ‖pairedCovarianceProbe field u a x anchor (G i, -G i)‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hpos2.le)]

omit [DecidableEq ι] in
/-- The antithetic run stores the same query points and the same returned estimates as the paired run. -/
theorem runCovarianceAntithetic_plusEstimates (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (G : Fin J → E) (i : Fin J) :
    (runCovarianceAntithetic field u a x anchor J G).plusEstimates i =
      covarianceProbeEstimate field u a x anchor (G i) := rfl

omit [DecidableEq ι] in
theorem runCovarianceAntithetic_minusEstimates (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (G : Fin J → E) (i : Fin J) :
    (runCovarianceAntithetic field u a x anchor J G).minusEstimates i =
      covarianceProbeEstimate field u a x anchor (-G i) := rfl

/-! ### Exact counterpart, error, and the Gaussian event on the direction array -/

omit [DecidableEq ι] in
def exactAntitheticCovarianceProbe (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x anchor G : E) : E :=
  antitheticCovarianceProbe (Channel.posteriorMean prior) u a x anchor G

omit [DecidableEq ι] in
/-- Error of the exact antithetic probe relative to `C_u(x) G`. -/
def antitheticCovarianceProbeError (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x anchor G : E) : E :=
  exactAntitheticCovarianceProbe prior u a x anchor G -
    Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior u x) G

omit [DecidableEq ι] in
/-- **The antithetic error is half the difference of the one-sided normalized errors at `G` and `-G`.** -/
theorem antitheticCovarianceProbeError_eq (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (x anchor G : E) :
    antitheticCovarianceProbeError prior u a x anchor G = (1 / 2 : ℝ) •
      (normalizedCovarianceProbeError prior u a x anchor G -
        normalizedCovarianceProbeError prior u a x anchor (-G)) := by
  have hapos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  unfold antitheticCovarianceProbeError exactAntitheticCovarianceProbe antitheticCovarianceProbe
    normalizedCovarianceProbeError covarianceProbeEstimate
  unfold Oracle.exactEstimateAtAnchor
  simp only [map_neg]
  rw [mul_inv]
  module

/-- **Coarse `L^p` bound of the antithetic error on `γ`**: the one-sided budget, since `γ` is invariant under `G ↦ -G`. -/
theorem antitheticCovarianceProbeError_coarse_bound
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate)) (B : ℝ) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p)) :
    MemLp (antitheticCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) γ ∧
      eLpNorm (antitheticCovarianceProbeError prior u a x anchor) (ENNReal.ofReal p) γ ≤
        ENNReal.ofReal (covarianceProbeCoarseBudget prior u a p c C₀ rate D B x) := by
  obtain ⟨hm, hbound⟩ := normalizedCovarianceProbeError_coarse_bound prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec B hB hfloor hanchor
  let e := normalizedCovarianceProbeError prior u a x anchor
  have hneg := stdGaussian_measurePreserving_neg (ι := ι)
  have hm' := hm.comp_measurePreserving hneg
  have heq : antitheticCovarianceProbeError prior u a x anchor = (1 / 2 : ℝ) • (e - e ∘ (fun g : E => -g)) := by
    funext G
    exact antitheticCovarianceProbeError_eq prior u a ha x anchor G
  rw [heq]
  refine ⟨(hm.sub hm').const_smul _, ?_⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  have hBb : 0 ≤ covarianceProbeCoarseBudget prior u a p c C₀ rate D B x := by
    have hp0 : 0 ≤ p := by linarith
    unfold covarianceProbeCoarseBudget Posterior.conditioningCoarseComparisonRadius
    positivity
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply (mul_le_mul' le_rfl (eLpNorm_sub_le hp1)).trans
  rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hneg]
  apply (mul_le_mul' le_rfl (add_le_add hbound hbound)).trans_eq
  rw [← ENNReal.ofReal_add hBb hBb, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

/-- Root mean square of the actual exact-minus-ideal antithetic probe errors on a direction array. -/
def antitheticCovarianceProbeErrorRMS (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x anchor : E) (J : ℕ) : (Fin J → E) → ℝ :=
  rootMeanSquare J (fun i G => antitheticCovarianceProbeError prior u a x anchor (G i))

/-- Actual coarse RMS tail on the direction-array law `Measure.pi γ`. -/
theorem antitheticCovarianceProbeErrorRMS_coarse_relative_tail
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate)) (B : ℝ) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J) (κ : ℝ) (hκ : 0 < κ) :
    (Measure.pi (fun _ : Fin J => γ))
      {G | κ * covarianceProbeCoarseBudget prior u a p c C₀ rate D B x <
        antitheticCovarianceProbeErrorRMS prior u a x anchor J G} ≤
      ENNReal.ofReal (κ ^ (-p)) := by
  obtain ⟨hm, hbound⟩ := antitheticCovarianceProbeError_coarse_bound prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec B hB hfloor hanchor
  have hp0 : 0 ≤ p := by linarith
  have hBpos : 0 < covarianceProbeCoarseBudget prior u a p c C₀ rate D B x := by
    unfold covarianceProbeCoarseBudget Posterior.conditioningCoarseComparisonRadius
    positivity
  have hnode (i : Fin J) := (measurePreserving_eval (fun _ : Fin J => γ) i)
  refine rootMeanSquare_relative_tail_bound _ J hJ p _ κ hp hBpos hκ _
    (fun i => hm.comp_measurePreserving (hnode i)) (fun i => ?_)
  exact (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (hnode i)).trans_le hbound

/-! ### The statistic, the ideal event and the sandwich -/

omit [DecidableEq ι] in
/-- `Ŝ_cov` for antithetic seeds: the root mean square of `(m̂⁺ - m̂⁻)/(2√a)`. -/
def covarianceEstimateStatisticA (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ) (G : Fin J → E) : ℝ :=
  rootMeanSquare J (fun i G => antitheticCovarianceProbe field u a x anchor (G i)) G

omit [DecidableEq ι] in
def covarianceIdealRMSA (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) (x : E) (J : ℕ)
    (G : Fin J → E) : ℝ :=
  rootMeanSquare J (fun i G => Posterior.gaussianMatrixLinearMap
    (Posterior.channelCovarianceMatrix prior u x) (G i)) G

/-- The moment-only ideal event on the direction array. -/
def covarianceIdealBadA (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) (x : E) (J : ℕ) :
    Set (Fin J → E) :=
  {G | gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J G <
        Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) / 2 ∨
    2 * Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) <
      gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J G}

def covarianceGaussianBadA (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c C₀ rate D B : ℝ) (x anchor : E) (J : ℕ) : Set (Fin J → E) :=
  {G | 2 * covarianceProbeCoarseBudget prior u a p c C₀ rate D B x <
    antitheticCovarianceProbeErrorRMS prior u a x anchor J G} ∪ covarianceIdealBadA prior u x J

/-- `θ` of the antithetic test: `2 ·` budget `= θ |C|_F + 2 e^{-rate p}`. -/
def covarianceTestThetaA (a p c C₀ rate D B : ℝ) : ℝ :=
  144 * Real.sqrt a * p * Posterior.conditioningCoarseComparisonRadius c C₀ rate D p B

/-- The additive error `2 e^{-rate p} + c_cov L` (no `√2`). -/
def covarianceTestAdditiveErrorA (p rate cCov L : ℝ) : ℝ :=
  2 * Real.exp (-rate * p) + cCov * L

/-- Score errors at the two actual queries `G` and `-G` of each probe. -/
def covarianceReturnedErrorBoundsA (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a cCov L : ℝ) (x anchor : E) (J : ℕ) (G : Fin J → E) : Prop :=
  ∀ i, ‖covarianceProbeEstimate field u a x anchor (G i) -
    covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (G i)‖ ≤ cCov * Real.sqrt a * L ∧
    ‖covarianceProbeEstimate field u a x anchor (-G i) -
    covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (-G i)‖ ≤ cCov * Real.sqrt a * L

omit [DecidableEq ι] in
/-- The antithetic probe changes by at most `c_cov L` when both returned estimates change by at most `c_cov √a L`. -/
theorem antitheticCovarianceProbe_perturbation_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a cCov L : ℝ) (ha : 0 < a) (x anchor G : E)
    (hp : ‖covarianceProbeEstimate field u a x anchor G -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor G‖ ≤ cCov * Real.sqrt a * L)
    (hm : ‖covarianceProbeEstimate field u a x anchor (-G) -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (-G)‖ ≤ cCov * Real.sqrt a * L) :
    ‖antitheticCovarianceProbe field u a x anchor G - exactAntitheticCovarianceProbe prior u a x anchor G‖ ≤
      cCov * L := by
  have hapos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have heq : antitheticCovarianceProbe field u a x anchor G - exactAntitheticCovarianceProbe prior u a x anchor G =
      (2 * Real.sqrt a)⁻¹ •
        ((covarianceProbeEstimate field u a x anchor G -
            covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor G) -
          (covarianceProbeEstimate field u a x anchor (-G) -
            covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (-G))) := by
    unfold exactAntitheticCovarianceProbe antitheticCovarianceProbe
    module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.sqrt a)⁻¹)]
  apply ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hp hm) (by positivity))).trans_eq
  field_simp
  ring

/-- Derived Gaussian bad-event mass on the direction array, before any decision or score-error restriction. -/
theorem covarianceGaussianBadA_measure_le
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate)) (B : ℝ) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J) :
    (Measure.pi (fun _ : Fin J => γ)) (covarianceGaussianBadA prior u a p c C₀ rate D B x anchor J) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) := by
  have hR := antitheticCovarianceProbeErrorRMS_coarse_relative_tail prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec B hB hfloor hanchor J hJ 2 (by norm_num)
  have hI := gaussian_probe_moment_half_double (Posterior.channelCovarianceMatrix prior u x)
    (channelCovarianceMatrix_posSemidef prior u x) J hJ
  unfold covarianceGaussianBadA
  apply ((measure_union_le _ _).trans (add_le_add hR hI)).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

omit [DecidableEq ι] in
theorem covarianceIdealRMSA_bounds (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x : E) (J : ℕ) (G : Fin J → E) (hgood : G ∉ covarianceIdealBadA prior u x J) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) / Real.sqrt 2 ≤
      covarianceIdealRMSA prior u x J G ∧
    covarianceIdealRMSA prior u x J G ≤ Real.sqrt 2 *
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) := by
  let F := Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x))
  let M := covarianceIdealRMSA prior u x J G
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hF₂ : F ^ 2 = Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) :=
    Real.sq_sqrt (by unfold Posterior.frobeniusSq; positivity)
  have hM₂ : M ^ 2 = gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J G :=
    Real.sq_sqrt (by positivity)
  have hlow : Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) / 2 ≤
      gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J G :=
    le_of_not_gt (fun hh => hgood (Or.inl hh))
  have hupp : gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J G ≤
      2 * Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) :=
    le_of_not_gt (fun hh => hgood (Or.inr hh))
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := by positivity
  change F / Real.sqrt 2 ≤ M ∧ M ≤ Real.sqrt 2 * F
  constructor
  · apply (div_le_iff₀ hspos).mpr
    apply (sq_le_sq₀ hF (mul_nonneg hM hspos.le)).mp
    rw [mul_pow, hs]
    nlinarith
  · apply (sq_le_sq₀ hM (mul_nonneg hspos.le hF)).mp
    rw [mul_pow, hs]
    nlinarith

omit [DecidableEq ι] in
private theorem rmsA_difference_comm {T : Type*} (J : ℕ) (f g : Fin J → T → E) (ω : T) :
    rootMeanSquare J (fun i ω => f i ω - g i ω) ω = rootMeanSquare J (fun i ω => g i ω - f i ω) ω := by
  unfold rootMeanSquare
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_rev]

omit [DecidableEq ι] in
/-- **Sandwich on the direction array**: outside the Gaussian event, same-query returned errors give
`(1/√2 - θ)|C|_F - E ≤ Ŝ_cov ≤ (√2 + θ)|C|_F + E`. -/
theorem covarianceEstimateStatisticA_sandwich (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c C₀ rate D B cCov L : ℝ) (ha : 0 < a)
    (x anchor : E) (J : ℕ) (hJ : 0 < J) (hC : 0 ≤ cCov) (hL : 0 ≤ L)
    (G : Fin J → E) (hgood : G ∉ covarianceGaussianBadA prior u a p c C₀ rate D B x anchor J)
    (hreturn : covarianceReturnedErrorBoundsA prior field u a cCov L x anchor J G) :
    (1 / Real.sqrt 2 - covarianceTestThetaA a p c C₀ rate D B) *
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) -
        covarianceTestAdditiveErrorA p rate cCov L ≤ covarianceEstimateStatisticA field u a x anchor J G ∧
    covarianceEstimateStatisticA field u a x anchor J G ≤
      (Real.sqrt 2 + covarianceTestThetaA a p c C₀ rate D B) *
        Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) +
          covarianceTestAdditiveErrorA p rate cCov L := by
  let f := fun (i : Fin J) (g : Fin J → E) => antitheticCovarianceProbe field u a x anchor (g i)
  let e := fun (i : Fin J) (g : Fin J → E) => exactAntitheticCovarianceProbe prior u a x anchor (g i)
  let ideal := fun (i : Fin J) (g : Fin J → E) =>
    Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior u x) (g i)
  let F := Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x))
  let R := antitheticCovarianceProbeErrorRMS prior u a x anchor J G
  let S := covarianceEstimateStatisticA field u a x anchor J G
  let I := covarianceIdealRMSA prior u x J G
  have hSI := rootMeanSquare_le_add_difference J f e G
  have hIS := rootMeanSquare_le_add_difference J e f G
  have hEI := rootMeanSquare_le_add_difference J e ideal G
  have hIE := rootMeanSquare_le_add_difference J ideal e G
  rw [rmsA_difference_comm J e f G] at hIS
  rw [rmsA_difference_comm J ideal e G] at hIE
  have hpert : rootMeanSquare J (fun i g => f i g - e i g) G ≤ cCov * L := by
    apply rootMeanSquare_le_of_node_bounds J hJ _ G _ (by positivity)
    intro i
    exact antitheticCovarianceProbe_perturbation_le prior field u a cCov L ha x anchor (G i)
      (hreturn i).1 (hreturn i).2
  have hR : R ≤ 2 * covarianceProbeCoarseBudget prior u a p c C₀ rate D B x :=
    le_of_not_gt (fun hh => hgood (Or.inl hh))
  have hIG : G ∉ covarianceIdealBadA prior u x J := fun hh => hgood (Or.inr hh)
  obtain ⟨hIlow, hIupp⟩ := covarianceIdealRMSA_bounds prior u x J G hIG
  have hRbound : R ≤ covarianceTestThetaA a p c C₀ rate D B * F + 2 * Real.exp (-rate * p) := by
    apply hR.trans_eq
    unfold covarianceProbeCoarseBudget covarianceTestThetaA
    dsimp [F]
    ring
  change (1 / Real.sqrt 2 - covarianceTestThetaA a p c C₀ rate D B) * F -
    covarianceTestAdditiveErrorA p rate cCov L ≤ S ∧
    S ≤ (Real.sqrt 2 + covarianceTestThetaA a p c C₀ rate D B) * F + covarianceTestAdditiveErrorA p rate cCov L
  change S ≤ rootMeanSquare J e G + _ at hSI
  change rootMeanSquare J e G ≤ S + _ at hIS
  change rootMeanSquare J e G ≤ I + R at hEI
  change I ≤ rootMeanSquare J e G + R at hIE
  change F / Real.sqrt 2 ≤ I at hIlow
  change I ≤ Real.sqrt 2 * F at hIupp
  unfold covarianceTestAdditiveErrorA
  constructor
  · have hh : F / Real.sqrt 2 - covarianceTestThetaA a p c C₀ rate D B * F -
        (2 * Real.exp (-rate * p) + cCov * L) ≤ S := by
      linarith
    convert hh using 1
    ring
  · nlinarith

private theorem covarianceA_sandwich_decisions (S F θ errorBudget L κ : ℝ) (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hκ : 0 < κ) (hθ : θ ≤ 1 / 8) (hE : errorBudget ≤ κ * L / 4)
    (hlo : (1 / Real.sqrt 2 - θ) * F - errorBudget ≤ S) (hup : S ≤ (Real.sqrt 2 + θ) * F + errorBudget) :
    (S ≤ κ * L → F ≤ 3 * κ * L) ∧ (F ≤ κ * L / 4 → S ≤ κ * L) := by
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsupper : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hinv : 5 / 8 ≤ 1 / Real.sqrt 2 := by
    apply (le_div_iff₀ hspos).mpr
    nlinarith
  have hloSlope : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 - θ := by linarith
  have hupSlope : Real.sqrt 2 + θ ≤ 2 := by linarith
  have hLoF := mul_le_mul_of_nonneg_right hloSlope hF
  have hUpF := mul_le_mul_of_nonneg_right hupSlope hF
  have hkL : 0 ≤ κ * L := mul_nonneg hκ.le hL
  constructor <;> intro hh <;> nlinarith

/-- **Covariance-test guarantee on the direction-array law.**  The Gaussian event of the antithetic statistic
`Ŝ_cov = RMS((m̂⁺ - m̂⁻)/(2√a))` has probability at most `2^{-p} + 2e^{-J/16}` under `Measure.pi (stdGaussian E)`; outside it
and under the returned-error bounds, acceptance `Ŝ_cov ≤ κL` gives `|C_u(x)|_F ≤ 3κL` and `|C_u(x)|_F ≤ κL/4` forces
acceptance.  Hypotheses: `θ_A ≤ 1/8` and `2e^{-rate p} + c_cov L ≤ κL/4`. -/
theorem covarianceTestA_gaussian_guarantee
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate)) (B : ℝ) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J)
    (field : ℝ → E → E) (L cCov κ : ℝ) (hL : 1 ≤ L) (hCov : 0 ≤ cCov) (hκ : 0 < κ)
    (hθ : covarianceTestThetaA a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveErrorA p rate cCov L ≤ κ * L / 4) :
    (Measure.pi (fun _ : Fin J => γ)) (covarianceGaussianBadA prior u a p c C₀ rate D B x anchor J) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) ∧
    ∀ G : Fin J → E, G ∉ covarianceGaussianBadA prior u a p c C₀ rate D B x anchor J →
      covarianceReturnedErrorBoundsA prior field u a cCov L x anchor J G →
      (covarianceEstimateStatisticA field u a x anchor J G ≤ κ * L →
        Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ 3 * κ * L) ∧
      (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ κ * L / 4 →
        covarianceEstimateStatisticA field u a x anchor J G ≤ κ * L) := by
  refine ⟨covarianceGaussianBadA_measure_le prior u a p c K C₀ rate D x anchor ha hp hc hrate hD
    hK1 hKD hexp hK hprec B hB hfloor hanchor J hJ, ?_⟩
  intro G hgood hreturn
  have hs := covarianceEstimateStatisticA_sandwich prior field u a p c C₀ rate D B cCov L ha x anchor J hJ
    hCov (by linarith) G hgood hreturn
  exact covarianceA_sandwich_decisions _ _ _ _ _ κ (Real.sqrt_nonneg _) (by linarith)
    hκ hθ hE hs.1 hs.2

omit [DecidableEq ι] in
/-- The statistic of the antithetic run is `covarianceEstimateStatisticA`. -/
theorem runCovarianceAntithetic_statistic (field : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x anchor : E)
    (J : ℕ) (G : Fin J → E) :
    (runCovarianceAntithetic field u a x anchor J G).statistic = covarianceEstimateStatisticA field u a x anchor J G :=
  runCovarianceAntithetic_statistic_eq field u a ha x anchor J G

end SqrtDiffusion.Tests
