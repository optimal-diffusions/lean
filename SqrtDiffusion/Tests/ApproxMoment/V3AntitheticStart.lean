import SqrtDiffusion.Tests.ApproxMoment.V3Start
import SqrtDiffusion.Tests.CovarianceAntithetic
import SqrtDiffusion.Tests.CovarianceAntitheticHistory

/-! # `main_upper_v3`: the second moment test with antithetic probes, on the direction-array law

Restatement of `approxMom_gaussian_guarantee` (Euler and auxiliary points, `Decision.lean`) and of
`approxMomV3Start_gaussian_guarantee` (starting point, `V3Start.lean`) for the manuscript's antithetic seeds
`G_i^± = ±G_i`, `D̂m_i = (m̂_i^{est,+} - m̂_i^{est,-})/(2√a)`, `G_i ~ N(0,I)` (`CovarianceAntithetic.lean`).

**What transfers.**  The deterministic cores `approxMom_core_sound`, `approxMom_core_complete` (`Statistic.lean`), the matrix
certificates `approxMomMatrix_certificates`, `approxMomV3Start_target_le` and the likelihood tail
`approxMomProbe_gaussian_tail` of the retained probe (one coordinate `G_{i₀} ~ N(0,I)`) are reused as they are.
**What is re-proved.**  Everything that mentions the statistic or the law of the whole array: the sandwich/decision wrappers
(`approxMomA_decision_of_sandwich`), the Gaussian event (`covarianceGaussianBadA`, `CovarianceAntithetic.lean`) and its mass
bound, and the retained-probe error bound, on `Measure.pi (fun _ => stdGaussian E)`.

Constants: `θ_A = covarianceTestThetaA ≤ 1/8` and `E_A = 2e^{-rate p} + c_cov L ≤ κL/4`; the second moment test constants
(`|A|_F ≤ 11κL` for soundness, `κL/20` for completeness) are those of `Statistic.lean`.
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
/-- The reused probe `m̂₁^{est,+}`: the returned estimate at the positive query `G_{i₀}`. -/
def approxMomRetainedProbeA (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ) (i₀ : Fin J)
    (G : Fin J → E) : E :=
  covarianceProbeEstimate field u a x anchor (G i₀)

omit [DecidableEq ι] in
/-- `eq:approximate-moment-statistic` with the antithetic `Ŝ_cov`. -/
def approxMomStatisticA (field : ℝ → E → E) (s v a : ℝ) (x anchor cache : E) (J : ℕ) (i₀ : Fin J)
    (G : Fin J → E) : ℝ :=
  (v⁻¹) ^ 2 * covarianceEstimateStatisticA field (s + Real.log v) a x anchor J G +
    ‖v⁻¹ • approxMomRetainedProbeA field (s + Real.log v) a x anchor J i₀ G - cache‖ ^ 2

omit [DecidableEq ι] in
private theorem approxMomA_offset_sub_le (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv1 : 1 ≤ v) (cache x p : E) :
    ‖approxMomOffset prior s v cache x - (v⁻¹ • p - cache)‖ ≤
      ‖p - Channel.posteriorMean prior (s + Real.log v) x‖ := by
  have hv0 : 0 < v := by linarith
  have hinv : v⁻¹ ≤ 1 := (inv_le_one₀ hv0).mpr hv1
  have heq : approxMomOffset prior s v cache x - (v⁻¹ • p - cache) =
      v⁻¹ • (Channel.posteriorMean prior (s + Real.log v) x - p) := by
    unfold approxMomOffset testedBaseMean
    module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0), norm_sub_rev]
  calc v⁻¹ * ‖p - Channel.posteriorMean prior (s + Real.log v) x‖
      ≤ 1 * ‖p - Channel.posteriorMean prior (s + Real.log v) x‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ = _ := one_mul _

omit [DecidableEq ι] in
/-- **Deterministic soundness and completeness of `Ŝ_mom` with antithetic probes**, from a sandwich for `Ŝ_cov` and an
accuracy bound for the retained probe: `Ŝ_mom ≤ κL → |A|_F ≤ 11κL`, `|A|_F ≤ κL/20 → Ŝ_mom ≤ κL`. -/
theorem approxMomA_decision_of_sandwich (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a κ L θ Eadd ρ₀ ρ₁ : ℝ) (x anchor cache : E) (J : ℕ)
    (i₀ : Fin J) (G : Fin J → E)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hκ : 0 < κ) (hL : 0 ≤ L) (hθ : θ ≤ 1 / 8)
    (hE : Eadd ≤ κ * L / 4) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁)
    (hlo : (1 / Real.sqrt 2 - θ) * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) - Eadd ≤
      covarianceEstimateStatisticA field (s + Real.log v) a x anchor J G)
    (hup : covarianceEstimateStatisticA field (s + Real.log v) a x anchor J G ≤
      (Real.sqrt 2 + θ) * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) + Eadd)
    (hprobe : ‖approxMomRetainedProbeA field (s + Real.log v) a x anchor J i₀ G -
        Channel.posteriorMean prior (s + Real.log v) x‖ ≤
      ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)))
    (hρ : (ρ₀ + ρ₁ * (9 * κ * L)) ^ 2 ≤ κ * L / 8) :
    (approxMomStatisticA field s v a x anchor cache J i₀ G ≤ κ * L →
        approxMomTarget prior s v cache x ≤ 11 * (κ * L)) ∧
      (approxMomTarget prior s v cache x ≤ κ * L / 20 →
        approxMomStatisticA field s v a x anchor cache J i₀ G ≤ κ * L) := by
  have hdiff := approxMomA_offset_sub_le prior s v hv1 cache x
    (approxMomRetainedProbeA field (s + Real.log v) a x anchor J i₀ G)
  have hcert := approxMomMatrix_certificates prior s v cache x
  rw [frobenius_testedBaseCovariance] at hcert
  have hFnn : 0 ≤ Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) := Real.sqrt_nonneg _
  have hS : 0 ≤ covarianceEstimateStatisticA field (s + Real.log v) a x anchor J G := Real.sqrt_nonneg _
  constructor
  · intro hacc
    have hZ : ‖approxMomOffset prior s v cache x‖ ≤
        ‖v⁻¹ • approxMomRetainedProbeA field (s + Real.log v) a x anchor J i₀ G - cache‖ +
          (ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
            (Posterior.channelCovarianceMatrix prior (s + Real.log v) x))) := by
      have h2 := hdiff.trans hprobe
      have h3 := norm_sub_norm_le (approxMomOffset prior s v cache x)
        (v⁻¹ • approxMomRetainedProbeA field (s + Real.log v) a x anchor J i₀ G - cache)
      linarith
    exact (approxMom_core_sound v κ L θ Eadd ρ₀ ρ₁ _ _ _ _ _ hv1 hv2 hκ hL hθ hE hρ₀ hρ₁ hFnn hS
      (norm_nonneg _) hlo hacc hZ hcert.2.2 hρ).2.2
  · intro hA
    have hWZ : ‖v⁻¹ • approxMomRetainedProbeA field (s + Real.log v) a x anchor J i₀ G - cache‖ ≤
        ‖approxMomOffset prior s v cache x‖ +
          (ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
            (Posterior.channelCovarianceMatrix prior (s + Real.log v) x))) := by
      have h1 := norm_le_insert' (v⁻¹ • approxMomRetainedProbeA field (s + Real.log v) a x anchor J i₀ G - cache)
        (approxMomOffset prior s v cache x)
      have h2 : ‖(v⁻¹ • approxMomRetainedProbeA field (s + Real.log v) a x anchor J i₀ G - cache) -
          approxMomOffset prior s v cache x‖ ≤
          ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
            (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) := by
        rw [norm_sub_rev]
        exact hdiff.trans hprobe
      linarith
    exact approxMom_core_complete v κ L θ Eadd ρ₀ ρ₁ _ _ _ _ _ hv1 hv2 hκ hL hθ hE hρ₀ hρ₁ hFnn
      (norm_nonneg _) hup hcert.1 hcert.2.1 hA hWZ hρ

/-! ### The retained probe and the Gaussian event -/

omit [DecidableEq ι] in
/-- Tail event of the retained probe at its exact-score value (one Gaussian direction `G_{i₀}`). -/
def approxMomProbeBadA (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c R κp : ℝ) (x anchor : E) (J : ℕ) (i₀ : Fin J) : Set (Fin J → E) :=
  {G | κp * Oracle.likelihoodErrorScale prior u a p c R x <
    ‖Oracle.exactEstimateAtAnchor prior u a x anchor (G i₀) - Channel.posteriorMean prior u x‖}

def approxMomGaussianBadA (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c C₀ rate D B R κp : ℝ) (x anchor : E) (J : ℕ) (i₀ : Fin J) : Set (Fin J → E) :=
  covarianceGaussianBadA prior u a p c C₀ rate D B x anchor J ∪
    approxMomProbeBadA prior u a p c R κp x anchor J i₀

/-- The retained probe is one coordinate `G_{i₀} ~ N(0,I)` of the direction array. -/
theorem approxMomProbeBadA_measure_le (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c K R κp : ℝ) (x anchor : E) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hR : 0 ≤ R) (hsmall : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2) (hκp : 1 < κp)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤ R)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (J : ℕ) (i₀ : Fin J) :
    (Measure.pi (fun _ : Fin J => γ)) (approxMomProbeBadA prior u a p c R κp x anchor J i₀) ≤
      ENNReal.ofReal κp ^ (-p) := by
  have hmp := measurePreserving_eval (fun _ : Fin J => γ) i₀
  have htail := approxMomProbe_gaussian_tail prior u a p c K R κp x anchor ha hp hc hK1 hR hsmall
    hcut hκp hanchor hexp hK
  have hS : MeasurableSet {g : E | κp * Oracle.likelihoodErrorScale prior u a p c R x <
      ‖Oracle.exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x‖} :=
    measurableSet_lt measurable_const
      (((approxMom_measurable_exactEstimate prior u a x anchor)).sub measurable_const).norm
  have heq : approxMomProbeBadA prior u a p c R κp x anchor J i₀ =
      (fun G : Fin J → E => G i₀) ⁻¹'
        {g : E | κp * Oracle.likelihoodErrorScale prior u a p c R x <
          ‖Oracle.exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x‖} := rfl
  rw [heq, hmp.measure_preimage hS.nullMeasurableSet]
  exact htail

/-- Gaussian event mass: the covariance bound plus one likelihood tail. -/
theorem approxMomGaussianBadA_measure_le (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c K C₀ rate D B R κp : ℝ) (x anchor : E)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
    (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
      (Channel.posterior prior u x))
    (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
      ∂Channel.posterior prior u x) ≤ Real.exp K)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
      (Posterior.conditioningRadiusCoefficient c C₀ rate)) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (hR : 0 ≤ R) (hlikelihood : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2)
    (hκp : 1 < κp) (hanchorR : ‖anchor - Channel.posteriorMean prior u x‖ ≤ R)
    (J : ℕ) (hJ : 0 < J) (i₀ : Fin J) :
    (Measure.pi (fun _ : Fin J => γ))
        (approxMomGaussianBadA prior u a p c C₀ rate D B R κp x anchor J i₀) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
        ENNReal.ofReal κp ^ (-p) := by
  have hrad := Oracle.radial_moment_of_matched_moment prior u c K x hc hexp hK
  unfold approxMomGaussianBadA
  exact (measure_union_le _ _).trans (add_le_add
    (covarianceGaussianBadA_measure_le prior u a p c K C₀ rate D x anchor ha hp hc hrate hD hK1 hKD
      hexp hK hprec B hB hfloor hanchor J hJ)
    (approxMomProbeBadA_measure_le prior u a p c K R κp x anchor ha hp hc hK1 hR hlikelihood hcut
      hκp hanchorR hrad.1 hrad.2 J i₀))

omit [DecidableEq ι] in
/-- Outside the retained-probe tail event and under the returned-error bound of the probe, the retained probe has accuracy
`offset + slope · |C_u(x)|_F`. -/
theorem approxMomRetainedProbeA_error_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c R κp cCov L : ℝ) (x anchor : E) (J : ℕ) (i₀ : Fin J)
    (G : Fin J → E)
    (hgood : G ∉ approxMomProbeBadA prior u a p c R κp x anchor J i₀)
    (hret : ‖covarianceProbeEstimate field u a x anchor (G i₀) -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (G i₀)‖ ≤ cCov * Real.sqrt a * L) :
    ‖approxMomRetainedProbeA field u a x anchor J i₀ G - Channel.posteriorMean prior u x‖ ≤
      approxMomProbeOffset a p c R cCov L κp +
        approxMomProbeSlope a p c κp * Real.sqrt (Posterior.frobeniusSq
          (Posterior.channelCovarianceMatrix prior u x)) := by
  have hexact : ‖Oracle.exactEstimateAtAnchor prior u a x anchor (G i₀) -
      Channel.posteriorMean prior u x‖ ≤ κp * Oracle.likelihoodErrorScale prior u a p c R x :=
    le_of_not_gt hgood
  have htri := norm_add_le
    (covarianceProbeEstimate field u a x anchor (G i₀) -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (G i₀))
    (Oracle.exactEstimateAtAnchor prior u a x anchor (G i₀) - Channel.posteriorMean prior u x)
  have heq : (covarianceProbeEstimate field u a x anchor (G i₀) -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (G i₀)) +
      (Oracle.exactEstimateAtAnchor prior u a x anchor (G i₀) - Channel.posteriorMean prior u x) =
      approxMomRetainedProbeA field u a x anchor J i₀ G - Channel.posteriorMean prior u x := by
    unfold approxMomRetainedProbeA
    change _ + (covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (G i₀) -
      Channel.posteriorMean prior u x) = _
    abel
  rw [heq] at htri
  refine htri.trans ?_
  have hℓ : κp * Oracle.likelihoodErrorScale prior u a p c R x =
      approxMomProbeSlope a p c κp * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior u x)) +
      approxMomProbeSlope a p c κp * Real.exp (-c * R ^ 2 / 8) := by
    unfold Oracle.likelihoodErrorScale approxMomProbeSlope
    ring
  unfold approxMomProbeOffset
  linarith

/-- **Euler and auxiliary points, antithetic Gaussian guarantee**: outside `approxMomGaussianBadA` and under the returned-error
bounds at the queries `±G_i`, `Ŝ_mom ≤ κL → |A|_F ≤ 11κL` and `|A|_F ≤ κL/20 → Ŝ_mom ≤ κL`. -/
theorem approxMomA_gaussian_guarantee (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a p c K C₀ rate D B R κp cCov κ L : ℝ) (x anchor cache : E)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
    (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
      (x - Channel.posteriorMean prior (s + Real.log v) x)
      (Channel.posteriorFluctuation prior (s + Real.log v) x y)))
      (Channel.posterior prior (s + Real.log v) x))
    (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
      (x - Channel.posteriorMean prior (s + Real.log v) x)
      (Channel.posteriorFluctuation prior (s + Real.log v) x y))
      ∂Channel.posterior prior (s + Real.log v) x) ≤ Real.exp K)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
      (Posterior.conditioningRadiusCoefficient c C₀ rate)) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior (s + Real.log v) x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (hR : 0 ≤ R) (hlikelihood : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2)
    (hκp : 1 < κp) (hanchorR : ‖anchor - Channel.posteriorMean prior (s + Real.log v) x‖ ≤ R)
    (J : ℕ) (hJ : 0 < J) (i₀ : Fin J) (hL : 1 ≤ L) (hCov : 0 ≤ cCov) (hκ : 0 < κ)
    (hθ : covarianceTestThetaA a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveErrorA p rate cCov L ≤ κ * L / 4)
    (hρ : (approxMomProbeOffset a p c R cCov L κp +
      approxMomProbeSlope a p c κp * (9 * κ * L)) ^ 2 ≤ κ * L / 8) :
    (Measure.pi (fun _ : Fin J => γ))
        (approxMomGaussianBadA prior (s + Real.log v) a p c C₀ rate D B R κp x anchor J i₀) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
        ENNReal.ofReal κp ^ (-p) ∧
    ∀ G : Fin J → E,
      G ∉ approxMomGaussianBadA prior (s + Real.log v) a p c C₀ rate D B R κp x anchor J i₀ →
      covarianceReturnedErrorBoundsA prior field (s + Real.log v) a cCov L x anchor J G →
      (approxMomStatisticA field s v a x anchor cache J i₀ G ≤ κ * L →
        approxMomTarget prior s v cache x ≤ 11 * (κ * L)) ∧
      (approxMomTarget prior s v cache x ≤ κ * L / 20 →
        approxMomStatisticA field s v a x anchor cache J i₀ G ≤ κ * L) := by
  refine ⟨approxMomGaussianBadA_measure_le prior (s + Real.log v) a p c K C₀ rate D B R κp x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec hB hfloor hanchor hR hlikelihood hcut hκp hanchorR J hJ i₀,
    ?_⟩
  intro G hgood hret
  have hcovgood : G ∉ covarianceGaussianBadA prior (s + Real.log v) a p c C₀ rate D B x anchor J :=
    fun h => hgood (Or.inl h)
  have hprobegood : G ∉ approxMomProbeBadA prior (s + Real.log v) a p c R κp x anchor J i₀ :=
    fun h => hgood (Or.inr h)
  have hs := covarianceEstimateStatisticA_sandwich prior field (s + Real.log v) a p c C₀ rate D B cCov L
    ha x anchor J hJ hCov (by linarith) G hcovgood hret
  have hprobe := approxMomRetainedProbeA_error_le prior field (s + Real.log v) a p c R κp cCov L
    x anchor J i₀ G hprobegood (hret i₀).1
  exact approxMomA_decision_of_sandwich prior field s v a κ L _ _
    (approxMomProbeOffset a p c R cCov L κp) (approxMomProbeSlope a p c κp) x anchor cache J i₀ G
    hv1 hv2 hκ (by linarith) hθ hE
    (approxMomProbeOffset_nonneg a p c R cCov L κp hc.le (by linarith) hCov (by linarith))
    (approxMomProbeSlope_nonneg a p c κp hc.le (by linarith)) hs.1 hs.2 hprobe hρ

/-! ### The starting point: the covariance component only, with the raw cache -/

/-- **Starting test with the raw cache and antithetic probes, Gaussian guarantee.**  The probes are centred at
`cache` (`anchor = cache`, `‖cache - m_s(z)‖ ≤ E`).  The Gaussian event has probability at most `2^{-p} + 2e^{-J/16}` on the
direction-array law, and outside it and under the returned-error bounds: `Ŝ_cov ≤ κL` gives `|C_s(z)|_F ≤ 3κL` and
`|A_{s,z}|_F ≤ 3κL + E²`; `|C_s(z)|_F ≤ κL/4` forces acceptance. -/
theorem approxMomV3AStart_gaussian_guarantee (prior : Measure E) [IsProbabilityMeasure prior]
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
    (hθ : covarianceTestThetaA a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveErrorA p rate cCov L ≤ κ * L / 4) :
    (Measure.pi (fun _ : Fin J => γ)) (covarianceGaussianBadA prior s a p c C₀ rate D B z cache J) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) ∧
    ∀ G : Fin J → E,
      G ∉ covarianceGaussianBadA prior s a p c C₀ rate D B z cache J →
      covarianceReturnedErrorBoundsA prior field s a cCov L z cache J G →
      (covarianceEstimateStatisticA field s a z cache J G ≤ κ * L →
        Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ 3 * κ * L ∧
        approxMomTarget prior s 1 cache z ≤ 3 * κ * L + Eerr ^ 2) ∧
      (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ κ * L / 4 →
        covarianceEstimateStatisticA field s a z cache J G ≤ κ * L) := by
  have hg := covarianceTestA_gaussian_guarantee prior s a p c K C₀ rate D z cache ha hp hc hrate hD hK1 hKD
    hexp hK hprec B hB hfloor hanchor J hJ field L cCov κ hL hCov hκ hθ hE
  refine ⟨hg.1, fun G hgood hret => ?_⟩
  obtain ⟨hs, hc'⟩ := hg.2 G hgood hret
  have ht := approxMomV3Start_target_le prior s z cache Eerr hcache
  refine ⟨fun hacc => ⟨hs hacc, ?_⟩, hc'⟩
  have := hs hacc
  linarith

/-- **History form of the starting decision with antithetic probes.**  The starting point is the nominal point `barX + Δ` and the
anchor is the raw evaluation `m̂_s(barX + Δ)`.  The same budget as `approxMomV3Start_history_falseDecision_probability_le`, on the
direction-array law `Measure.pi (stdGaussian E)` and with `Ŝ_cov` the antithetic statistic. -/
theorem approxMomV3AStart_history_falseDecision_probability_le {H : Type*} [MeasurableSpace H] (μ : Measure H)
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
    (hθ : covarianceTestThetaA a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveErrorA p rate cCov L ≤ κ * L / 4)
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
    (μ.prod (Measure.pi (fun _ : Fin J => γ))) (falseDecision
      (fun q => covarianceEstimateStatisticA field u a (barX q.1 + Δ q.1) (field u (barX q.1 + Δ q.1)) J q.2)
      (fun q => Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (barX q.1 + Δ q.1))))
      κ L (κ / 4) (3 * κ)) ≤
      μ Set.univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
      2 * (J : ℝ≥0∞) * covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps2 :=
  covarianceHistoryA_falseDecision_probability_le μ prior field u a p c K C₀ rate D B cCov κ L Lret cRet Cnom T
    eps2 barX Δ (fun h => field u (barX h + Δ h)) hx hΔ (hfs.comp (hx.add hΔ)) ha hp hc hrate hD hK1 hKD
    hexp hK hprec hB hfloor hanchor J hJ hL hcCov hκ hθ hE hLret hcRet hCnom hT hsmall htrace hnom hf hint
    _heps2 herr

end SqrtDiffusion.Tests
