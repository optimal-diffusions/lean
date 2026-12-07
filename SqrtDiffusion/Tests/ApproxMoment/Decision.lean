import SqrtDiffusion.Tests.ApproxMoment.Statistic
import SqrtDiffusion.Oracle.ApproximateEstimates
import SqrtDiffusion.Tests.CovarianceDecisionHistory

/-! # Gaussian event and decisions of the approximate second-moment test

At a nominal point with a fixed computed anchor, the probe array is `J` independent pairs of
Gaussians.  The bad event is the union of the repo's covariance Gaussian event
(`covarianceGaussianBad`) and the tail event of the single retained probe
(`approxMomProbeBad`); the retained probe is one of the covariance probes, not a fresh
evaluation, so the same actual score-error bounds `covarianceReturnedErrorBounds` control it.
Outside both events and under the returned-error bounds the decision is sound and complete
(`lem:approximate-moment-test`), including the starting-point variant.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- Slope of the retained-probe accuracy in `|C_u(x)|_F`:
`κ_p · 32 (1 + 1/c) √(a p)` (`likelihoodErrorScale`). -/
def approxMomProbeSlope (a p c κp : ℝ) : ℝ :=
  κp * (32 * (1 + 1 / c) * Real.sqrt (a * p))

/-- Offset of the retained-probe accuracy: the tail of the likelihood bound plus the returned
score error `c_cov √a L`. -/
def approxMomProbeOffset (a p c R cCov L κp : ℝ) : ℝ :=
  approxMomProbeSlope a p c κp * Real.exp (-c * R ^ 2 / 8) + cCov * Real.sqrt a * L

theorem approxMomProbeSlope_nonneg (a p c κp : ℝ) (hc : 0 ≤ c) (hκp : 0 ≤ κp) :
    0 ≤ approxMomProbeSlope a p c κp := by
  unfold approxMomProbeSlope
  positivity

theorem approxMomProbeOffset_nonneg (a p c R cCov L κp : ℝ) (hc : 0 ≤ c) (hκp : 0 ≤ κp) (hC : 0 ≤ cCov)
    (hL : 0 ≤ L) : 0 ≤ approxMomProbeOffset a p c R cCov L κp := by
  have := approxMomProbeSlope_nonneg a p c κp hc hκp
  unfold approxMomProbeOffset
  positivity

/-- Tail event of the retained probe at its exact-score value (fixed anchor, one Gaussian). -/
def approxMomProbeBad (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c R κp : ℝ) (x anchor : E) (J : ℕ) (i₀ : Fin J) : Set (Fin J → E × E) :=
  {gs | κp * Oracle.likelihoodErrorScale prior u a p c R x <
    ‖Oracle.exactEstimateAtAnchor prior u a x anchor (gs i₀).1 - Channel.posteriorMean prior u x‖}

/-- Union of the covariance Gaussian event and the retained-probe tail event. -/
def approxMomGaussianBad (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c C₀ rate D B R κp : ℝ) (x anchor : E) (J : ℕ) (i₀ : Fin J) :
    Set (Fin J → E × E) :=
  covarianceGaussianBad prior u a p c C₀ rate D B x anchor J ∪
    approxMomProbeBad prior u a p c R κp x anchor J i₀

theorem approxMom_measurable_exactEstimate (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x anchor : E) :
    Measurable (fun g : E => Oracle.exactEstimateAtAnchor prior u a x anchor g) := by
  have hq : Measurable (fun g : E => (u + Real.log (Oracle.queryScale a),
      Oracle.estimateQuery a x anchor g)) := by
    unfold Oracle.estimateQuery
    fun_prop
  exact ((Oracle.measurable_posteriorMean prior).comp hq).const_smul ((Oracle.queryScale a)⁻¹)

theorem measurableSet_approxMomProbeBad (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c R κp : ℝ) (x anchor : E) (J : ℕ) (i₀ : Fin J) :
    MeasurableSet (approxMomProbeBad prior u a p c R κp x anchor J i₀) := by
  have hg : Measurable (fun gs : Fin J → E × E => (gs i₀).1) :=
    (measurable_pi_apply i₀).fst
  exact measurableSet_lt measurable_const
    (((approxMom_measurable_exactEstimate prior u a x anchor).comp hg).sub measurable_const).norm

/-- Single-Gaussian likelihood tail (real order `p`, Markov) of the exact retained-probe error
at a fixed computed anchor. -/
theorem approxMomProbe_gaussian_tail (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c K R κp : ℝ) (x anchor : E) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hR : 0 ≤ R) (hsmall : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2) (hκp : 1 < κp)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤ R)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    γ {g : E | κp * Oracle.likelihoodErrorScale prior u a p c R x <
      ‖Oracle.exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x‖} ≤
      ENNReal.ofReal κp ^ (-p) := by
  have hnorm := (Oracle.exactEstimateAtAnchor_memLp_bound prior u a p c K R ha hp hc hK1 hR
    hsmall hcut x anchor hanchor hexp hK).2
  exact Oracle.real_order_norm_tail γ
    (fun g => Oracle.exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x)
    p (Oracle.likelihoodErrorScale prior u a p c R x) κp (by linarith)
    (Oracle.likelihoodErrorScale_pos prior u a p c R x ha hp hc) (by linarith) hnorm

/-- The retained probe is one coordinate of the independent array, so the single-Gaussian
likelihood tail applies to the pi law. -/
theorem approxMomProbeBad_measure_le (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c K R κp : ℝ) (x anchor : E) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hR : 0 ≤ R) (hsmall : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2) (hκp : 1 < κp)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤ R)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (J : ℕ) (i₀ : Fin J) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ))
      (approxMomProbeBad prior u a p c R κp x anchor J i₀) ≤ ENNReal.ofReal κp ^ (-p) := by
  have hmp : MeasurePreserving (fun gs : Fin J → E × E => (gs i₀).1)
      (Measure.pi (fun _ : Fin J => (γ).prod γ)) γ :=
    (measurePreserving_fst (μ := γ) (ν := γ)).comp
      (measurePreserving_eval (fun _ : Fin J => (γ).prod γ) i₀)
  have htail := approxMomProbe_gaussian_tail prior u a p c K R κp x anchor ha hp hc hK1 hR hsmall
    hcut hκp hanchor hexp hK
  have hS : MeasurableSet {g : E | κp * Oracle.likelihoodErrorScale prior u a p c R x <
      ‖Oracle.exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x‖} :=
    measurableSet_lt measurable_const
      (((approxMom_measurable_exactEstimate prior u a x anchor)).sub measurable_const).norm
  have heq : approxMomProbeBad prior u a p c R κp x anchor J i₀ =
      (fun gs : Fin J → E × E => (gs i₀).1) ⁻¹'
        {g : E | κp * Oracle.likelihoodErrorScale prior u a p c R x <
          ‖Oracle.exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x‖} := rfl
  rw [heq, hmp.measure_preimage hS.nullMeasurableSet]
  exact htail

/-- Gaussian event mass: the covariance bound plus one likelihood tail. -/
theorem approxMomGaussianBad_measure_le [DecidableEq ι] (prior : Measure E) [IsProbabilityMeasure prior]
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
    (Measure.pi (fun _ : Fin J => (γ).prod γ))
        (approxMomGaussianBad prior u a p c C₀ rate D B R κp x anchor J i₀) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
        ENNReal.ofReal κp ^ (-p) := by
  have hrad := Oracle.radial_moment_of_matched_moment prior u c K x hc hexp hK
  unfold approxMomGaussianBad
  exact (measure_union_le _ _).trans (add_le_add
    (covarianceGaussianBad_measure_le prior u a p c K C₀ rate D x anchor ha hp hc hrate hD hK1 hKD
      hexp hK hprec B hB hfloor hanchor J hJ)
    (approxMomProbeBad_measure_le prior u a p c K R κp x anchor ha hp hc hK1 hR hlikelihood hcut
      hκp hanchorR hrad.1 hrad.2 J i₀))

/-- Outside the retained-probe tail event and under the returned-error bound of the probe, the
retained probe has accuracy `offset + slope · |C_u(x)|_F`. -/
theorem approxMomRetainedProbe_error_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c R κp cCov L : ℝ) (x anchor : E) (J : ℕ) (i₀ : Fin J)
    (gs : Fin J → E × E)
    (hgood : gs ∉ approxMomProbeBad prior u a p c R κp x anchor J i₀)
    (hret : ‖covarianceProbeEstimate field u a x anchor (gs i₀).1 -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (gs i₀).1‖ ≤
        cCov * Real.sqrt a * L) :
    ‖approxMomRetainedProbe field u a x anchor J i₀ gs - Channel.posteriorMean prior u x‖ ≤
      approxMomProbeOffset a p c R cCov L κp +
        approxMomProbeSlope a p c κp * Real.sqrt (Posterior.frobeniusSq
          (Posterior.channelCovarianceMatrix prior u x)) := by
  have hexact : ‖Oracle.exactEstimateAtAnchor prior u a x anchor (gs i₀).1 -
      Channel.posteriorMean prior u x‖ ≤
      κp * Oracle.likelihoodErrorScale prior u a p c R x := le_of_not_gt hgood
  have htri := norm_add_le
    (covarianceProbeEstimate field u a x anchor (gs i₀).1 -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (gs i₀).1)
    (Oracle.exactEstimateAtAnchor prior u a x anchor (gs i₀).1 - Channel.posteriorMean prior u x)
  have heq : (covarianceProbeEstimate field u a x anchor (gs i₀).1 -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (gs i₀).1) +
      (Oracle.exactEstimateAtAnchor prior u a x anchor (gs i₀).1 - Channel.posteriorMean prior u x) =
      approxMomRetainedProbe field u a x anchor J i₀ gs - Channel.posteriorMean prior u x := by
    unfold approxMomRetainedProbe
    change _ + (covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (gs i₀).1 -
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

/-- Fixed-anchor soundness and completeness of the second-moment test at a nominal point whose
cache is fixed before the probes (Euler and auxiliary points): outside `approxMomGaussianBad`
and under the returned-error bounds,
* `Ŝ_mom ≤ κL` implies `|A|_F ≤ 11 κ L` (hence `|Σ|_F`, `|ζ|²`, `|C_u|_F ≲ L`, see
  `approxMom_momentImplied_certificates`);
* `|A|_F ≤ κL/20` implies `Ŝ_mom ≤ κL`. -/
theorem approxMom_gaussian_guarantee [DecidableEq ι] (prior : Measure E) [IsProbabilityMeasure prior]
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
    (hθ : covarianceTestTheta a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveError p rate cCov L ≤ κ * L / 4)
    (hρ : (approxMomProbeOffset a p c R cCov L κp +
      approxMomProbeSlope a p c κp * (9 * κ * L)) ^ 2 ≤ κ * L / 8) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ))
        (approxMomGaussianBad prior (s + Real.log v) a p c C₀ rate D B R κp x anchor J i₀) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
        ENNReal.ofReal κp ^ (-p) ∧
    ∀ gs : Fin J → E × E,
      gs ∉ approxMomGaussianBad prior (s + Real.log v) a p c C₀ rate D B R κp x anchor J i₀ →
      covarianceReturnedErrorBounds prior field (s + Real.log v) a cCov L x anchor J gs →
      (approxMomStatistic field s v a x anchor cache J i₀ gs ≤ κ * L →
        approxMomTarget prior s v cache x ≤ 11 * (κ * L)) ∧
      (approxMomTarget prior s v cache x ≤ κ * L / 20 →
        approxMomStatistic field s v a x anchor cache J i₀ gs ≤ κ * L) := by
  refine ⟨approxMomGaussianBad_measure_le prior (s + Real.log v) a p c K C₀ rate D B R κp x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec hB hfloor hanchor hR hlikelihood hcut hκp hanchorR J hJ i₀,
    ?_⟩
  intro gs hgood hret
  have hcovgood : gs ∉ covarianceGaussianBad prior (s + Real.log v) a p c C₀ rate D B x anchor J :=
    fun h => hgood (Or.inl h)
  have hprobegood : gs ∉ approxMomProbeBad prior (s + Real.log v) a p c R κp x anchor J i₀ :=
    fun h => hgood (Or.inr h)
  have hs := covarianceEstimateStatistic_sandwich prior field (s + Real.log v) a p c C₀ rate D B cCov L
    ha hCov (by linarith) x anchor J hJ gs hcovgood hret
  have hprobe := approxMomRetainedProbe_error_le prior field (s + Real.log v) a p c R κp cCov L
    x anchor J i₀ gs hprobegood (hret i₀).1
  exact approxMom_decision_of_sandwich prior field s v a κ L _ _
    (approxMomProbeOffset a p c R cCov L κp) (approxMomProbeSlope a p c κp) x anchor cache J i₀ gs
    hv1 hv2 hκ (by linarith) hθ hE
    (approxMomProbeOffset_nonneg a p c R cCov L κp hc.le (by linarith) hCov (by linarith))
    (approxMomProbeSlope_nonneg a p c κp hc.le (by linarith)) hs.1 hs.2 hprobe hρ

/-! ### Starting point: covariance component only, cache retained after acceptance -/

/-- At the starting point `v = 1` with the retained probe as cache, the mean term is zero and
`Ŝ_mom = Ŝ_cov`. -/
theorem approxMomStatistic_start (field : ℝ → E → E) (s a : ℝ) (z anchor : E) (J : ℕ)
    (i₀ : Fin J) (gs : Fin J → E × E) :
    approxMomStatistic field s 1 a z anchor
        (approxMomRetainedProbe field s a z anchor J i₀ gs) J i₀ gs =
      covarianceEstimateStatistic field s a z anchor J gs := by
  unfold approxMomStatistic
  simp

/-- Deterministic starting-point decision from the sandwich: the covariance component
accepts at critical value `κ L` iff (soundness) `|C_s(z)|_F ≤ 3κL`, with cache accuracy
`ρ₀ + ρ₁ · 3κL` and `|A_{s,z}|_F ≤ 4κL` for the retained cache; and (completeness)
`|C_s(z)|_F ≤ κL/4` forces acceptance. -/
theorem approxMomStart_decision_of_sandwich (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s a κ L θ Eadd ρ₀ ρ₁ : ℝ) (z anchor : E) (J : ℕ)
    (i₀ : Fin J) (gs : Fin J → E × E)
    (hκ : 0 < κ) (hL : 0 ≤ L) (hθ : θ ≤ 1 / 8)
    (hE : Eadd ≤ κ * L / 4) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁)
    (hlo : (1 / Real.sqrt 2 - θ) * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior s z)) - Eadd ≤
      covarianceEstimateStatistic field s a z anchor J gs)
    (hup : covarianceEstimateStatistic field s a z anchor J gs ≤
      (Real.sqrt 2 + θ) * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior s z)) + Eadd)
    (hprobe : ‖approxMomRetainedProbe field s a z anchor J i₀ gs - Channel.posteriorMean prior s z‖ ≤
      ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)))
    (hρ : (ρ₀ + ρ₁ * (9 * κ * L)) ^ 2 ≤ κ * L / 8) :
    (covarianceEstimateStatistic field s a z anchor J gs ≤ κ * L →
        Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L) ∧
        ‖approxMomRetainedProbe field s a z anchor J i₀ gs - Channel.posteriorMean prior s z‖ ≤
          ρ₀ + ρ₁ * (3 * (κ * L)) ∧
        approxMomTarget prior s 1 (approxMomRetainedProbe field s a z anchor J i₀ gs) z ≤
          4 * (κ * L)) ∧
      (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ κ * L / 4 →
        covarianceEstimateStatistic field s a z anchor J gs ≤ κ * L) := by
  have hkL : 0 ≤ κ * L := mul_nonneg hκ.le hL
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hslope : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 - θ := by
    have := approxMom_inv_sqrt_two_ge
    linarith
  have hsq2 : Real.sqrt 2 + θ ≤ 2 := by
    have := approxMom_sqrt_two_le
    linarith
  have hFnn : 0 ≤ Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) :=
    Real.sqrt_nonneg _
  refine ⟨fun hacc => ?_, fun hF => ?_⟩
  · have hF3 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤
        3 * (κ * L) := by
      have := mul_le_mul_of_nonneg_right hslope hFnn
      linarith
    have hρbar : ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior s z)) ≤ ρ₀ + ρ₁ * (3 * (κ * L)) := by
      nlinarith
    refine ⟨hF3, hprobe.trans hρbar, ?_⟩
    have hcert := approxMomMatrix_certificates prior s 1
      (approxMomRetainedProbe field s a z anchor J i₀ gs) z
    rw [frobenius_testedBaseCovariance] at hcert
    have hoff : ‖approxMomOffset prior s 1 (approxMomRetainedProbe field s a z anchor J i₀ gs) z‖ ≤
        ρ₀ + ρ₁ * (3 * (κ * L)) := by
      have : approxMomOffset prior s 1 (approxMomRetainedProbe field s a z anchor J i₀ gs) z =
          Channel.posteriorMean prior s z - approxMomRetainedProbe field s a z anchor J i₀ gs := by
        unfold approxMomOffset testedBaseMean
        simp
      rw [this, norm_sub_rev]
      exact hprobe.trans hρbar
    have hρnn : 0 ≤ ρ₀ + ρ₁ * (3 * (κ * L)) := by positivity
    have hρ' : ρ₀ + ρ₁ * (3 * (κ * L)) ≤ ρ₀ + ρ₁ * (9 * κ * L) := by nlinarith
    have hsq : ‖approxMomOffset prior s 1 (approxMomRetainedProbe field s a z anchor J i₀ gs) z‖ ^ 2 ≤
        κ * L / 8 := by
      calc _ ≤ (ρ₀ + ρ₁ * (3 * (κ * L))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hoff 2
        _ ≤ (ρ₀ + ρ₁ * (9 * κ * L)) ^ 2 := pow_le_pow_left₀ hρnn hρ' 2
        _ ≤ _ := hρ
    have h1 : (1 : ℝ)⁻¹ ^ 2 * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log 1) z)) =
        Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) := by
      simp
    have h2 := hcert.2.2
    rw [h1] at h2
    linarith
  · have h2 := mul_le_mul_of_nonneg_right hsq2 hFnn
    linarith

/-- Starting-point test `(s, z)`: only the covariance component is applied; after it accepts,
the retained probe is the cache.  Outside `approxMomGaussianBad` and under the returned-error
bounds: acceptance gives `|C_s(z)|_F ≤ 3κL`, cache accuracy `ρ₀ + 3 ρ₁ κ L`, and
`|A_{s,z}|_F ≤ 4κL` for the retained cache; `|C_s(z)|_F ≤ κL/4` forces acceptance.  The
cache is chosen only after these bounds hold on the same actual probes. -/
theorem approxMomStart_gaussian_guarantee [DecidableEq ι] (prior : Measure E)
    [IsProbabilityMeasure prior] (field : ℝ → E → E) (s a p c K C₀ rate D B R κp cCov κ L : ℝ)
    (z anchor : E)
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
    (hanchor : ‖anchor - Channel.posteriorMean prior s z‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (hR : 0 ≤ R) (hlikelihood : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2)
    (hκp : 1 < κp) (hanchorR : ‖anchor - Channel.posteriorMean prior s z‖ ≤ R)
    (J : ℕ) (hJ : 0 < J) (i₀ : Fin J) (hL : 1 ≤ L) (hCov : 0 ≤ cCov) (hκ : 0 < κ)
    (hθ : covarianceTestTheta a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveError p rate cCov L ≤ κ * L / 4)
    (hρ : (approxMomProbeOffset a p c R cCov L κp +
      approxMomProbeSlope a p c κp * (9 * κ * L)) ^ 2 ≤ κ * L / 8) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ))
        (approxMomGaussianBad prior s a p c C₀ rate D B R κp z anchor J i₀) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
        ENNReal.ofReal κp ^ (-p) ∧
    ∀ gs : Fin J → E × E,
      gs ∉ approxMomGaussianBad prior s a p c C₀ rate D B R κp z anchor J i₀ →
      covarianceReturnedErrorBounds prior field s a cCov L z anchor J gs →
      (covarianceEstimateStatistic field s a z anchor J gs ≤ κ * L →
        Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L) ∧
        ‖approxMomRetainedProbe field s a z anchor J i₀ gs - Channel.posteriorMean prior s z‖ ≤
          approxMomProbeOffset a p c R cCov L κp + approxMomProbeSlope a p c κp * (3 * (κ * L)) ∧
        approxMomTarget prior s 1 (approxMomRetainedProbe field s a z anchor J i₀ gs) z ≤
          4 * (κ * L)) ∧
      (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ κ * L / 4 →
        covarianceEstimateStatistic field s a z anchor J gs ≤ κ * L) := by
  refine ⟨approxMomGaussianBad_measure_le prior s a p c K C₀ rate D B R κp z anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec hB hfloor hanchor hR hlikelihood hcut hκp hanchorR J hJ i₀,
    ?_⟩
  intro gs hgood hret
  have hcovgood : gs ∉ covarianceGaussianBad prior s a p c C₀ rate D B z anchor J :=
    fun h => hgood (Or.inl h)
  have hprobegood : gs ∉ approxMomProbeBad prior s a p c R κp z anchor J i₀ :=
    fun h => hgood (Or.inr h)
  have hs := covarianceEstimateStatistic_sandwich prior field s a p c C₀ rate D B cCov L
    ha hCov (by linarith) z anchor J hJ gs hcovgood hret
  have hprobe := approxMomRetainedProbe_error_le prior field s a p c R κp cCov L
    z anchor J i₀ gs hprobegood (hret i₀).1
  exact approxMomStart_decision_of_sandwich prior field s a κ L _ _
    (approxMomProbeOffset a p c R cCov L κp) (approxMomProbeSlope a p c κp) z anchor J i₀ gs
    hκ (by linarith) hθ hE
    (approxMomProbeOffset_nonneg a p c R cCov L κp hc.le (by linarith) hCov (by linarith))
    (approxMomProbeSlope_nonneg a p c κp hc.le (by linarith)) hs.1 hs.2 hprobe hρ

/-! ### Exact-score counterpart -/

private theorem approxMom_rms_difference_comm {T : Type*} (J : ℕ)
    (f g : Fin J → T → E) (ω : T) :
    rootMeanSquare J (fun i ω => f i ω - g i ω) ω =
      rootMeanSquare J (fun i ω => g i ω - f i ω) ω := by
  unfold rootMeanSquare
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_rev]

/-- Same-query score errors move `Ŝ_cov` by at most `√2 c_cov L` (exact-score counterpart:
the same probes and anchor with the exact posterior mean). -/
theorem approxMom_covarianceStatistic_sub_exact_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a cCov L : ℝ) (ha : 0 < a) (hC : 0 ≤ cCov) (hL : 0 ≤ L)
    (x anchor : E) (J : ℕ) (hJ : 0 < J) (gs : Fin J → E × E)
    (hret : covarianceReturnedErrorBounds prior field u a cCov L x anchor J gs) :
    |covarianceEstimateStatistic field u a x anchor J gs -
        covarianceEstimateStatistic (Channel.posteriorMean prior) u a x anchor J gs| ≤
      Real.sqrt 2 * cCov * L := by
  let f := fun (i : Fin J) (g : Fin J → E × E) => pairedCovarianceProbe field u a x anchor (g i)
  let e := fun (i : Fin J) (g : Fin J → E × E) => exactPairedCovarianceProbe prior u a x anchor (g i)
  have hSI := rootMeanSquare_le_add_difference J f e gs
  have hIS := rootMeanSquare_le_add_difference J e f gs
  rw [approxMom_rms_difference_comm J e f gs] at hIS
  have hpert : rootMeanSquare J (fun i g => f i g - e i g) gs ≤ Real.sqrt 2 * cCov * L := by
    apply rootMeanSquare_le_of_node_bounds J hJ _ gs _ (by positivity)
    intro i
    exact pairedCovarianceProbe_perturbation_le prior field u a cCov L ha hC hL x anchor (gs i)
      (hret i).1 (hret i).2
  change |rootMeanSquare J f gs - rootMeanSquare J e gs| ≤ _
  apply abs_sub_le_iff.mpr
  constructor <;> linarith

/-- `|Ŝ_mom − S_mom|`: the covariance part moves by `v⁻² √2 c_cov L` and the squared mean term
by at most `e (2|w^⋆| + 3e)`, with `e = c_cov √a L` and `w^⋆ = v⁻¹ m̂₁^{est,+,⋆} − cache`. -/
theorem approxMomStatistic_sub_exact_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a cCov L : ℝ) (hv1 : 1 ≤ v) (ha : 0 < a) (hC : 0 ≤ cCov)
    (hL : 0 ≤ L) (x anchor cache : E) (J : ℕ) (hJ : 0 < J) (i₀ : Fin J) (gs : Fin J → E × E)
    (hret : covarianceReturnedErrorBounds prior field (s + Real.log v) a cCov L x anchor J gs) :
    |approxMomStatistic field s v a x anchor cache J i₀ gs -
        approxMomExactStatistic prior s v a x anchor cache J i₀ gs| ≤
      (v⁻¹) ^ 2 * (Real.sqrt 2 * cCov * L) +
        (cCov * Real.sqrt a * L) *
          (2 * ‖v⁻¹ • approxMomRetainedProbe (Channel.posteriorMean prior) (s + Real.log v) a x
              anchor J i₀ gs - cache‖ + 3 * (cCov * Real.sqrt a * L)) := by
  have hv0 : 0 < v := by linarith
  have hinv : v⁻¹ ≤ 1 := (inv_le_one₀ hv0).mpr hv1
  have hcov := approxMom_covarianceStatistic_sub_exact_le prior field (s + Real.log v) a cCov L ha hC hL
    x anchor J hJ gs hret
  set e := cCov * Real.sqrt a * L with he
  have he0 : 0 ≤ e := by positivity
  set w := v⁻¹ • approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs - cache with hw
  set w' := v⁻¹ • approxMomRetainedProbe (Channel.posteriorMean prior) (s + Real.log v) a x anchor J
    i₀ gs - cache with hw'
  have hdiff : ‖w - w'‖ ≤ e := by
    have heq : w - w' = v⁻¹ • (approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs -
        approxMomRetainedProbe (Channel.posteriorMean prior) (s + Real.log v) a x anchor J i₀ gs) := by
      rw [hw, hw']
      module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0)]
    calc v⁻¹ * ‖approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs -
          approxMomRetainedProbe (Channel.posteriorMean prior) (s + Real.log v) a x anchor J i₀ gs‖
        ≤ 1 * e := mul_le_mul hinv (hret i₀).1 (norm_nonneg _) zero_le_one
      _ = e := one_mul e
  have h1 : ‖w‖ ≤ ‖w'‖ + e := by
    have := norm_sub_norm_le w w'
    linarith
  have h2 : ‖w'‖ ≤ ‖w‖ + e := by
    have h3 : ‖w'‖ - ‖w‖ ≤ ‖w - w'‖ := by
      rw [norm_sub_rev w w']
      exact norm_sub_norm_le w' w
    linarith
  have hsq1 : ‖w‖ ^ 2 - ‖w'‖ ^ 2 ≤ e * (2 * ‖w'‖ + 3 * e) := by
    nlinarith [norm_nonneg w, norm_nonneg w']
  have hsq2 : ‖w'‖ ^ 2 - ‖w‖ ^ 2 ≤ e * (2 * ‖w'‖ + 3 * e) := by
    nlinarith [norm_nonneg w, norm_nonneg w']
  have ht0 : 0 ≤ (v⁻¹) ^ 2 := sq_nonneg _
  have hcl := abs_le.mp hcov
  unfold approxMomStatistic approxMomExactStatistic approxMomStatistic
  apply abs_sub_le_iff.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hcl.2 ht0]
  · nlinarith [mul_le_mul_of_nonneg_left hcl.1 ht0]

/-- Consequences of acceptance (`eq:approximate-moment-certificate`,
`eq:moment-implied-certificates`): from `|A|_F ≤ 11κL` and `1 ≤ v ≤ 2`,
`|Σ|_F ≤ 11κL`, `|ζ|² ≤ 11κL` and `|C_u(x)|_F ≤ 44κL`. -/
theorem approxMom_certificates_of_soundness (prior : Measure E) [IsProbabilityMeasure prior]
    (s v κ L : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (cache x : E)
    (hA : approxMomTarget prior s v cache x ≤ 11 * (κ * L)) :
    (v⁻¹) ^ 2 * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) ≤ 11 * (κ * L) ∧
      ‖approxMomOffset prior s v cache x‖ ^ 2 ≤ 11 * (κ * L) ∧
      Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) ≤ 44 * (κ * L) := by
  have h := approxMom_momentImplied_certificates prior s v hvlo hvhi cache x
  exact ⟨h.1.trans hA, h.2.1.trans hA, by linarith [h.2.2]⟩

end SqrtDiffusion.Tests
