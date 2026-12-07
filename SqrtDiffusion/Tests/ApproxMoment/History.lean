import SqrtDiffusion.Tests.ApproxMoment.Decision
import SqrtDiffusion.Tests.ComputedAnchorCovarianceHistory
import SqrtDiffusion.Tests.MeanDisplacementHistory

/-! # Approximate second-moment test on finite reached histories

The probes are the original independent array of `J` Gaussian pairs, drawn after the history
(and, in the computed-anchor version, after the anchor Gaussian).  The retained probe
`m̂₁^{est,+}` is a coordinate of this array, so the joint bad event is the union of
* the covariance Gaussian event and the retained-probe likelihood tail
  (`approxMomGaussianBad`, both with respect to the same probes), and
* the returned-score-error event `covarianceReturnedErrorBounds`, whose unions over the `2J`
  actual evaluations already include the retained probe.
The cache (Euler and auxiliary points) is a function of the history, fixed before the probes.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E
local notation "γPairs" J => Measure.pi (fun _ : Fin J => Measure.prod (stdGaussian E) (stdGaussian E))

/-- Joint bad event on a history: the Gaussian event of the probes at the actual nominal point
and anchor, or an actual returned-score-error failure. -/
def approxMomHistoryBad (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p c C₀ rate D B R κp cCov L : ℝ) (x β : H → E) (J : ℕ) (i₀ : Fin J) :
    Set (H × (Fin J → E × E)) :=
  {q | q.2 ∈ approxMomGaussianBad prior u a p c C₀ rate D B R κp (x q.1) (β q.1) J i₀ ∨
    ¬ covarianceReturnedErrorBounds prior field u a cCov L (x q.1) (β q.1) J q.2}

lemma measurableSet_approxMomHistoryProbe (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c R κp : ℝ) (x β : H → E) (hx : Measurable x) (hβ : Measurable β) :
    MeasurableSet {q : H × E | κp * Oracle.likelihoodErrorScale prior u a p c R (x q.1) <
      ‖Oracle.exactEstimateAtAnchor prior u a (x q.1) (β q.1) q.2 -
        Channel.posteriorMean prior u (x q.1)‖} := by
  have hx' : Measurable (fun q : H × E => x q.1) := hx.comp measurable_fst
  have hβ' : Measurable (fun q : H × E => β q.1) := hβ.comp measurable_fst
  have hscale : Measurable (fun q : H × E => Oracle.likelihoodErrorScale prior u a p c R (x q.1)) :=
    (measurable_meanHistoryLikelihoodScale prior u a p c R x hx).comp measurable_fst
  have hest := measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior) u a _ _ _
    hx' hβ' measurable_snd
    ((Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id))
  have hm : Measurable (fun q : H × E => Channel.posteriorMean prior u (x q.1)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk hx')
  exact measurableSet_lt (hscale.const_mul κp) (hest.sub hm).norm

/-- The retained-probe tail, integrated over the finite history: one likelihood tail per history,
with the unnormalized history mass. -/
theorem approxMomHistoryProbeBad_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c K R κp : ℝ) (x β : H → E) (hx : Measurable x) (hβ : Measurable β)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (hlikelihood : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2) (hκp : 1 < κp)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
      (x h - Channel.posteriorMean prior u (x h)) (Channel.posteriorFluctuation prior u (x h) y)))
      (Channel.posterior prior u (x h)))
    (hK : ∀ᵐ h ∂μ, (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
      (x h - Channel.posteriorMean prior u (x h)) (Channel.posteriorFluctuation prior u (x h) y))
      ∂Channel.posterior prior u (x h)) ≤ Real.exp K)
    (hanchorR : ∀ᵐ h ∂μ, ‖β h - Channel.posteriorMean prior u (x h)‖ ≤ R)
    (J : ℕ) (i₀ : Fin J) :
    (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ)))
      {q | q.2 ∈ approxMomProbeBad prior u a p c R κp (x q.1) (β q.1) J i₀} ≤
      μ univ * ENNReal.ofReal κp ^ (-p) := by
  let P' : Set (H × E) := {q | κp * Oracle.likelihoodErrorScale prior u a p c R (x q.1) <
      ‖Oracle.exactEstimateAtAnchor prior u a (x q.1) (β q.1) q.2 -
        Channel.posteriorMean prior u (x q.1)‖}
  have hP' : MeasurableSet P' := measurableSet_approxMomHistoryProbe prior u a p c R κp x β hx hβ
  have hmp : MeasurePreserving (fun q : H × (Fin J → E × E) => (q.1, (q.2 i₀).1))
      (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ))) (μ.prod γ) :=
    (MeasurePreserving.id μ).prod ((measurePreserving_fst (μ := γ) (ν := γ)).comp
      (measurePreserving_eval (fun _ : Fin J => (γ).prod γ) i₀))
  have heq : {q : H × (Fin J → E × E) |
      q.2 ∈ approxMomProbeBad prior u a p c R κp (x q.1) (β q.1) J i₀} =
      (fun q : H × (Fin J → E × E) => (q.1, (q.2 i₀).1)) ⁻¹' P' := rfl
  rw [heq, hmp.measure_preimage hP'.nullMeasurableSet, Measure.prod_apply hP']
  calc _ ≤ ∫⁻ _ : H, ENNReal.ofReal κp ^ (-p) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hexp, hK, hanchorR] with h he hk hb
        have hrad := Oracle.radial_moment_of_matched_moment prior u c K (x h) hc he hk
        exact approxMomProbe_gaussian_tail prior u a p c K R κp (x h) (β h) ha hp hc hK1 hR
          hlikelihood hcut hκp hb hrad.1 hrad.2
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

/-- Joint bad-event probability of the second-moment test on the original draw order after a
history: covariance Gaussian event, retained-probe likelihood tail (both measured on the same
actual probes, no double use of the probes) and the returned-score-error failures of the `2J`
evaluations (which include the retained probe). -/
theorem approxMomHistoryBad_probability_le [DecidableEq ι] (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p c K C₀ rate D B R κp cCov L Lret cRet Cnom T eps2 : ℝ)
    (barX Δ β : H → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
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
    (hanchor : ∀ᵐ h ∂μ, ‖β h - Channel.posteriorMean prior u (barX h + Δ h)‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (hR : 0 ≤ R) (hlikelihood : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2)
    (hκp : 1 < κp)
    (hanchorR : ∀ᵐ h ∂μ, ‖β h - Channel.posteriorMean prior u (barX h + Δ h)‖ ≤ R)
    (J : ℕ) (hJ : 0 < J) (i₀ : Fin J) (hL : 1 ≤ L) (hcCov : 0 < cCov)
    (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T)
    (hsmall : ∀ᵐ h ∂μ, ‖Oracle.estimateHistoryShift prior u a barX Δ β h‖ ^ 2 ≤ cRet / Lret)
    (htrace : ∀ᵐ h ∂μ, a * Matrix.trace
      (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (hf : Measurable (field (u + Real.log (Oracle.queryScale a))))
    (hint : Integrable (fun y => ‖covarianceHistoryScoreError prior field u a y‖ ^ 2)
      (Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))))
    (herr : (∫ y, ‖covarianceHistoryScoreError prior field u a y‖ ^ 2
      ∂Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))) ≤ eps2) :
    (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ)))
        (approxMomHistoryBad prior field u a p c C₀ rate D B R κp cCov L
          (fun h => barX h + Δ h) β J i₀) ≤
      μ univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
        μ univ * ENNReal.ofReal κp ^ (-p) +
        2 * (J : ℝ≥0∞) * covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps2 := by
  let ν := Measure.pi (fun _ : Fin J => (γ).prod γ)
  let G := {q : H × (Fin J → E × E) | q.2 ∈
    covarianceGaussianBad prior u a p c C₀ rate D B (barX q.1 + Δ q.1) (β q.1) J}
  let P := {q : H × (Fin J → E × E) | q.2 ∈
    approxMomProbeBad prior u a p c R κp (barX q.1 + Δ q.1) (β q.1) J i₀}
  let R' := {q : H × (Fin J → E × E) | ¬
    covarianceReturnedErrorBounds prior field u a cCov L (barX q.1 + Δ q.1) (β q.1) J q.2}
  have hgauss := covarianceHistoryGaussianBad_probability_le μ prior u a p c K C₀ rate D B
    (fun h => barX h + Δ h) β (hx.add hΔ) hβ ha hp hc hrate hD hK1 hKD hexp hK hprec hB hfloor hanchor J hJ
  have hprobe := approxMomHistoryProbeBad_probability_le μ prior u a p c K R κp
    (fun h => barX h + Δ h) β (hx.add hΔ) hβ ha hp hc hK1 hR hlikelihood hcut hκp hexp hK hanchorR J i₀
  have hsingle := covarianceHistorySingleReturnedBad_probability_le μ prior field u a cCov L Lret cRet Cnom T eps2
    ha hcCov hL hLret hcRet hCnom hT barX Δ β hx hΔ hβ hsmall htrace hnom hf hint herr
  have hreturned := covarianceHistoryReturnedBad_probability_le μ prior field u a cCov L barX Δ β
    hx hΔ hβ hf J _ hsingle
  have hsub : approxMomHistoryBad prior field u a p c C₀ rate D B R κp cCov L
      (fun h => barX h + Δ h) β J i₀ ⊆ (G ∪ P) ∪ R' := by
    intro q hq
    rcases hq with hq | hq
    · rcases hq with hq | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inl (Or.inr hq)
    · exact Or.inr hq
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
  have := add_le_add (add_le_add hgauss hprobe) hreturned
  exact this

/-- False decisions of the second-moment test (`Ŝ_mom` against `|A|_F`, critical value `κ L`,
completeness `κL/20`, soundness `11 κ L`) on the original draw order after a history, with the
cache a function of the history fixed before the probes.  The retained probe is reused, not
re-evaluated: the bound is the joint bad-event bound `approxMomHistoryBad_probability_le`. -/
theorem approxMomHistory_falseDecision_probability_le [DecidableEq ι] (μ : Measure H)
    [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (s v a p c K C₀ rate D B R κp cCov κ L Lret cRet Cnom T eps2 : ℝ)
    (barX Δ β cache : H → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
    (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
      (barX h + Δ h - Channel.posteriorMean prior (s + Real.log v) (barX h + Δ h))
      (Channel.posteriorFluctuation prior (s + Real.log v) (barX h + Δ h) y)))
      (Channel.posterior prior (s + Real.log v) (barX h + Δ h)))
    (hK : ∀ᵐ h ∂μ, (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
      (barX h + Δ h - Channel.posteriorMean prior (s + Real.log v) (barX h + Δ h))
      (Channel.posteriorFluctuation prior (s + Real.log v) (barX h + Δ h) y))
      ∂Channel.posterior prior (s + Real.log v) (barX h + Δ h)) ≤ Real.exp K)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
      (Posterior.conditioningRadiusCoefficient c C₀ rate)) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ∀ᵐ h ∂μ, ‖β h - Channel.posteriorMean prior (s + Real.log v) (barX h + Δ h)‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (hR : 0 ≤ R) (hlikelihood : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2)
    (hκp : 1 < κp)
    (hanchorR : ∀ᵐ h ∂μ, ‖β h - Channel.posteriorMean prior (s + Real.log v) (barX h + Δ h)‖ ≤ R)
    (J : ℕ) (hJ : 0 < J) (i₀ : Fin J) (hL : 1 ≤ L) (hcCov : 0 < cCov) (hκ : 0 < κ)
    (hθ : covarianceTestTheta a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveError p rate cCov L ≤ κ * L / 4)
    (hρ : (approxMomProbeOffset a p c R cCov L κp +
      approxMomProbeSlope a p c κp * (9 * κ * L)) ^ 2 ≤ κ * L / 8)
    (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T)
    (hsmall : ∀ᵐ h ∂μ, ‖Oracle.estimateHistoryShift prior (s + Real.log v) a barX Δ β h‖ ^ 2 ≤ cRet / Lret)
    (htrace : ∀ᵐ h ∂μ, a * Matrix.trace
      (Posterior.channelCovarianceMatrix prior (s + Real.log v) (barX h)) ≤ T)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior (s + Real.log v))
    (hf : Measurable (field (s + Real.log v + Real.log (Oracle.queryScale a))))
    (hint : Integrable (fun y => ‖covarianceHistoryScoreError prior field (s + Real.log v) a y‖ ^ 2)
      (Channel.outputLaw prior (s + Real.log v + Real.log (Oracle.queryScale a))))
    (herr : (∫ y, ‖covarianceHistoryScoreError prior field (s + Real.log v) a y‖ ^ 2
      ∂Channel.outputLaw prior (s + Real.log v + Real.log (Oracle.queryScale a))) ≤ eps2) :
    (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ))) (falseDecision
      (fun q => approxMomStatistic field s v a (barX q.1 + Δ q.1) (β q.1) (cache q.1) J i₀ q.2)
      (fun q => approxMomTarget prior s v (cache q.1) (barX q.1 + Δ q.1))
      κ L (κ / 20) (11 * κ)) ≤
      μ univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
        μ univ * ENNReal.ofReal κp ^ (-p) +
        2 * (J : ℝ≥0∞) * covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps2 := by
  let ν := Measure.pi (fun _ : Fin J => (γ).prod γ)
  have hbad := approxMomHistoryBad_probability_le μ prior field (s + Real.log v) a p c K C₀ rate D B R κp cCov L
    Lret cRet Cnom T eps2 barX Δ β hx hΔ hβ ha hp hc hrate hD hK1 hKD hexp hK hprec hB hfloor hanchor
    hR hlikelihood hcut hκp hanchorR J hJ i₀ hL hcCov hLret hcRet hCnom hT hsmall htrace hnom hf hint herr
  have hprojection := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)
  have hsub : falseDecision
      (fun q : H × (Fin J → E × E) =>
        approxMomStatistic field s v a (barX q.1 + Δ q.1) (β q.1) (cache q.1) J i₀ q.2)
      (fun q => approxMomTarget prior s v (cache q.1) (barX q.1 + Δ q.1))
      κ L (κ / 20) (11 * κ) ≤ᵐ[μ.prod ν]
      approxMomHistoryBad prior field (s + Real.log v) a p c C₀ rate D B R κp cCov L
        (fun h => barX h + Δ h) β J i₀ := by
    filter_upwards [hprojection.ae hexp, hprojection.ae hK, hprojection.ae hanchor,
      hprojection.ae hanchorR] with q he hk hb hbR
    intro hfalse
    by_contra hnot
    have hgood : q.2 ∉ approxMomGaussianBad prior (s + Real.log v) a p c C₀ rate D B R κp
        (barX q.1 + Δ q.1) (β q.1) J i₀ := fun h => hnot (Or.inl h)
    have hret : covarianceReturnedErrorBounds prior field (s + Real.log v) a cCov L
        (barX q.1 + Δ q.1) (β q.1) J q.2 := Classical.not_not.mp (fun h => hnot (Or.inr h))
    have hdecision := (approxMom_gaussian_guarantee prior field s v a p c K C₀ rate D B R κp cCov κ L
      (barX q.1 + Δ q.1) (β q.1) (cache q.1) hv1 hv2 ha hp hc hrate hD hK1 hKD he hk hprec hB hfloor
      hb hR hlikelihood hcut hκp hbR J hJ i₀ hL hcCov.le hκ hθ hE hρ).2 q.2 hgood hret
    rcases hfalse with hs | hc'
    · exact not_lt_of_ge (hdecision.1 hs.1) (by simpa only [mul_assoc] using hs.2)
    · have hcomplete : approxMomTarget prior s v (cache q.1) (barX q.1 + Δ q.1) ≤ κ * L / 20 := by
        convert hc'.2 using 1; ring
      exact not_lt_of_ge (hdecision.2 hcomplete) hc'.1
  exact (measure_mono_ae hsub).trans hbad

/-! ### Starting point: covariance component, retained cache -/

/-- Bad event of the starting-point test at time `s` (nominal point `x`, `v = 1`): a false
decision of the covariance component at critical value `κ L`, or an acceptance for which the
retained cache is not accurate or `|A_{s,z}|_F > 4 κ L`. -/
def approxMomStartBadEvent (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (s a p c R κp cCov κ L : ℝ) (x β : H → E) (J : ℕ) (i₀ : Fin J) :
    Set (H × (Fin J → E × E)) :=
  {q | (covarianceEstimateStatistic field s a (x q.1) (β q.1) J q.2 ≤ κ * L ∧
      (3 * (κ * L) < Real.sqrt (Posterior.frobeniusSq
          (Posterior.channelCovarianceMatrix prior s (x q.1))) ∨
        approxMomProbeOffset a p c R cCov L κp + approxMomProbeSlope a p c κp * (3 * (κ * L)) <
          ‖approxMomRetainedProbe field s a (x q.1) (β q.1) J i₀ q.2 -
            Channel.posteriorMean prior s (x q.1)‖ ∨
        4 * (κ * L) < approxMomTarget prior s 1
          (approxMomRetainedProbe field s a (x q.1) (β q.1) J i₀ q.2) (x q.1))) ∨
    (κ * L < covarianceEstimateStatistic field s a (x q.1) (β q.1) J q.2 ∧
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s (x q.1))) ≤
        κ * L / 4)}

/-- Starting-point test on a history: the bad event has the same joint bound.  The cache is
retained only after acceptance and the bounds on the same actual probes. -/
theorem approxMomStartHistory_bad_probability_le [DecidableEq ι] (μ : Measure H)
    [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (s a p c K C₀ rate D B R κp cCov κ L Lret cRet Cnom T eps2 : ℝ)
    (barX Δ β : H → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
    (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
      (barX h + Δ h - Channel.posteriorMean prior s (barX h + Δ h))
      (Channel.posteriorFluctuation prior s (barX h + Δ h) y)))
      (Channel.posterior prior s (barX h + Δ h)))
    (hK : ∀ᵐ h ∂μ, (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
      (barX h + Δ h - Channel.posteriorMean prior s (barX h + Δ h))
      (Channel.posteriorFluctuation prior s (barX h + Δ h) y))
      ∂Channel.posterior prior s (barX h + Δ h)) ≤ Real.exp K)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
      (Posterior.conditioningRadiusCoefficient c C₀ rate)) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ∀ᵐ h ∂μ, ‖β h - Channel.posteriorMean prior s (barX h + Δ h)‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (hR : 0 ≤ R) (hlikelihood : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2)
    (hκp : 1 < κp)
    (hanchorR : ∀ᵐ h ∂μ, ‖β h - Channel.posteriorMean prior s (barX h + Δ h)‖ ≤ R)
    (J : ℕ) (hJ : 0 < J) (i₀ : Fin J) (hL : 1 ≤ L) (hcCov : 0 < cCov) (hκ : 0 < κ)
    (hθ : covarianceTestTheta a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveError p rate cCov L ≤ κ * L / 4)
    (hρ : (approxMomProbeOffset a p c R cCov L κp +
      approxMomProbeSlope a p c κp * (9 * κ * L)) ^ 2 ≤ κ * L / 8)
    (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T)
    (hsmall : ∀ᵐ h ∂μ, ‖Oracle.estimateHistoryShift prior s a barX Δ β h‖ ^ 2 ≤ cRet / Lret)
    (htrace : ∀ᵐ h ∂μ, a * Matrix.trace
      (Posterior.channelCovarianceMatrix prior s (barX h)) ≤ T)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior s)
    (hf : Measurable (field (s + Real.log (Oracle.queryScale a))))
    (hint : Integrable (fun y => ‖covarianceHistoryScoreError prior field s a y‖ ^ 2)
      (Channel.outputLaw prior (s + Real.log (Oracle.queryScale a))))
    (herr : (∫ y, ‖covarianceHistoryScoreError prior field s a y‖ ^ 2
      ∂Channel.outputLaw prior (s + Real.log (Oracle.queryScale a))) ≤ eps2) :
    (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ)))
        (approxMomStartBadEvent prior field s a p c R κp cCov κ L (fun h => barX h + Δ h) β J i₀) ≤
      μ univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
        μ univ * ENNReal.ofReal κp ^ (-p) +
        2 * (J : ℝ≥0∞) * covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps2 := by
  let ν := Measure.pi (fun _ : Fin J => (γ).prod γ)
  have hbad := approxMomHistoryBad_probability_le μ prior field s a p c K C₀ rate D B R κp cCov L
    Lret cRet Cnom T eps2 barX Δ β hx hΔ hβ ha hp hc hrate hD hK1 hKD hexp hK hprec hB hfloor hanchor
    hR hlikelihood hcut hκp hanchorR J hJ i₀ hL hcCov hLret hcRet hCnom hT hsmall htrace hnom hf hint herr
  have hprojection := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)
  have hsub : approxMomStartBadEvent prior field s a p c R κp cCov κ L (fun h => barX h + Δ h) β J i₀
      ≤ᵐ[μ.prod ν] approxMomHistoryBad prior field s a p c C₀ rate D B R κp cCov L
        (fun h => barX h + Δ h) β J i₀ := by
    filter_upwards [hprojection.ae hexp, hprojection.ae hK, hprojection.ae hanchor,
      hprojection.ae hanchorR] with q he hk hb hbR
    intro hevent
    by_contra hnot
    have hgood : q.2 ∉ approxMomGaussianBad prior s a p c C₀ rate D B R κp
        (barX q.1 + Δ q.1) (β q.1) J i₀ := fun h => hnot (Or.inl h)
    have hret : covarianceReturnedErrorBounds prior field s a cCov L
        (barX q.1 + Δ q.1) (β q.1) J q.2 := Classical.not_not.mp (fun h => hnot (Or.inr h))
    have hdecision := (approxMomStart_gaussian_guarantee prior field s a p c K C₀ rate D B R κp cCov κ L
      (barX q.1 + Δ q.1) (β q.1) ha hp hc hrate hD hK1 hKD he hk hprec hB hfloor
      hb hR hlikelihood hcut hκp hbR J hJ i₀ hL hcCov.le hκ hθ hE hρ).2 q.2 hgood hret
    rcases hevent with ⟨hacc, hbad'⟩ | ⟨hrej, hsmallF⟩
    · have h3 := hdecision.1 hacc
      rcases hbad' with h | h | h
      · exact not_lt_of_ge h3.1 h
      · exact not_lt_of_ge h3.2.1 h
      · exact not_lt_of_ge h3.2.2 h
    · exact not_lt_of_ge (hdecision.2 hsmallF) hrej
  exact (measure_mono_ae hsub).trans hbad

/-! ### Computed anchor: the anchor Gaussian and its score evaluation precede the probes -/

/-- Budget of the second-moment test including the single computed-anchor evaluation: the
covariance budget `computedAnchorCovarianceErrorBudget` plus one likelihood tail of the
retained probe. -/
def approxMomErrorBudget (μ : Measure H) (a p cCov L κAnchor δ0 Lret cRet Cnom T eps0 eps1 κp : ℝ)
    (J : ℕ) : ℝ≥0∞ :=
  computedAnchorCovarianceErrorBudget μ a p cCov L κAnchor δ0 Lret cRet Cnom T eps0 eps1 J +
    μ univ * ENNReal.ofReal κp ^ (-p)

/-- Splitting off the first-stage failure: the full law is bounded by the first-stage failure mass
plus the law restricted to good first-stage histories (no measurability needed). -/
theorem approxMom_firstStage_split {H' : Type*} [MeasurableSpace H'] (μ' : Measure H')
    [IsFiniteMeasure μ'] (A0 : Set H') (J : ℕ) (F : Set (H' × (Fin J → E × E))) :
    (μ'.prod (Measure.pi (fun _ : Fin J => (γ).prod γ))) F ≤
      μ' A0ᶜ + ((μ'.restrict A0).prod (Measure.pi (fun _ : Fin J => (γ).prod γ))) F := by
  let ν := Measure.pi (fun _ : Fin J => (γ).prod γ)
  have hsub : F ⊆ (A0ᶜ ×ˢ (univ : Set (Fin J → E × E))) ∪ (F ∩ (A0 ×ˢ univ)) := by
    intro q hq
    by_cases ha : q.1 ∈ A0
    · exact Or.inr ⟨hq, ha, mem_univ _⟩
    · exact Or.inl ⟨ha, mem_univ _⟩
  have hfirst : (μ'.prod ν) (A0ᶜ ×ˢ (univ : Set (Fin J → E × E))) = μ' A0ᶜ := by
    rw [Measure.prod_prod, (measure_univ : ν univ = 1), mul_one]
  have hrestr : (μ'.prod ν) (F ∩ (A0 ×ˢ univ)) ≤ ((μ'.restrict A0).prod ν) F := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.le_restrict_apply _ _
  calc (μ'.prod ν) F ≤ (μ'.prod ν) ((A0ᶜ ×ˢ (univ : Set (Fin J → E × E))) ∪ (F ∩ (A0 ×ˢ univ))) :=
        measure_mono hsub
    _ ≤ (μ'.prod ν) (A0ᶜ ×ˢ (univ : Set (Fin J → E × E))) + (μ'.prod ν) (F ∩ (A0 ×ˢ univ)) :=
        measure_union_le _ _
    _ ≤ _ := by rw [hfirst]; exact add_le_add le_rfl hrestr

end SqrtDiffusion.Tests
