import SqrtDiffusion.Tests.CovarianceScoreHistory
import SqrtDiffusion.Tests.TolerantDecision
import SqrtDiffusion.Channel.MomentDomination

/-! # Actual covariance false decisions on finite reached histories

The current Gaussian array is independent of the unnormalized history measure.
All Gaussian and same-query score exceptions are derived before decisions.
The nominal-law and localization premises still belong to the adaptive caller.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

omit [DecidableEq ι] in
lemma measurable_covarianceHistoryMatrixEntry (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x : H → E) (hx : Measurable x) (i j : ι) :
    Measurable (fun h => Posterior.channelCovarianceMatrix prior u (x h) i j) := by
  have hC := (Channel.measurable_posteriorCovariance prior).comp ((measurable_const (a := u)).prodMk hx)
  unfold Posterior.channelCovarianceMatrix
  exact (show Continuous (fun C : E →L[ℝ] E =>
    ⟪C (EuclideanSpace.basisFun ι ℝ i), EuclideanSpace.basisFun ι ℝ j⟫) from by fun_prop).measurable.comp hC

omit [DecidableEq ι] in
lemma measurable_covarianceHistoryFrobeniusSq (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x : H → E) (hx : Measurable x) :
    Measurable (fun h => Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (x h))) := by
  unfold Posterior.frobeniusSq
  exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
    (measurable_covarianceHistoryMatrixEntry prior u x hx i j).pow_const 2))

omit [DecidableEq ι] in
lemma measurable_covarianceHistoryIdealProbe (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x g : H → E) (hx : Measurable x) (hg : Measurable g) :
    Measurable (fun h => Posterior.gaussianMatrixLinearMap
      (Posterior.channelCovarianceMatrix prior u (x h)) (g h)) := by
  simp_rw [gaussianMatrixLinearMap_channelCovariance]
  have hC := (Channel.measurable_posteriorCovariance prior).comp ((measurable_const (a := u)).prodMk hx)
  exact (show Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) from by fun_prop).measurable.comp (hC.prodMk hg)

omit [DecidableEq ι] in
lemma measurable_covarianceHistoryPairedError (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x β : H → E) (g : H → E × E)
    (hx : Measurable x) (hβ : Measurable β) (hg : Measurable g) :
    Measurable (fun h => pairedCovarianceProbeError prior u a (x h) (β h) (g h)) := by
  have hm : Measurable (Channel.posteriorMean prior (u + Real.log (Oracle.queryScale a))) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hp := measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior) u a x β _ hx hβ hg.fst hm
  have hn := measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior) u a x β _ hx hβ hg.snd hm
  have hd : Measurable (fun h => covarianceProbeDirection (g h)) := by
    unfold covarianceProbeDirection; fun_prop
  have hi := measurable_covarianceHistoryIdealProbe prior u x _ hx hd
  exact ((hp.sub hn).const_smul ((Real.sqrt (2 * a))⁻¹)).sub hi

omit [DecidableEq ι] in
/-- Joint measurability uses actual covariance and posterior-mean maps. -/
lemma measurableSet_covarianceHistoryGaussianBad (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c C₀ rate D B : ℝ) (x β : H → E) (hx : Measurable x) (hβ : Measurable β) (J : ℕ) :
    MeasurableSet {q : H × (Fin J → E × E) |
      q.2 ∈ covarianceGaussianBad prior u a p c C₀ rate D B (x q.1) (β q.1) J} := by
  have hx' : Measurable (fun q : H × (Fin J → E × E) => x q.1) := hx.comp measurable_fst
  have hβ' : Measurable (fun q : H × (Fin J → E × E) => β q.1) := hβ.comp measurable_fst
  have hg (i : Fin J) : Measurable (fun q : H × (Fin J → E × E) => q.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have herr (i : Fin J) := measurable_covarianceHistoryPairedError prior u a _ _ _ hx' hβ' (hg i)
  have hf := measurable_covarianceHistoryFrobeniusSq prior u _ hx'
  have hi (i : Fin J) : Measurable (fun q : H × (Fin J → E × E) =>
      Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior u (x q.1))
        (covarianceProbeDirection (q.2 i))) := by
    apply measurable_covarianceHistoryIdealProbe prior u _ _ hx'
    unfold covarianceProbeDirection; fun_prop
  have hrms : Measurable (fun q : H × (Fin J → E × E) =>
      covarianceProbeErrorRMS prior u a (x q.1) (β q.1) J q.2) := by
    unfold covarianceProbeErrorRMS rootMeanSquare
    exact ((Finset.measurable_sum _ (fun i _ => (herr i).norm.pow_const 2)).const_mul _).sqrt
  have hmoment : Measurable (fun q : H × (Fin J → E × E) => gaussianProbeMomentSq
      (Posterior.channelCovarianceMatrix prior u (x q.1)) J (fun i => covarianceProbeDirection (q.2 i))) := by
    unfold gaussianProbeMomentSq
    exact (Finset.measurable_sum _ (fun i _ => (hi i).norm.pow_const 2)).const_mul _
  have hbudget : Measurable (fun q : H × (Fin J → E × E) =>
      2 * (Real.sqrt 2 * covarianceProbeCoarseBudget prior u a p c C₀ rate D B (x q.1))) := by
    unfold covarianceProbeCoarseBudget
    fun_prop
  exact (measurableSet_lt hbudget hrms).union
    ((measurableSet_lt hmoment (hf.div_const 2)).union (measurableSet_lt (hf.const_mul 2) hmoment))

/-- Nonnegative Fubini retains the complete finite history mass. -/
theorem covarianceHistoryGaussianBad_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c K C₀ rate D B : ℝ) (x β : H → E) (hx : Measurable x) (hβ : Measurable β)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
    (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
      (x h - Channel.posteriorMean prior u (x h)) (Channel.posteriorFluctuation prior u (x h) y)))
      (Channel.posterior prior u (x h)))
    (hK : ∀ᵐ h ∂μ, (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
      (x h - Channel.posteriorMean prior u (x h)) (Channel.posteriorFluctuation prior u (x h) y))
      ∂Channel.posterior prior u (x h)) ≤ Real.exp K)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
      (Posterior.conditioningRadiusCoefficient c C₀ rate)) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ∀ᵐ h ∂μ, ‖β h - Channel.posteriorMean prior u (x h)‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J) :
    (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ)))
      {q | q.2 ∈ covarianceGaussianBad prior u a p c C₀ rate D B (x q.1) (β q.1) J} ≤
      μ univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) := by
  rw [Measure.prod_apply (measurableSet_covarianceHistoryGaussianBad prior u a p c C₀ rate D B x β hx hβ J)]
  calc
    _ ≤ ∫⁻ _ : H, ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hexp, hK, hanchor] with h he hk hb
      exact covarianceGaussianBad_measure_le prior u a p c K C₀ rate D (x h) (β h)
        ha hp hc hrate hD hK1 hKD he hk hprec B hB hfloor hb J hJ
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

/-- Actual two tolerant covariance decisions, with all original C04 guards explicit.

The score term has the unnormalized nominal domination coefficient. The factor
`2 * J` applies only to score and retention exceptions, not Gaussian RMS error.
-/
theorem covarianceHistory_falseDecision_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p c K C₀ rate D B cCov κ L Lret cRet Cnom T eps2 : ℝ)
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
    (J : ℕ) (hJ : 0 < J) (hL : 1 ≤ L) (hcCov : 0 < cCov) (hκ : 0 < κ)
    (hθ : covarianceTestTheta a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveError p rate cCov L ≤ κ * L / 4)
    (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T)
    (hsmall : ∀ᵐ h ∂μ, ‖Oracle.estimateHistoryShift prior u a barX Δ β h‖ ^ 2 ≤ cRet / Lret)
    (htrace : ∀ᵐ h ∂μ, a * Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (hf : Measurable (field (u + Real.log (Oracle.queryScale a))))
    (hint : Integrable (fun y => ‖covarianceHistoryScoreError prior field u a y‖ ^ 2)
      (Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))))
    (_heps2 : 0 ≤ eps2)
    (herr : (∫ y, ‖covarianceHistoryScoreError prior field u a y‖ ^ 2
      ∂Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))) ≤ eps2) :
    (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ))) (falseDecision
      (fun q => covarianceEstimateStatistic field u a (barX q.1 + Δ q.1) (β q.1) J q.2)
      (fun q => Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (barX q.1 + Δ q.1))))
      κ L (κ / 4) (3 * κ)) ≤
      μ univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
      2 * (J : ℝ≥0∞) * covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps2 := by
  let ν := Measure.pi (fun _ : Fin J => (γ).prod γ)
  let G := {q : H × (Fin J → E × E) | q.2 ∈
    covarianceGaussianBad prior u a p c C₀ rate D B (barX q.1 + Δ q.1) (β q.1) J}
  let R := {q : H × (Fin J → E × E) | ¬
    covarianceReturnedErrorBounds prior field u a cCov L (barX q.1 + Δ q.1) (β q.1) J q.2}
  have hgauss := covarianceHistoryGaussianBad_probability_le μ prior u a p c K C₀ rate D B
    (fun h => barX h + Δ h) β (hx.add hΔ) hβ ha hp hc hrate hD hK1 hKD hexp hK hprec hB hfloor hanchor J hJ
  have hsingle := covarianceHistorySingleReturnedBad_probability_le μ prior field u a cCov L Lret cRet Cnom T eps2
    ha hcCov hL hLret hcRet hCnom hT barX Δ β hx hΔ hβ hsmall htrace hnom hf hint herr
  have hreturned := covarianceHistoryReturnedBad_probability_le μ prior field u a cCov L barX Δ β
    hx hΔ hβ hf J _ hsingle
  have hprojection := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)
  have hsub : falseDecision
      (fun q : H × (Fin J → E × E) => covarianceEstimateStatistic field u a (barX q.1 + Δ q.1) (β q.1) J q.2)
      (fun q => Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (barX q.1 + Δ q.1))))
      κ L (κ / 4) (3 * κ) ≤ᵐ[μ.prod ν] G ∪ R := by
    filter_upwards [hprojection.ae hexp, hprojection.ae hK, hprojection.ae hanchor] with q he hk hb
    intro hfalse
    by_cases hg : q ∈ G
    · exact Or.inl hg
    by_cases hr : q ∈ R
    · exact Or.inr hr
    have hret : covarianceReturnedErrorBounds prior field u a cCov L (barX q.1 + Δ q.1) (β q.1) J q.2 :=
      Classical.not_not.mp hr
    have hdecision := (covarianceTest_gaussian_guarantee prior u a p c K C₀ rate D
      (barX q.1 + Δ q.1) (β q.1) ha hp hc hrate hD hK1 hKD he hk hprec B hB hfloor hb J hJ
      field L cCov κ hL hcCov.le hκ hθ hE).2 q.2 hg hret
    rcases hfalse with hs | hc'
    · exact False.elim ((not_lt_of_ge (hdecision.1 hs.1)) (by simpa only [mul_assoc] using hs.2))
    · have hcomplete : Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior u (barX q.1 + Δ q.1))) ≤ κ * L / 4 := by
        convert hc'.2 using 1; ring
      exact False.elim ((not_lt_of_ge (hdecision.2 hcomplete)) hc'.1)
  exact (measure_mono_ae hsub).trans ((measure_union_le G R).trans (add_le_add hgauss hreturned))

end SqrtDiffusion.Tests
