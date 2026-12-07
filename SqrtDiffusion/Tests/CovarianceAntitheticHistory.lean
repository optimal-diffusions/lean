import SqrtDiffusion.Tests.CovarianceAntithetic
import SqrtDiffusion.Tests.CovarianceDecisionHistory

/-! # Antithetic covariance false decisions on finite reached histories

History form of `Tests/CovarianceAntithetic.lean`, in the manner of `CovarianceDecisionHistory.lean`: the direction array
`G ∈ (Fin J → E)` is independent of the unnormalized history measure, with law `Measure.pi (stdGaussian E)`.  The returned-score
errors at the two queries `G_i` and `-G_i` are controlled by the single-query bound
`covarianceHistorySingleReturnedBad_probability_le` (each of `G_i`, `-G_i` has law `stdGaussian E`).
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

omit [DecidableEq ι] in
lemma measurable_covarianceHistoryAntitheticError (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x β g : H → E) (hx : Measurable x) (hβ : Measurable β) (hg : Measurable g) :
    Measurable (fun h => antitheticCovarianceProbeError prior u a (x h) (β h) (g h)) := by
  have hm : Measurable (Channel.posteriorMean prior (u + Real.log (Oracle.queryScale a))) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hp := measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior) u a x β g hx hβ hg hm
  have hn := measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior) u a x β (fun h => -g h)
    hx hβ hg.neg hm
  have hi := measurable_covarianceHistoryIdealProbe prior u x g hx hg
  exact ((hp.sub hn).const_smul ((2 * Real.sqrt a)⁻¹)).sub hi

omit [DecidableEq ι] in
lemma measurableSet_covarianceHistoryGaussianBadA (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c C₀ rate D B : ℝ) (x β : H → E) (hx : Measurable x) (hβ : Measurable β) (J : ℕ) :
    MeasurableSet {q : H × (Fin J → E) |
      q.2 ∈ covarianceGaussianBadA prior u a p c C₀ rate D B (x q.1) (β q.1) J} := by
  have hx' : Measurable (fun q : H × (Fin J → E) => x q.1) := hx.comp measurable_fst
  have hβ' : Measurable (fun q : H × (Fin J → E) => β q.1) := hβ.comp measurable_fst
  have hg (i : Fin J) : Measurable (fun q : H × (Fin J → E) => q.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have herr (i : Fin J) := measurable_covarianceHistoryAntitheticError prior u a _ _ _ hx' hβ' (hg i)
  have hf := measurable_covarianceHistoryFrobeniusSq prior u _ hx'
  have hi (i : Fin J) := measurable_covarianceHistoryIdealProbe prior u _ _ hx' (hg i)
  have hrms : Measurable (fun q : H × (Fin J → E) =>
      antitheticCovarianceProbeErrorRMS prior u a (x q.1) (β q.1) J q.2) := by
    unfold antitheticCovarianceProbeErrorRMS rootMeanSquare
    exact ((Finset.measurable_sum _ (fun i _ => (herr i).norm.pow_const 2)).const_mul _).sqrt
  have hmoment : Measurable (fun q : H × (Fin J → E) => gaussianProbeMomentSq
      (Posterior.channelCovarianceMatrix prior u (x q.1)) J q.2) := by
    unfold gaussianProbeMomentSq
    exact (Finset.measurable_sum _ (fun i _ => (hi i).norm.pow_const 2)).const_mul _
  have hbudget : Measurable (fun q : H × (Fin J → E) =>
      2 * covarianceProbeCoarseBudget prior u a p c C₀ rate D B (x q.1)) := by
    unfold covarianceProbeCoarseBudget
    fun_prop
  exact (measurableSet_lt hbudget hrms).union
    ((measurableSet_lt hmoment (hf.div_const 2)).union (measurableSet_lt (hf.const_mul 2) hmoment))

/-- Nonnegative Fubini retains the complete finite history mass. -/
theorem covarianceHistoryGaussianBadA_probability_le (μ : Measure H) [IsFiniteMeasure μ]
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
    (μ.prod (Measure.pi (fun _ : Fin J => γ)))
      {q | q.2 ∈ covarianceGaussianBadA prior u a p c C₀ rate D B (x q.1) (β q.1) J} ≤
      μ univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) := by
  rw [Measure.prod_apply (measurableSet_covarianceHistoryGaussianBadA prior u a p c C₀ rate D B x β hx hβ J)]
  calc
    _ ≤ ∫⁻ _ : H, ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hexp, hK, hanchor] with h he hk hb
      exact covarianceGaussianBadA_measure_le prior u a p c K C₀ rate D (x h) (β h)
        ha hp hc hrate hD hK1 hKD he hk hprec B hB hfloor hb J hJ
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

omit [DecidableEq ι] in
/-- The selected antithetic query `G_i` or `-G_i` keeps the original finite history law. -/
theorem measurePreserving_covarianceHistoryCoordinateA (μ : Measure H) [IsFiniteMeasure μ]
    (J : ℕ) (i : Fin J) (sign : Bool) :
    MeasurePreserving (fun p : H × (Fin J → E) => (p.1, if sign then p.2 i else -(p.2 i)))
      (μ.prod (Measure.pi (fun _ : Fin J => γ))) (μ.prod γ) := by
  have hi := measurePreserving_eval (fun _ : Fin J => γ) i
  have hs : MeasurePreserving (fun g : E => if sign then g else -g) γ γ := by
    cases sign
    · exact stdGaussian_measurePreserving_neg
    · exact MeasurePreserving.id γ
  exact (MeasurePreserving.id μ).prod (hs.comp hi)

omit [DecidableEq ι] in
/-- Union of exactly two returned-estimate errors, at `G_i` and `-G_i`, for each direction. -/
theorem covarianceHistoryReturnedBadA_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a cCov L : ℝ) (barX Δ β : H → E)
    (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hf : Measurable (field (u + Real.log (Oracle.queryScale a)))) (J : ℕ) (budget : ℝ≥0∞)
    (hsingle : (μ.prod γ) (covarianceHistorySingleReturnedBad prior field u a cCov L barX Δ β) ≤ budget) :
    (μ.prod (Measure.pi (fun _ : Fin J => γ)))
      {p | ¬ covarianceReturnedErrorBoundsA prior field u a cCov L (barX p.1 + Δ p.1) (β p.1) J p.2} ≤
      2 * (J : ℝ≥0∞) * budget := by
  let bad := covarianceHistorySingleReturnedBad prior field u a cCov L barX Δ β
  let sel := fun (i : Fin J) (sign : Bool) (p : H × (Fin J → E)) =>
    (p.1, if sign then p.2 i else -(p.2 i))
  have hm := measurableSet_covarianceHistorySingleReturnedBad prior field u a cCov L barX Δ β hx hΔ hβ hf
  have hcoord (i : Fin J) (sign : Bool) :
      (μ.prod (Measure.pi (fun _ : Fin J => γ))) ((sel i sign) ⁻¹' bad) ≤ budget := by
    have hp := measurePreserving_covarianceHistoryCoordinateA (ι := ι) μ J i sign
    rw [← hp.map_eq, Measure.map_apply hp.measurable hm] at hsingle
    exact hsingle
  have hsub : {p | ¬ covarianceReturnedErrorBoundsA prior field u a cCov L (barX p.1 + Δ p.1) (β p.1) J p.2} ⊆
      ⋃ i : Fin J, ⋃ sign : Bool, (sel i sign) ⁻¹' bad := by
    intro p hp
    simp only [covarianceReturnedErrorBoundsA, not_forall, not_and, not_le] at hp
    obtain ⟨i, hi⟩ := hp
    apply mem_iUnion.mpr ⟨i, ?_⟩
    by_cases hfirst : cCov * Real.sqrt a * L < ‖covarianceProbeEstimate field u a (barX p.1 + Δ p.1) (β p.1) (p.2 i) -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a (barX p.1 + Δ p.1) (β p.1) (p.2 i)‖
    · exact mem_iUnion.mpr ⟨true, hfirst⟩
    · exact mem_iUnion.mpr ⟨false, hi (le_of_not_gt hfirst)⟩
  apply (measure_mono hsub).trans
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ i : Fin J, ∑ sign : Bool, budget := by
      exact Finset.sum_le_sum (fun i _ => (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum (fun sign _ => hcoord i sign)))
    _ = _ := by simp; ring

/-- **Antithetic covariance false decision on finite histories**: same budget as
`covarianceHistory_falseDecision_probability_le`, on the direction-array law `Measure.pi γ`, with the antithetic statistic
`Ŝ_cov = RMS((m̂⁺ - m̂⁻)/(2√a))`, `θ_A ≤ 1/8`, `E_A = 2e^{-rate p} + c_cov L ≤ κL/4`. -/
theorem covarianceHistoryA_falseDecision_probability_le (μ : Measure H) [IsFiniteMeasure μ]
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
    (hθ : covarianceTestThetaA a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveErrorA p rate cCov L ≤ κ * L / 4)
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
    (μ.prod (Measure.pi (fun _ : Fin J => γ))) (falseDecision
      (fun q => covarianceEstimateStatisticA field u a (barX q.1 + Δ q.1) (β q.1) J q.2)
      (fun q => Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (barX q.1 + Δ q.1))))
      κ L (κ / 4) (3 * κ)) ≤
      μ univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
      2 * (J : ℝ≥0∞) * covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps2 := by
  let ν := Measure.pi (fun _ : Fin J => γ)
  let G := {q : H × (Fin J → E) | q.2 ∈
    covarianceGaussianBadA prior u a p c C₀ rate D B (barX q.1 + Δ q.1) (β q.1) J}
  let R := {q : H × (Fin J → E) | ¬
    covarianceReturnedErrorBoundsA prior field u a cCov L (barX q.1 + Δ q.1) (β q.1) J q.2}
  have hgauss := covarianceHistoryGaussianBadA_probability_le μ prior u a p c K C₀ rate D B
    (fun h => barX h + Δ h) β (hx.add hΔ) hβ ha hp hc hrate hD hK1 hKD hexp hK hprec hB hfloor hanchor J hJ
  have hsingle := covarianceHistorySingleReturnedBad_probability_le μ prior field u a cCov L Lret cRet Cnom T eps2
    ha hcCov hL hLret hcRet hCnom hT barX Δ β hx hΔ hβ hsmall htrace hnom hf hint herr
  have hreturned := covarianceHistoryReturnedBadA_probability_le μ prior field u a cCov L barX Δ β
    hx hΔ hβ hf J _ hsingle
  have hprojection := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)
  have hsub : falseDecision
      (fun q : H × (Fin J → E) => covarianceEstimateStatisticA field u a (barX q.1 + Δ q.1) (β q.1) J q.2)
      (fun q => Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (barX q.1 + Δ q.1))))
      κ L (κ / 4) (3 * κ) ≤ᵐ[μ.prod ν] G ∪ R := by
    filter_upwards [hprojection.ae hexp, hprojection.ae hK, hprojection.ae hanchor] with q he hk hb
    intro hfalse
    by_cases hg : q ∈ G
    · exact Or.inl hg
    by_cases hr : q ∈ R
    · exact Or.inr hr
    have hret : covarianceReturnedErrorBoundsA prior field u a cCov L (barX q.1 + Δ q.1) (β q.1) J q.2 :=
      Classical.not_not.mp hr
    have hdecision := (covarianceTestA_gaussian_guarantee prior u a p c K C₀ rate D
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
