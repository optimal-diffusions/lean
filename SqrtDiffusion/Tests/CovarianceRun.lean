import SqrtDiffusion.Tests.ComputedAnchorCovarianceHistory

/-! # Literal covariance execution and evaluation transcript

The run stores the computed anchor, every positive and negative query point and
returned estimate, the paired derivative array, the root mean square statistic,
and the ordered list of score evaluations. All stored values and the statistic
are computed from the same actual field calls. This is the covariance block
only, not the complete local predictor transcript.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E
local notation "γPairs" J => Measure.pi (fun _ : Fin J => Measure.prod (stdGaussian E) (stdGaussian E))

/-- Stored data of one covariance test at a nominal point. -/
structure CovarianceRun (J : ℕ) where
  anchor : E
  plusPoints : Fin J → E
  minusPoints : Fin J → E
  plusEstimates : Fin J → E
  minusEstimates : Fin J → E
  probes : Fin J → E
  statistic : ℝ
  evaluations : List (Oracle.ScoreEvaluation (ι := ι))

/-- The two query evaluations of index `i`, positive then negative, in `Fin` order. -/
def covarianceQueryEvaluations (u a : ℝ) (x anchor : E) (J : ℕ) (gs : Fin J → E × E) :
    List (Oracle.ScoreEvaluation (ι := ι)) :=
  (List.ofFn fun i : Fin J =>
    [(⟨u + Real.log (Oracle.queryScale a), Oracle.estimateQuery a x anchor (gs i).1⟩ :
        Oracle.ScoreEvaluation (ι := ι)),
     ⟨u + Real.log (Oracle.queryScale a), Oracle.estimateQuery a x anchor (gs i).2⟩]).flatten

/-- Covariance test with the anchor already stored: exactly `2J` score evaluations. -/
def runCovarianceCached (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (gs : Fin J → E × E) : CovarianceRun (ι := ι) J :=
  let plus : Fin J → E := fun i => covarianceProbeEstimate field u a x anchor (gs i).1
  let minus : Fin J → E := fun i => covarianceProbeEstimate field u a x anchor (gs i).2
  let probes : Fin J → E := fun i => (Real.sqrt (2 * a))⁻¹ • (plus i - minus i)
  ⟨anchor, fun i => Oracle.estimateQuery a x anchor (gs i).1,
    fun i => Oracle.estimateQuery a x anchor (gs i).2, plus, minus, probes,
    Real.sqrt ((J : ℝ)⁻¹ * ∑ i, ‖probes i‖ ^ 2),
    covarianceQueryEvaluations u a x anchor J gs⟩

/-- Full covariance test: one actual anchor evaluation, stored, then the cached run. -/
def runCovariance (field : ℝ → E → E) (u a : ℝ) (x g0 : E) (J : ℕ)
    (gs : Fin J → E × E) : CovarianceRun (ι := ι) J :=
  let q0 : Oracle.ScoreEvaluation (ι := ι) :=
    ⟨u - Real.log (Oracle.queryScale a), Oracle.anchorQuery a x g0⟩
  let anchor := Oracle.queryScale a • field q0.time q0.point
  let r := runCovarianceCached field u a x anchor J gs
  { r with evaluations := q0 :: r.evaluations }

omit [Fintype ι] in
lemma covarianceQueryEvaluations_length (u a : ℝ) (x anchor : E) (J : ℕ) (gs : Fin J → E × E) :
    (covarianceQueryEvaluations u a x anchor J gs).length = 2 * J := by
  simp [covarianceQueryEvaluations, List.length_flatten, List.map_ofFn, Function.comp_def,
    mul_comm]

omit [Fintype ι] in
lemma covarianceQueryEvaluations_time (u a : ℝ) (x anchor : E) (J : ℕ) (gs : Fin J → E × E)
    (q : Oracle.ScoreEvaluation (ι := ι)) (hq : q ∈ covarianceQueryEvaluations u a x anchor J gs) :
    q.time = u + Real.log (Oracle.queryScale a) := by
  simp only [covarianceQueryEvaluations, List.mem_flatten, List.mem_ofFn] at hq
  obtain ⟨_, ⟨i, rfl⟩, hq⟩ := hq
  rcases List.mem_pair.mp hq with rfl | rfl <;> rfl

/-- The cached run stores the actual returned estimates and paired probes. -/
lemma runCovarianceCached_anchor (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (gs : Fin J → E × E) : (runCovarianceCached field u a x anchor J gs).anchor = anchor := rfl

lemma runCovarianceCached_probes (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (gs : Fin J → E × E) (i : Fin J) :
    (runCovarianceCached field u a x anchor J gs).probes i =
      pairedCovarianceProbe field u a x anchor (gs i) := rfl

lemma runCovarianceCached_statistic (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (gs : Fin J → E × E) :
    (runCovarianceCached field u a x anchor J gs).statistic =
      covarianceEstimateStatistic field u a x anchor J gs := rfl

/-- The transcript lists the stored query points, positive then negative, in `Fin` order. -/
lemma runCovarianceCached_evaluations (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (gs : Fin J → E × E) :
    (runCovarianceCached field u a x anchor J gs).evaluations =
      (List.ofFn fun i : Fin J =>
        [(⟨u + Real.log (Oracle.queryScale a),
            (runCovarianceCached field u a x anchor J gs).plusPoints i⟩ :
              Oracle.ScoreEvaluation (ι := ι)),
         ⟨u + Real.log (Oracle.queryScale a),
            (runCovarianceCached field u a x anchor J gs).minusPoints i⟩]).flatten := rfl

lemma runCovarianceCached_count (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (gs : Fin J → E × E) :
    (runCovarianceCached field u a x anchor J gs).evaluations.length = 2 * J :=
  covarianceQueryEvaluations_length u a x anchor J gs

lemma runCovariance_anchor (field : ℝ → E → E) (u a : ℝ) (x g0 : E) (J : ℕ)
    (gs : Fin J → E × E) :
    (runCovariance field u a x g0 J gs).anchor = Oracle.anchorEstimate field u a x g0 := rfl

lemma runCovariance_probes (field : ℝ → E → E) (u a : ℝ) (x g0 : E) (J : ℕ)
    (gs : Fin J → E × E) (i : Fin J) :
    (runCovariance field u a x g0 J gs).probes i =
      pairedCovarianceProbe field u a x (Oracle.anchorEstimate field u a x g0) (gs i) := rfl

/-- The full run's statistic uses the single stored anchor for every probe and sign. -/
lemma runCovariance_statistic (field : ℝ → E → E) (u a : ℝ) (x g0 : E) (J : ℕ)
    (gs : Fin J → E × E) :
    (runCovariance field u a x g0 J gs).statistic =
      covarianceEstimateStatistic field u a x (Oracle.anchorEstimate field u a x g0) J gs := rfl

lemma runCovariance_count (field : ℝ → E → E) (u a : ℝ) (x g0 : E) (J : ℕ)
    (gs : Fin J → E × E) :
    (runCovariance field u a x g0 J gs).evaluations.length = 1 + 2 * J := by
  simp [runCovariance, runCovarianceCached_count, add_comm]

/-- The full transcript starts with the anchor evaluation, followed by the `2J` probe queries. -/
lemma runCovariance_evaluations (field : ℝ → E → E) (u a : ℝ) (x g0 : E) (J : ℕ)
    (gs : Fin J → E × E) :
    (runCovariance field u a x g0 J gs).evaluations =
      ⟨u - Real.log (Oracle.queryScale a), Oracle.anchorQuery a x g0⟩ ::
        covarianceQueryEvaluations u a x (Oracle.anchorEstimate field u a x g0) J gs := rfl

/-- Physical score values: the stored anchor is `b` times the recorded anchor evaluation. -/
lemma runCovariance_physical_anchor (score : ℝ → E → E) (u a : ℝ) (x g0 : E) (J : ℕ)
    (gs : Fin J → E × E) :
    (runCovariance (Oracle.normalizedField score) u a x g0 J gs).anchor =
      Oracle.queryScale a • (⟨u - Real.log (Oracle.queryScale a), Oracle.anchorQuery a x g0⟩ :
        Oracle.ScoreEvaluation (ι := ι)).evaluate score := rfl

/-- Each stored returned estimate is `b⁻¹` times the physical value of its recorded evaluation. -/
lemma runCovarianceCached_physical_plus (score : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (gs : Fin J → E × E) (i : Fin J) :
    (runCovarianceCached (Oracle.normalizedField score) u a x anchor J gs).plusEstimates i =
      (Oracle.queryScale a)⁻¹ • (⟨u + Real.log (Oracle.queryScale a),
        (runCovarianceCached (Oracle.normalizedField score) u a x anchor J gs).plusPoints i⟩ :
          Oracle.ScoreEvaluation (ι := ι)).evaluate score := rfl

lemma runCovarianceCached_physical_minus (score : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (gs : Fin J → E × E) (i : Fin J) :
    (runCovarianceCached (Oracle.normalizedField score) u a x anchor J gs).minusEstimates i =
      (Oracle.queryScale a)⁻¹ • (⟨u + Real.log (Oracle.queryScale a),
        (runCovarianceCached (Oracle.normalizedField score) u a x anchor J gs).minusPoints i⟩ :
          Oracle.ScoreEvaluation (ι := ι)).evaluate score := rfl

omit [Fintype ι] in
/-- The recorded evaluations, run through the physical score, give the stored estimates
(times `b`) in positive-then-negative `Fin` order. -/
lemma covarianceQueryEvaluations_map_evaluate (score : ℝ → E → E) (u a : ℝ) (ha : 0 < a)
    (x anchor : E) (J : ℕ) (gs : Fin J → E × E) :
    (covarianceQueryEvaluations u a x anchor J gs).map (fun q => q.evaluate score) =
      (List.ofFn fun i : Fin J =>
        [Oracle.queryScale a • covarianceProbeEstimate (Oracle.normalizedField score) u a x anchor
            (gs i).1,
         Oracle.queryScale a • covarianceProbeEstimate (Oracle.normalizedField score) u a x anchor
            (gs i).2]).flatten := by
  simp only [covarianceQueryEvaluations, List.map_flatten, List.map_ofFn, Function.comp_def,
    List.map_cons, List.map_nil, covarianceProbeEstimate]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  have hb : Oracle.queryScale a ≠ 0 := (Oracle.queryScale_pos ha).ne'
  simp only [Oracle.ScoreEvaluation.evaluate_eq, smul_inv_smul₀ hb]

omit [MeasurableSpace H] in
/-- The run's statistic, as a function of the earlier history `h`, the anchor Gaussian and the
probe array, is literally the statistic of the covariance history with the computed anchor. -/
theorem runCovariance_statistic_eq_computedAnchor (field : ℝ → E → E) (u a : ℝ)
    (barX Δ : H → E) (J : ℕ) :
    (fun q : (H × E) × (Fin J → E × E) =>
      (runCovariance field u a (barX q.1.1 + Δ q.1.1) q.1.2 J q.2).statistic) =
      computedAnchorCovarianceStatistic field u a barX Δ J := rfl

/-- The false decision of the executed run's statistic has the C08 probability bound. -/
theorem runCovariance_falseDecision_probability_le [DecidableEq ι]
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E)
    (u a p c K C₀ rate D B cCov κTest L Ranchor κAnchor δ0 Lret cRet Cnom T Bshift eps0 eps1 : ℝ)
    (J : ℕ) (barX Δ : H → E)
    (data : ComputedAnchorCovarianceConditions μ prior field u a p c K C₀ rate D B cCov κTest L
      Ranchor κAnchor δ0 Lret cRet Cnom T Bshift eps0 eps1 J barX Δ) :
    ((μ.prod γ).prod (γPairs J)) (falseDecision
      (fun q : (H × E) × (Fin J → E × E) =>
        (runCovariance field u a (barX q.1.1 + Δ q.1.1) q.1.2 J q.2).statistic)
      (computedAnchorCovarianceTarget prior u barX Δ J)
      κTest L (κTest / 4) (3 * κTest)) ≤
      computedAnchorCovarianceErrorBudget μ a p cCov L κAnchor δ0 Lret cRet Cnom T eps0 eps1 J :=
  computedAnchorCovariance_falseDecision_probability_le μ prior field
    u a p c K C₀ rate D B cCov κTest L Ranchor κAnchor δ0 Lret cRet Cnom T Bshift eps0 eps1 J
    barX Δ data

/-- Joint measurability of the executed statistic for measurable earlier-history maps. -/
theorem measurable_runCovariance_statistic (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a : ℝ) (barX Δ : H → E)
    (hb : Measurable barX) (hΔ : Measurable Δ) (J : ℕ) :
    Measurable (fun q : (H × E) × (Fin J → E × E) =>
      (runCovariance field u a (barX q.1.1 + Δ q.1.1) q.1.2 J q.2).statistic) :=
  measurable_computedAnchorCovarianceStatistic field hf u a barX Δ hb hΔ J

end SqrtDiffusion.Tests
