import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFailEvals
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxSchedGuards
import SqrtDiffusion.Tests.ApproxMoment.KLScore

/-!
# Weighted first prescribed-score failure under `eq:schedule`, forward KL program (`prop:predictor-certificate` (ii))

Manuscript (`main_upper_v3_sections`, `f52185f`): item (ii) of `prop:predictor-certificate` and the end of its proof:

  `E[w 1{the first exception is a prescribed score error failure}] ≤ 𝔏₂^C h̄ ε_sc²/η`,

"The score assumption and Markov's inequality bound a first failure of a prescribed norm bound by `C ε_sc²/(a_h L_h²)`.
Lemma `lem:forward-kl-score` bounds a replica failure by `C J_cov 𝔏₂² h² ε_sc²/a_h`."  Plan, hypothesis tables and
what remains: `docs/implementation/T5-v3-kl-fail-sched.md`.

* `firstScoreFailure_weighted_gen`: the Markov bound and the union over an arbitrary finite family of evaluations, with the
  restricted query law dominated by `C_dom q_{t_e}` (explicit hypothesis `hdom`);
* `dirApproxV3KL_firstScoreFailure_weighted(_uniform)`: its instance for `DirApproxV3KLEval P` (cache, probes, nodes, validation
  nodes; no anchor query, no mixed-time evaluations);
* `dirApproxV3KL_firstScoreFailure_le_sched`: under `eq:schedule`, threshold `c_cov √a_h L_h`:
  `≤ (256 C₀⁴ C_dom/(c_cov² c_a)) 𝔏₂⁹ h̄ ε_sc²/η`;
* `dirApproxV3KL_replica_firstFailure_le_sched`: the KL replica term of `lem:forward-kl-score` (replaces the v2 mixed-time term):
  `≤ J_cov (288 C_dom'(1+B_δ) 𝔏₂²/(c_a ϑ²)) h̄ ε_sc²/η`;
* `dirApproxV3KL_firstFailure_le_sched(_pow)`: both on the product space `H × (arrays)`, `≤ 𝔏₂^{n+9} h̄ ε_sc²/η`.

The statements hold for every `h` with `0 ≤ h`, `3h ≤ log 2` (KL term): coarse intervals only enter through `h̄`.
-/

noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters

section Generic

variable {ι : Type*} [Fintype ι] {Ω Ev : Type*} [MeasurableSpace Ω] [Fintype Ev]

/-- **The Markov bound and the union over a finite family of evaluations** (generic form of
`dirApprox_firstScoreFailure_weighted`).  For every evaluation `e` of time `t_e ≤ u_max`, let `retained e` be the set of
histories on which `e` is reached with no earlier exception and `query e` its measurable query point, whose restricted law is
dominated, `μ|_{retained e} ∘ (query e)⁻¹ ≤ C_dom q_{t_e}`.  Under the score error assumption with constant `ε_sc`, the measure
of the histories that reach some evaluation `e` and violate its prescribed bound `‖(m̂ - m)(x^q)‖ ≤ θ_e` is at most
`∑_e C_dom ε_sc²/θ_e²`.  Nothing is normalized. -/
theorem firstScoreFailure_weighted_gen (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hf : Measurable (Function.uncurry field))
    (t : Ev → ℝ) (μ : Measure Ω) (retained : Ev → Set Ω) (query : Ev → Ω → EuclideanSpace ℝ ι)
    (hq : ∀ e, Measurable (query e)) (umax εsc : ℝ) (hass : ScoreErrorAssumption prior field umax εsc)
    (ht : ∀ e, t e ≤ umax) (Cdom : ℝ≥0∞)
    (hdom : ∀ e, Oracle.restrictedQueryLaw μ (retained e) (query e) ≤
      Cdom • Channel.outputLaw prior (t e))
    (θ : Ev → ℝ) (hθ : ∀ e, 0 < θ e) :
    μ (⋃ e, retained e ∩ {ω | θ e < ‖Tests.meanHistoryScoreError prior field (t e) (query e ω)‖}) ≤
      ∑ e, (Cdom * ENNReal.ofReal (εsc ^ 2)) / ENNReal.ofReal (θ e ^ 2) := by
  classical
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [inter_comm]
  refine (Measure.le_restrict_apply _ _).trans ?_
  exact Oracle.restricted_query_error_probability μ (retained e) (query e) (hq e)
    (Channel.outputLaw prior (t e)) Cdom (ENNReal.ofReal (εsc ^ 2)) (hdom e)
    (Tests.meanHistoryScoreError prior field (t e))
    (Tests.measurable_meanHistoryScoreError prior field hf _) (θ e) (hθ e) (hass _ (ht e))

/-- **The same with a common lower bound `θ_min`**: `≤ N C_dom ε_sc²/θ_min²` with `N` the number of evaluations. -/
theorem firstScoreFailure_weighted_gen_uniform (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hf : Measurable (Function.uncurry field))
    (t : Ev → ℝ) (μ : Measure Ω) (retained : Ev → Set Ω) (query : Ev → Ω → EuclideanSpace ℝ ι)
    (hq : ∀ e, Measurable (query e)) (umax εsc : ℝ) (hass : ScoreErrorAssumption prior field umax εsc)
    (ht : ∀ e, t e ≤ umax) (Cdom : ℝ≥0∞)
    (hdom : ∀ e, Oracle.restrictedQueryLaw μ (retained e) (query e) ≤
      Cdom • Channel.outputLaw prior (t e))
    (θ : Ev → ℝ) {θmin : ℝ} (hθmin : 0 < θmin) (hθ : ∀ e, θmin ≤ θ e) :
    μ (⋃ e, retained e ∩ {ω | θ e < ‖Tests.meanHistoryScoreError prior field (t e) (query e ω)‖}) ≤
      (Fintype.card Ev : ℝ≥0∞) * ((Cdom * ENNReal.ofReal (εsc ^ 2)) / ENNReal.ofReal (θmin ^ 2)) := by
  classical
  refine (firstScoreFailure_weighted_gen prior field hf t μ retained query hq umax εsc hass ht Cdom hdom θ
    (fun e => hθmin.trans_le (hθ e))).trans ?_
  calc ∑ e, (Cdom * ENNReal.ofReal (εsc ^ 2)) / ENNReal.ofReal (θ e ^ 2)
      ≤ ∑ _e : Ev, (Cdom * ENNReal.ofReal (εsc ^ 2)) / ENNReal.ofReal (θmin ^ 2) := by
        refine Finset.sum_le_sum fun e _ => ?_
        refine ENNReal.div_le_div_left ?_ _
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hθmin.le (hθ e) 2)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Generic

section Domination

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- Restricting the histories only decreases the query law. -/
theorem restrictedQueryLaw_le_map (μ : Measure Ω) (retained : Set Ω) (query : Ω → EuclideanSpace ℝ ι)
    (hq : Measurable query) : Oracle.restrictedQueryLaw μ retained query ≤ μ.map query := by
  unfold Oracle.restrictedQueryLaw
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply hq hs, Measure.map_apply hq hs]
  exact Measure.restrict_le_self _

/-- **Domination of the cached estimate** (`prop:predictor-certificate` (ii): "the law of the cached estimate's query point is at
most `q_s`"): if the starting points satisfy `μ.map z ≤ q_s`, then the restricted query law of the raw cache evaluation is at most
`1 • q_s`. -/
theorem cache_domination (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (μ : Measure Ω)
    (retained : Set Ω) (z : Ω → EuclideanSpace ℝ ι) (hz : Measurable z) (s : ℝ)
    (hμ : μ.map z ≤ Channel.outputLaw prior s) :
    Oracle.restrictedQueryLaw μ retained z ≤ (1 : ℝ≥0∞) • Channel.outputLaw prior s := by
  rw [one_smul]
  exact (restrictedQueryLaw_le_map μ retained z hz).trans hμ

omit [Fintype ι] in
/-- A domination constant may be enlarged. -/
theorem restrictedQueryLaw_le_of_le_const (μ : Measure Ω) (retained : Set Ω) (query : Ω → EuclideanSpace ℝ ι)
    (ν : Measure (EuclideanSpace ℝ ι)) {C C' : ℝ≥0∞} (h : Oracle.restrictedQueryLaw μ retained query ≤ C • ν)
    (hC : C ≤ C') : Oracle.restrictedQueryLaw μ retained query ≤ C' • ν := by
  refine h.trans ?_
  rw [Measure.le_iff']
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left hC _

/-- **Assembling `hdom`**: the cache evaluation is dominated by `q_s` itself (`cache_domination`, from `μ.map (query e) ≤ q_s`),
every other evaluation by `C q_{t_e}` (`hrest`, the domination chain); with `1 ≤ C` this is the hypothesis `hdom` of the
weighted bounds, for every evaluation. -/
theorem dirApproxV3KL_hdom_of_cache (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (a : ℝ) (u : DirApproxV3KLSlot P → ℝ) (μ : Measure Ω)
    (retained : DirApproxV3KLEval P → Set Ω) (query : DirApproxV3KLEval P → Ω → EuclideanSpace ℝ ι)
    (hq : ∀ e, Measurable (query e)) {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hcache : ∀ e, e.1 = DirApproxV3KLSlot.cache →
      μ.map (query e) ≤ Channel.outputLaw prior (dirApproxV3KLEvalTime a u e))
    (hrest : ∀ e, e.1 ≠ DirApproxV3KLSlot.cache →
      Oracle.restrictedQueryLaw μ (retained e) (query e) ≤ C • Channel.outputLaw prior (dirApproxV3KLEvalTime a u e)) :
    ∀ e, Oracle.restrictedQueryLaw μ (retained e) (query e) ≤
      C • Channel.outputLaw prior (dirApproxV3KLEvalTime a u e) := by
  intro e
  by_cases he : e.1 = DirApproxV3KLSlot.cache
  · have h1 : Oracle.restrictedQueryLaw μ (retained e) (query e) ≤
        (1 : ℝ≥0∞) • Channel.outputLaw prior (dirApproxV3KLEvalTime a u e) := by
      rw [one_smul]
      exact (restrictedQueryLaw_le_map μ (retained e) (query e) (hq e)).trans (hcache e he)
    exact restrictedQueryLaw_le_of_le_const μ (retained e) (query e) _ h1 hC
  · exact hrest e he

end Domination

section KLProgram

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- `N · (C ε²/θ²)` computed in `ℝ≥0∞` is `ofReal (N C ε²/θ²)`. -/
theorem klNat_mul_ofReal_div_eq (N : ℕ) {Cd ε2 θ : ℝ} (hC : 0 ≤ Cd) (hθ : 0 < θ) :
    (N : ℝ≥0∞) * ((ENNReal.ofReal Cd * ENNReal.ofReal ε2) / ENNReal.ofReal (θ ^ 2)) =
      ENNReal.ofReal (N * Cd * ε2 / θ ^ 2) := by
  by_cases hε : 0 ≤ ε2
  · rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  · have h1 : ENNReal.ofReal ε2 = 0 := ENNReal.ofReal_of_nonpos (by linarith)
    rw [h1]
    have : N * Cd * ε2 / θ ^ 2 ≤ 0 := by
      have : 0 ≤ (N : ℝ) * Cd := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos this (by linarith : ε2 ≤ 0)
      exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
    simp [ENNReal.ofReal_of_nonpos this]

/-- **Weighted first prescribed-score failure, coarse step of the forward KL program.**  For every evaluation `e` of
`DirApproxV3KLEval P` let `retained e` be the set of histories on which `e` is reached with no earlier exception and `query e`
its query point (`z` for the cache, `x^est` for the others), with restricted law at most `C_dom q_{t_e}` at its time
`t_e = dirApproxV3KLEvalTime`.  Then the measure of the histories that reach some `e` and fail `‖(m̂ - m)(x^q)‖ ≤ θ_e` is at most
`∑_e C_dom ε_sc²/θ_e²`. -/
theorem dirApproxV3KL_firstScoreFailure_weighted (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hf : Measurable (Function.uncurry field))
    (P : DirApproxParams) (u : DirApproxV3KLSlot P → ℝ) (μ : Measure Ω)
    (retained : DirApproxV3KLEval P → Set Ω) (query : DirApproxV3KLEval P → Ω → EuclideanSpace ℝ ι)
    (hq : ∀ e, Measurable (query e)) (umax εsc : ℝ) (hass : ScoreErrorAssumption prior field umax εsc)
    (hu : ∀ e, dirApproxV3KLEvalTime P.a u e ≤ umax) (Cdom : ℝ≥0∞)
    (hdom : ∀ e, Oracle.restrictedQueryLaw μ (retained e) (query e) ≤
      Cdom • Channel.outputLaw prior (dirApproxV3KLEvalTime P.a u e))
    (θ : DirApproxV3KLEval P → ℝ) (hθ : ∀ e, 0 < θ e) :
    μ (⋃ e, retained e ∩ {ω | θ e < ‖Tests.meanHistoryScoreError prior field
        (dirApproxV3KLEvalTime P.a u e) (query e ω)‖}) ≤
      ∑ e, (Cdom * ENNReal.ofReal (εsc ^ 2)) / ENNReal.ofReal (θ e ^ 2) :=
  firstScoreFailure_weighted_gen prior field hf (dirApproxV3KLEvalTime P.a u) μ retained query hq umax εsc
    hass hu Cdom hdom θ hθ

/-- **The same with a common threshold**: `θ_e ≥ θ_min > 0` gives `N C_dom ε_sc²/θ_min²` with
`N = dirApproxV3KLCoarseAllowance P` (`dirApproxV3KLEval_card`, `1 ≤ J`). -/
theorem dirApproxV3KL_firstScoreFailure_weighted_uniform (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hf : Measurable (Function.uncurry field))
    (P : DirApproxParams) (hJ : 1 ≤ P.J) (u : DirApproxV3KLSlot P → ℝ) (μ : Measure Ω)
    (retained : DirApproxV3KLEval P → Set Ω) (query : DirApproxV3KLEval P → Ω → EuclideanSpace ℝ ι)
    (hq : ∀ e, Measurable (query e)) (umax εsc : ℝ) (hass : ScoreErrorAssumption prior field umax εsc)
    (hu : ∀ e, dirApproxV3KLEvalTime P.a u e ≤ umax) (Cdom : ℝ≥0∞)
    (hdom : ∀ e, Oracle.restrictedQueryLaw μ (retained e) (query e) ≤
      Cdom • Channel.outputLaw prior (dirApproxV3KLEvalTime P.a u e))
    (θ : DirApproxV3KLEval P → ℝ) {θmin : ℝ} (hθmin : 0 < θmin) (hθ : ∀ e, θmin ≤ θ e) :
    μ (⋃ e, retained e ∩ {ω | θ e < ‖Tests.meanHistoryScoreError prior field
        (dirApproxV3KLEvalTime P.a u e) (query e ω)‖}) ≤
      (dirApproxV3KLCoarseAllowance P : ℝ≥0∞) *
        ((Cdom * ENNReal.ofReal (εsc ^ 2)) / ENNReal.ofReal (θmin ^ 2)) := by
  rw [← dirApproxV3KLEval_card P hJ]
  exact firstScoreFailure_weighted_gen_uniform prior field hf (dirApproxV3KLEvalTime P.a u) μ retained query hq
    umax εsc hass hu Cdom hdom θ hθmin hθ

open DirApproxSchedData in
/-- **The weighted first prescribed-score failure bound for the coarse step of the forward KL program under `eq:schedule`**
(`prop:predictor-certificate` (ii), the part outside the KL replica term).

Setting: `S : DirApproxSchedData`, an interval size `h`, the numbers `P = schedParams S h` of the step.  `k` are the class-wise
prescribed thresholds, each at least `θ = c_cov √a_h L_h` (`eq:prescribed-score-error`; the manuscript requires exactly this
bound for every evaluation, the cache included).  Hypotheses of the statement, none derived here:

* the score error assumption `eq:score-assumption-normalized` with constant `ε_sc` (`hass`), at the query times of the
  evaluations, which are at most `u_max` (`hu`);
* the domination `μ_u^res ≤ C_dom q_{t_e}` of the restricted query law of every evaluation (`hdom`; for the cache evaluation
  this is `cache_domination`, with `C_dom ≥ 1`), with the absolute constant `C_dom = Cd`.

Then the weighted measure of the histories that reach an evaluation `e` and violate its prescribed bound there is at most
`(256 C₀⁴ C_dom/(c_cov² c_a)) 𝔏₂⁹ h̄ ε_sc²/η`. -/
theorem dirApproxV3KL_firstScoreFailure_le_sched (S : DirApproxSchedData) {h : ℝ}
    (k : DirApproxV3KLThresholds)
    (hk0 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.cache)
    (hk1 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.probe)
    (hk2 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.node)
    (hk3 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.validation)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hf : Measurable (Function.uncurry field))
    (u : DirApproxV3KLSlot (schedParams S h) → ℝ) (μ : Measure Ω)
    (retained : DirApproxV3KLEval (schedParams S h) → Set Ω)
    (query : DirApproxV3KLEval (schedParams S h) → Ω → EuclideanSpace ℝ ι)
    (hq : ∀ e, Measurable (query e)) (umax εsc : ℝ) (hass : ScoreErrorAssumption prior field umax εsc)
    (hu : ∀ e, dirApproxV3KLEvalTime (schedParams S h).a u e ≤ umax) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdom : ∀ e, Oracle.restrictedQueryLaw μ (retained e) (query e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior (dirApproxV3KLEvalTime (schedParams S h).a u e)) :
    μ (⋃ e, retained e ∩ {ω | dirApproxV3KLEvalThreshold (schedParams S h) k e <
        ‖Tests.meanHistoryScoreError prior field (dirApproxV3KLEvalTime (schedParams S h).a u e) (query e ω)‖}) ≤
      ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) := by
  have hθ := S.klThreshold_pos h
  have hge := dirApproxV3KLEvalThreshold_ge (schedParams S h) k hk0 hk1 hk2 hk3
  have h1 := dirApproxV3KL_firstScoreFailure_weighted_uniform prior field hf (schedParams S h) S.one_le_J u μ
    retained query hq umax εsc hass hu (ENNReal.ofReal Cd) hdom
    (dirApproxV3KLEvalThreshold (schedParams S h) k) hθ hge
  refine h1.trans ?_
  rw [klNat_mul_ofReal_div_eq _ hCd hθ]
  apply ENNReal.ofReal_le_ofReal
  have hN : ((dirApproxV3KLCoarseAllowance (schedParams S h) : ℕ) : ℝ) ≤ 256 * S.c.C0 ^ 4 * S.L2 :=
    S.dirApproxV3KLEvalTotal_le_L2
  exact S.dirApproxV3KL_markov_sched hCd (sq_nonneg εsc) hN

/-- **The coarse bound in the manuscript's form `𝔏₂^C h̄ ε_sc²/η`**: if `256 C₀⁴ C_dom/(c_cov² c_a) ≤ 𝔏₂ⁿ`
(`exists_nat_le_L2_pow` gives such an `n` depending only on the absolute constants), the bound is at most
`𝔏₂^{n+9} h̄ ε_sc²/η`. -/
theorem dirApproxV3KL_firstScoreFailure_le_sched_pow (S : DirApproxSchedData) {h : ℝ}
    (k : DirApproxV3KLThresholds)
    (hk0 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.cache)
    (hk1 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.probe)
    (hk2 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.node)
    (hk3 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.validation)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hf : Measurable (Function.uncurry field))
    (u : DirApproxV3KLSlot (schedParams S h) → ℝ) (μ : Measure Ω)
    (retained : DirApproxV3KLEval (schedParams S h) → Set Ω)
    (query : DirApproxV3KLEval (schedParams S h) → Ω → EuclideanSpace ℝ ι)
    (hq : ∀ e, Measurable (query e)) (umax εsc : ℝ) (hass : ScoreErrorAssumption prior field umax εsc)
    (hu : ∀ e, dirApproxV3KLEvalTime (schedParams S h).a u e ≤ umax) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdom : ∀ e, Oracle.restrictedQueryLaw μ (retained e) (query e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior (dirApproxV3KLEvalTime (schedParams S h).a u e))
    {n : ℕ} (hn : 256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca) ≤ S.L2 ^ n) :
    μ (⋃ e, retained e ∩ {ω | dirApproxV3KLEvalThreshold (schedParams S h) k e <
        ‖Tests.meanHistoryScoreError prior field (dirApproxV3KLEvalTime (schedParams S h).a u e) (query e ω)‖}) ≤
      ENNReal.ofReal (S.L2 ^ (n + 9) * S.sched.barH h * εsc ^ 2 / S.eta) := by
  refine (dirApproxV3KL_firstScoreFailure_le_sched S k hk0 hk1 hk2 hk3 prior field hf u μ retained query hq umax
    εsc hass hu hCd hdom).trans (ENNReal.ofReal_le_ofReal ?_)
  have hX : 0 ≤ S.sched.barH h * εsc ^ 2 / S.eta := by
    have := S.barH_pos' h; have := S.eta_pos'; positivity
  have hL9 : 0 ≤ S.L2 ^ 9 := by have := S.L2_pos; positivity
  calc (256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h * εsc ^ 2 / S.eta
      = ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9) *
          (S.sched.barH h * εsc ^ 2 / S.eta) := by ring
    _ ≤ (S.L2 ^ n * S.L2 ^ 9) * (S.sched.barH h * εsc ^ 2 / S.eta) := by gcongr
    _ = S.L2 ^ (n + 9) * S.sched.barH h * εsc ^ 2 / S.eta := by ring

end KLProgram

section KLReplica

open DirApproxSchedData ProbabilityTheory

variable {ι : Type*} [Fintype ι] {H : Type*} [MeasurableSpace H]

/-- **The KL replica term of item (ii) under `eq:schedule`** (`lem:forward-kl-score`, "a first failure of any prescribed
replica bound has probability at most `C J_cov 𝔏₂² h² ε_sc²/a_h`").  It replaces the mixed-time term of the v2 program
(`dirApprox_mixed_firstScoreFailure_le_sched`).  The weighted probability, on the retained event `𝒢` of all `J_cov (J+2) · 2`
signed queries, that some replica `Ŝ_{KL,i}` differs from its exact-score counterpart `S_{KL,i}` (same query points and cache)
by more than `ϑ/𝔏₂`, is at most `J_cov (288 C_dom'(1+B_δ) 𝔏₂²/(c_a ϑ²)) h̄ ε_sc²/η`, `C_dom' = C_n e^{1+c/(2L)+tr/2}`.
Hypotheses (`KLScoreHyp`, none derived here): the nominal-law domination of the exact-score counterparts `barX j` of the
quadrature points, the likelihood shifts, traces and displacement margin before the fresh draw, and the score error
`L²` bound at each of the query times.  Only `h ≤ h̄` is used for the arithmetic. -/
theorem dirApproxV3KL_replica_firstFailure_le_sched (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h)
    (hupper : 3 * h ≤ Real.log 2) (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (s L c Cn traceBudget Bδ ε ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget)
    (hB : 0 ≤ Bδ) (hϑ : 0 < ϑ)
    (z cache : H → EuclideanSpace ℝ ι) (barX : Fin (S.J + 2) → H → EuclideanSpace ℝ ι)
    (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior field μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget Bδ ε S.J
      z cache barX) :
    ((μ.prod (Tests.klArrayLaw (ι := ι) S.J S.J)).restrict
        (Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J z cache barX))
      {p | ∃ i, ϑ / S.L2 <
        |Tests.klReplicaErrorAt prior field s (Real.exp (3 * h)) (S.prec h) S.J S.J z cache i p|} ≤
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * ε ^ 2 / S.eta) := by
  have ha := S.prec_pos h
  have hvp : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  refine (Tests.klFirstFailure_retained_le μ prior field s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget Bδ ε
    S.J S.J hvp ha hL hc0 hCn hT hB z cache barX hz hc hb hyp ϑ S.L2 hϑ S.L2_pos).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hCm : 0 ≤ Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2) := mul_nonneg hCn (Real.exp_pos _).le
  have := S.dirApproxV3KL_replica_arith (C := Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) (Bδ := Bδ)
    (ε := ε) hh hupper hCm hB hϑ
  calc (S.J : ℝ) * (8 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (Real.exp (3 * h) - 1) ^ 2 * ε ^ 2 * S.L2 ^ 2 / (S.prec h * ϑ ^ 2))
      ≤ (S.J : ℝ) * ((288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2))) * S.sched.barH h * ε ^ 2 / S.eta) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **Both parts of item (ii) on the product space** `H × (arrays of the KL statistic)` (law `μ ⊗ klArrayLaw`): the
histories that reach some evaluation and fail its prescribed bound `θ_e`, or lie in the retained event `𝒢` and have a replica
error above `ϑ/𝔏₂`, have measure at most the sum of the two bounds. -/
theorem dirApproxV3KL_firstFailure_le_sched (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h)
    (hupper : 3 * h ≤ Real.log 2) (k : DirApproxV3KLThresholds)
    (hk0 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.cache)
    (hk1 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.probe)
    (hk2 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.node)
    (hk3 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ k.validation)
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hf : Measurable (Function.uncurry field))
    (u : DirApproxV3KLSlot (schedParams S h) → ℝ)
    (retained : DirApproxV3KLEval (schedParams S h) → Set (H × (Fin S.J → Fin (S.J + 2) → EuclideanSpace ℝ ι)))
    (query : DirApproxV3KLEval (schedParams S h) → H × (Fin S.J → Fin (S.J + 2) → EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι)
    (hq : ∀ e, Measurable (query e)) (umax εsc : ℝ) (hass : ScoreErrorAssumption prior field umax εsc)
    (hu : ∀ e, dirApproxV3KLEvalTime (schedParams S h).a u e ≤ umax) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdom : ∀ e, Oracle.restrictedQueryLaw (μ.prod (Tests.klArrayLaw (ι := ι) S.J S.J)) (retained e) (query e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior (dirApproxV3KLEvalTime (schedParams S h).a u e))
    (s L c Cn traceBudget Bδ ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget)
    (hB : 0 ≤ Bδ) (hϑ : 0 < ϑ)
    (z cache : H → EuclideanSpace ℝ ι) (barX : Fin (S.J + 2) → H → EuclideanSpace ℝ ι)
    (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior field μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget Bδ εsc S.J
      z cache barX) :
    (μ.prod (Tests.klArrayLaw (ι := ι) S.J S.J))
      ((⋃ e, retained e ∩ {ω | dirApproxV3KLEvalThreshold (schedParams S h) k e <
          ‖Tests.meanHistoryScoreError prior field (dirApproxV3KLEvalTime (schedParams S h).a u e)
            (query e ω)‖}) ∪
        ({p | ∃ i, ϑ / S.L2 <
            |Tests.klReplicaErrorAt prior field s (Real.exp (3 * h)) (S.prec h) S.J S.J z cache i p|} ∩
          Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J z cache barX)) ≤
      ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta) := by
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · exact dirApproxV3KL_firstScoreFailure_le_sched S k hk0 hk1 hk2 hk3 prior field hf u _ retained query hq umax
      εsc hass hu hCd hdom
  · exact (Measure.le_restrict_apply _ _).trans
      (dirApproxV3KL_replica_firstFailure_le_sched S hh hupper μ prior field s L c Cn traceBudget Bδ εsc ϑ hL hc0
        hCn hT hB hϑ z cache barX hz hc hb hyp)

/-- **Item (ii) in the manuscript's form** `𝔏₂^C h̄ ε_sc²/η`: if
`256 C₀⁴ C_dom/(c_cov² c_a) + 576 C₀ C_dom'(1+B_δ)/(c_a ϑ²) ≤ 𝔏₂ⁿ` (the absolute constants), the two bounds of
`dirApproxV3KL_firstFailure_le_sched` add up to at most `𝔏₂^{n+9} h̄ ε_sc²/η` (`J_cov ≤ 2C₀𝔏₁ ≤ 2C₀𝔏₂`). -/
theorem dirApproxV3KL_sum_le_pow (S : DirApproxSchedData) {h : ℝ} {Cd Cn c L traceBudget Bδ ϑ εsc : ℝ} {n : ℕ}
    (hCd : 0 ≤ Cd) (hCn : 0 ≤ Cn) (hB : 0 ≤ Bδ) (hϑ : 0 < ϑ)
    (hn : 256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca) +
      576 * S.c.C0 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) / (S.c.ca * ϑ ^ 2) ≤
        S.L2 ^ n) :
    ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta) ≤
      ENNReal.ofReal (S.L2 ^ (n + 9) * S.sched.barH h * εsc ^ 2 / S.eta) := by
  have hL2 := S.L2_pos
  have hη := S.eta_pos'
  have hbh := S.barH_pos' h
  have hca := S.c.ca_pos
  have hcc := S.X.cCov_pos
  have hC0 := S.c.one_le_C0
  have hX : 0 ≤ S.sched.barH h * εsc ^ 2 / S.eta := by positivity
  have hCm : 0 ≤ Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2) := mul_nonneg hCn (Real.exp_pos _).le
  set K1 := 256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca) with hK1
  set K2 := 576 * S.c.C0 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) /
    (S.c.ca * ϑ ^ 2) with hK2
  have hK1n : 0 ≤ K1 := by positivity
  have hK2n : 0 ≤ K2 := by positivity
  have hJ : (S.J : ℝ) ≤ 2 * S.c.C0 * S.L2 := by
    have := S.J_le'
    have := S.L1_le_L2
    nlinarith
  have hL9 : S.L2 ^ 3 ≤ S.L2 ^ 9 := pow_le_pow_right₀ (by linarith [S.L2_ge_one]) (by norm_num)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hkl : ((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
      (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) ≤ K2 * S.L2 ^ 3 := by
    have e : K2 * S.L2 ^ 3 = (576 * S.c.C0 * S.L2) * ((Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) *
        (1 + Bδ) * (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2))) := by
      rw [hK2]; field_simp
    have e2 : (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2))) = 288 * ((Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) *
        (1 + Bδ) * (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2))) := by ring
    rw [e, e2]
    have hq : 0 ≤ (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)) := by positivity
    nlinarith
  calc K1 * S.L2 ^ 9 * S.sched.barH h * εsc ^ 2 / S.eta +
        ((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
          (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta
      = (K1 * S.L2 ^ 9) * (S.sched.barH h * εsc ^ 2 / S.eta) +
        ((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
          (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * (S.sched.barH h * εsc ^ 2 / S.eta) := by ring
    _ ≤ (K1 * S.L2 ^ 9) * (S.sched.barH h * εsc ^ 2 / S.eta) +
        (K2 * S.L2 ^ 9) * (S.sched.barH h * εsc ^ 2 / S.eta) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hX)
        exact hkl.trans (mul_le_mul_of_nonneg_left hL9 hK2n)
    _ = (K1 + K2) * S.L2 ^ 9 * (S.sched.barH h * εsc ^ 2 / S.eta) := by ring
    _ ≤ S.L2 ^ n * S.L2 ^ 9 * (S.sched.barH h * εsc ^ 2 / S.eta) := by gcongr
    _ = S.L2 ^ (n + 9) * S.sched.barH h * εsc ^ 2 / S.eta := by ring

end KLReplica

end SqrtDiffusion.Algorithm.DirectApprox
