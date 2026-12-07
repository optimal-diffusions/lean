import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireNode
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropFailure
import SqrtDiffusion.Parameters.DirApproxFailArith

/-!
# Weighted first prescribed-score failure, coarse step: the score evaluations, times and thresholds

Manuscript: `predictor_approximate_scores.tex`, proof of `prop:predictor-certificate` (ii) and
`eq:prescribed-score-error`; the score error assumption `eq:score-assumption-normalized`.  Plan:
`docs/implementation/T5-first-failure.md`.

A coarse local step has the slots `DirApproxSlot P` (`DirApproxProgSlots.lean`); a slot may read several
score evaluations.  `DirApproxEval P` names every evaluation that carries a prescribed score error bound:

* `startCov`, `eulerCov`, `auxCov k p`: the anchor query (index `0`, time `u - log b`) and the `2 J_cov` probe
  query points (indices `1, …, 2 J_cov`, time `u + log b`), `b = queryScale a`;
* `node k i j`, `validation i j`: the anchor query (index `0`) and the query point `x^est` (index `1`, time
  `u + log b`) of a coarse estimate;
* `mixed`: no evaluation here.  The four evaluations of the mixed-time test are controlled through the statistic
  (`lem:mixed-time-score`) and are handled separately (`DirApproxFailMain.lean`).

The cardinality is `dirApproxCoarseEvalCount` (`Parameters/DirApproxFailArith.lean`), an upper bound for the
number of evaluations of a step (shared endpoints of the Picard nodes are never read).

`ScoreErrorAssumption prior field umax εsc` is `eq:score-assumption-normalized`, `E_{q_u} |m̂_u - m_u|² ≤ ε_sc²`
for `u ≤ u_max`, as an inequality between lower integrals (so integrability is part of it).

The thresholds are those of the stage constants: the anchor evaluations of the second moment tests use `δ₀`
(`DirPropConsts.δ0`) and the probes `b · c_cov √a L` (the prescribed bound on the rescaled returned estimates,
`Tests.covarianceReturnedErrorBounds`); the nodes and validation nodes use `δ₀`, `δ₁` of `DirWireNodeConsts`
(`DirWireNodeScore`).
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters

/-- The number of score evaluations carrying a prescribed score error bound that a slot reads. -/
def dirApproxEvalCount (P : DirApproxParams) : DirApproxSlot P → ℕ
  | .startCov => 1 + 2 * P.Jcov
  | .eulerCov => 1 + 2 * P.Jcov
  | .mixed => 0
  | .node _ _ _ => 2
  | .auxCov _ _ => 1 + 2 * P.Jcov
  | .validation _ _ => 2

/-- The score evaluations of the direct coarse step (index `0` of a slot is its anchor query). -/
abbrev DirApproxEval (P : DirApproxParams) : Type := Σ σ : DirApproxSlot P, Fin (dirApproxEvalCount P σ)

/-- The slots of a coarse step as a sum of simple types. -/
def dirApproxSlotEquiv (P : DirApproxParams) :
    DirApproxSlot P ≃ (Fin 3 ⊕ ((Fin P.K × Fin P.J × Fin P.J) ⊕
      ((Fin P.K × Posterior.HullIndex P.J) ⊕ (Fin P.J × Fin (P.Nval + 1))))) where
  toFun σ := match σ with
    | .startCov => Sum.inl 0
    | .eulerCov => Sum.inl 1
    | .mixed => Sum.inl 2
    | .node k i j => Sum.inr (Sum.inl (k, i, j))
    | .auxCov k p => Sum.inr (Sum.inr (Sum.inl (k, p)))
    | .validation i j => Sum.inr (Sum.inr (Sum.inr (i, j)))
  invFun x := match x with
    | Sum.inl 0 => .startCov
    | Sum.inl 1 => .eulerCov
    | Sum.inl 2 => .mixed
    | Sum.inr (Sum.inl (k, i, j)) => .node k i j
    | Sum.inr (Sum.inr (Sum.inl (k, p))) => .auxCov k p
    | Sum.inr (Sum.inr (Sum.inr (i, j))) => .validation i j
  left_inv σ := by cases σ <;> rfl
  right_inv x := by
    rcases x with ⟨n⟩ | ⟨⟨k, i, j⟩ | ⟨⟨k, p⟩ | ⟨i, j⟩⟩⟩
    · fin_cases n <;> rfl
    · rfl
    · rfl
    · rfl

/-- **The number of evaluations.** `Fintype.card (DirApproxEval P) = dirApproxCoarseEvalCount J J_cov K N_val`. -/
theorem dirApproxEval_card (P : DirApproxParams) :
    Fintype.card (DirApproxEval P) = dirApproxCoarseEvalCount P.J P.Jcov P.K P.Nval := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_equiv (dirApproxSlotEquiv P) (fun σ => dirApproxEvalCount P σ)
    (fun x => Sum.elim (fun n : Fin 3 => if n = 2 then 0 else 1 + 2 * P.Jcov)
      (Sum.elim (fun _ : Fin P.K × Fin P.J × Fin P.J => 2)
        (Sum.elim (fun _ : Fin P.K × Posterior.HullIndex P.J => 1 + 2 * P.Jcov)
          (fun _ : Fin P.J × Fin (P.Nval + 1) => 2))) x)
    (fun σ => by cases σ <;> simp [dirApproxEvalCount, dirApproxSlotEquiv])]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Sum.elim_inl, Sum.elim_inr,
    dirApproxCoarseEvalCount]
  simp
  ring

/-- The time `u` of a slot: the nominal point of the starting test is at `s`, those of the Euler and auxiliary tests
at the look-ahead time `s + 3h`, a Picard node at its Lobatto node and a validation node at its validation
node.  (The anchor query of an evaluation is made at `u - log b`, the query point `x^est` at `u + log b`.) -/
def dirApproxSlotTime (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) :
    DirApproxSlot P → ℝ
  | .startCov => s
  | .eulerCov => s + 3 * h
  | .mixed => s
  | .node _ i j => coarseNode hJ s h i j
  | .auxCov _ _ => s + 3 * h
  | .validation i j => dirApproxValNode hNv s h i j

/-- The time at which the score evaluation `e` is made: index `0` is the anchor query at `u - log b`, the others
the query points `x^est` at `u + log b`, with `b = queryScale a`. -/
def dirApproxEvalTime {P : DirApproxParams} (a : ℝ) (u : DirApproxSlot P → ℝ) (e : DirApproxEval P) : ℝ :=
  if e.2.val = 0 then u e.1 - Real.log (Oracle.queryScale a) else u e.1 + Real.log (Oracle.queryScale a)

/-- The prescribed score error threshold of an evaluation (the bound on `‖m̂_t(x^q) - m_t(x^q)‖` that the stage
conditions `DirPropMomScore`, `DirWireNodeScore` impose): `δ₀` at an anchor query, `b · c_cov √a L` at a probe of
a second moment test (the returned estimate is `b⁻¹ m̂`, `covarianceReturnedErrorBounds`), and `δ₀`, `δ₁` at the
anchor query and the query point of a node (`kn`) or validation node (`kv`). -/
def dirApproxEvalThreshold (P : DirApproxParams) (k : DirPropConsts) (kn kv : DirWireNodeConsts)
    (e : DirApproxEval P) : ℝ :=
  match e.1 with
  | .startCov => if e.2.val = 0 then k.δ0 else Oracle.queryScale P.a * (k.cCov * Real.sqrt P.a * P.L)
  | .eulerCov => if e.2.val = 0 then k.δ0 else Oracle.queryScale P.a * (k.cCov * Real.sqrt P.a * P.L)
  | .mixed => 1
  | .node _ _ _ => if e.2.val = 0 then kn.δ0 else kn.δ1
  | .auxCov _ _ => if e.2.val = 0 then k.δ0 else Oracle.queryScale P.a * (k.cCov * Real.sqrt P.a * P.L)
  | .validation _ _ => if e.2.val = 0 then kv.δ0 else kv.δ1

theorem one_le_queryScale {a : ℝ} (ha : 0 ≤ a) : 1 ≤ Oracle.queryScale a := by
  unfold Oracle.queryScale
  rw [Real.one_le_sqrt]
  linarith

/-- Every threshold is at least `θ_min` as soon as the stage constants are (the manuscript's single bound
`c_cov √a_h L_h`, up to the factor `1/2` of `δ₀`). -/
theorem dirApproxEvalThreshold_ge (P : DirApproxParams) (k : DirPropConsts) (kn kv : DirWireNodeConsts)
    {θmin : ℝ} (hθ : 0 < θmin) (ha : 0 ≤ P.a)
    (hk0 : θmin ≤ k.δ0) (hkp : θmin ≤ k.cCov * Real.sqrt P.a * P.L)
    (hn0 : θmin ≤ kn.δ0) (hn1 : θmin ≤ kn.δ1) (hv0 : θmin ≤ kv.δ0) (hv1 : θmin ≤ kv.δ1)
    (e : DirApproxEval P) : θmin ≤ dirApproxEvalThreshold P k kn kv e := by
  have hb := one_le_queryScale ha
  have hprobe : θmin ≤ Oracle.queryScale P.a * (k.cCov * Real.sqrt P.a * P.L) := by
    have h0 : 0 ≤ k.cCov * Real.sqrt P.a * P.L := hθ.le.trans hkp
    nlinarith
  obtain ⟨σ, i⟩ := e
  cases σ with
  | mixed => exact absurd i.2 (by simp [dirApproxEvalCount])
  | startCov => simp only [dirApproxEvalThreshold]; split_ifs <;> assumption
  | eulerCov => simp only [dirApproxEvalThreshold]; split_ifs <;> assumption
  | auxCov _ _ => simp only [dirApproxEvalThreshold]; split_ifs <;> assumption
  | node _ _ _ => simp only [dirApproxEvalThreshold]; split_ifs <;> assumption
  | validation _ _ => simp only [dirApproxEvalThreshold]; split_ifs <;> assumption

/-- The returned estimate error at a probe is `b⁻¹` times the score error at its query point, so the prescribed
returned-estimate bound `c_cov √a L` of `Tests.covarianceReturnedErrorBounds` is the score error bound
`b · c_cov √a L` (the threshold of `dirApproxEvalThreshold` at a probe). -/
theorem covarianceProbeEstimate_error_norm {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u a : ℝ)
    (ha : 0 < a) (x anchor g : EuclideanSpace ℝ ι) :
    ‖Tests.covarianceProbeEstimate field u a x anchor g -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor g‖ =
      (Oracle.queryScale a)⁻¹ * ‖Tests.meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a))
        (Oracle.estimateQuery a x anchor g)‖ := by
  have hb := Oracle.queryScale_pos ha
  unfold Tests.covarianceProbeEstimate Tests.meanHistoryScoreError
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb)]

/-- **No score error failure at the probes implies the returned-estimate bounds of the second moment test.** -/
theorem covarianceReturnedErrorBounds_of_scoreError {ι : Type*} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u a cCov L : ℝ) (ha : 0 < a)
    (x anchor : EuclideanSpace ℝ ι) (J : ℕ) (gs : Fin J → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (h : ∀ i, ‖Tests.meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a))
        (Oracle.estimateQuery a x anchor (gs i).1)‖ ≤ Oracle.queryScale a * (cCov * Real.sqrt a * L) ∧
      ‖Tests.meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a))
        (Oracle.estimateQuery a x anchor (gs i).2)‖ ≤ Oracle.queryScale a * (cCov * Real.sqrt a * L)) :
    Tests.covarianceReturnedErrorBounds prior field u a cCov L x anchor J gs := by
  have hb := Oracle.queryScale_pos ha
  intro i
  have key : ∀ g, ‖Tests.meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a))
      (Oracle.estimateQuery a x anchor g)‖ ≤ Oracle.queryScale a * (cCov * Real.sqrt a * L) →
      ‖Tests.covarianceProbeEstimate field u a x anchor g -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor g‖ ≤
        cCov * Real.sqrt a * L := by
    intro g hg
    rw [covarianceProbeEstimate_error_norm prior field u a ha]
    calc (Oracle.queryScale a)⁻¹ * _ ≤ (Oracle.queryScale a)⁻¹ * (Oracle.queryScale a * (cCov * Real.sqrt a * L)) :=
          mul_le_mul_of_nonneg_left hg (inv_nonneg.2 hb.le)
      _ = cCov * Real.sqrt a * L := by field_simp
  exact ⟨key _ (h i).1, key _ (h i).2⟩

/-- **The score error assumption** `eq:score-assumption-normalized`: `E_{q_u} |m̂_u - m_u|² ≤ ε_sc²` for every
`u ≤ u_max`, for the (normalized) approximate posterior mean `field u = m̂_u`.  As an inequality between lower
integrals, so that integrability is part of the assumption. -/
def ScoreErrorAssumption {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (umax εsc : ℝ) : Prop :=
  ∀ t : ℝ, t ≤ umax →
    (∫⁻ y, ENNReal.ofReal (‖Tests.meanHistoryScoreError prior field t y‖ ^ 2) ∂Channel.outputLaw prior t) ≤
      ENNReal.ofReal (εsc ^ 2)

/-- The assumption in the integrable form used by the fine-step history theorems. -/
theorem ScoreErrorAssumption.integral_le {ι : Type*} [Fintype ι] {prior : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure prior] {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : Measurable (Function.uncurry field)) {umax εsc : ℝ}
    (h : ScoreErrorAssumption prior field umax εsc) {t : ℝ} (ht : t ≤ umax) :
    Integrable (fun y => ‖Tests.meanHistoryScoreError prior field t y‖ ^ 2) (Channel.outputLaw prior t) ∧
      (∫ y, ‖Tests.meanHistoryScoreError prior field t y‖ ^ 2 ∂Channel.outputLaw prior t) ≤ εsc ^ 2 := by
  have hm : Measurable (fun y => ‖Tests.meanHistoryScoreError prior field t y‖ ^ 2) :=
    ((Tests.measurable_meanHistoryScoreError prior field hf t).norm).pow_const 2
  have hle := h t ht
  have hint : Integrable (fun y => ‖Tests.meanHistoryScoreError prior field t y‖ ^ 2)
      (Channel.outputLaw prior t) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg εsc)).1 hle

end SqrtDiffusion.Algorithm.DirectApprox
