import SqrtDiffusion.Algorithm.DirectApprox.DirApproxFailEvals
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgSlots
import SqrtDiffusion.Parameters.DirApproxV3KLSchedArith

/-!
# Weighted first prescribed-score failure, forward KL program: the score evaluations, times and thresholds

Manuscript (`main_upper_v3_sections`, `f52185f`): `eq:prescribed-score-error` ("every score evaluation of a coarse local
step, including the cached estimate"), the proof of `prop:predictor-certificate` (ii).  Plan:
`docs/implementation/T5-v3-kl-fail-sched.md`.

The slots of the coarse step with the forward KL stage are `DirApproxV3KLSlot P` (`DirApproxV3KLProgSlots.lean`):
`cache`, `startCov`, `eulerCov l`, `node k i j`, `auxCov k p`, `validation i j` (no mixed-time slot, no slot for the KL test).
`DirApproxV3KLEval P` names every evaluation that carries a prescribed score error bound:

* `cache`: the raw evaluation `m̂_s(z)` at time `s` (query point `z`, restricted law at most `q_s`);
* `startCov`, `eulerCov l`, `auxCov k p`: the `2 J_cov` anti-thetic probes `x^est_{i,±}` at time `u + log b` (no anchor
  query), `b = queryScale a_h`; the KL statistic reuses the arrays of `startCov` and `eulerCov`, with no evaluation of its own;
* `node k i j`, `validation i j`: one forward estimate at time `u + log b`; nothing at a shared endpoint
  (`i ≠ 0 ∧ j = 0`), exactly as in `dirApproxV3GridSlotProgram`.

The number of evaluations is `dirApproxV3KLEvalTotal` (`Parameters/DirApproxV3KLSchedArith.lean`), which is
`dirApproxV3KLCoarseAllowance`: `Fintype.card (DirApproxV3KLEval P) = dirApproxV3KLCoarseAllowance P`, with no over-count.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters

/-- The number of score evaluations carrying a prescribed score error bound that a slot of the forward KL program reads. -/
def dirApproxV3KLEvalCount (P : DirApproxParams) : DirApproxV3KLSlot P → ℕ
  | .cache => 1
  | .startCov => 2 * P.Jcov
  | .eulerCov _ => 2 * P.Jcov
  | .node _ i j => if i.val ≠ 0 ∧ j.val = 0 then 0 else 1
  | .auxCov _ _ => 2 * P.Jcov
  | .validation i j => if i.val ≠ 0 ∧ j.val = 0 then 0 else 1

/-- The score evaluations of the coarse step of the forward KL program. -/
abbrev DirApproxV3KLEval (P : DirApproxParams) : Type :=
  Σ σ : DirApproxV3KLSlot P, Fin (dirApproxV3KLEvalCount P σ)

/-- The slots of the forward KL program as a sum of simple types. -/
def dirApproxV3KLSlotEquiv (P : DirApproxParams) :
    DirApproxV3KLSlot P ≃ (Unit ⊕ Unit ⊕ Fin (P.J + 1) ⊕ (Fin P.K × Fin P.J × Fin P.J) ⊕
      (Fin P.K × Posterior.HullIndex P.J) ⊕ (Fin P.J × Fin (P.Nval + 1))) where
  toFun σ := match σ with
    | .cache => Sum.inl ()
    | .startCov => Sum.inr (Sum.inl ())
    | .eulerCov l => Sum.inr (Sum.inr (Sum.inl l))
    | .node k i j => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i, j))))
    | .auxCov k p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, p)))))
    | .validation i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))
  invFun x := match x with
    | Sum.inl () => .cache
    | Sum.inr (Sum.inl ()) => .startCov
    | Sum.inr (Sum.inr (Sum.inl l)) => .eulerCov l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i, j)))) => .node k i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, p))))) => .auxCov k p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))) => .validation i j
  left_inv σ := by cases σ <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟨⟩ | ⟨l | ⟨⟨k, i, j⟩ | ⟨⟨k, p⟩ | ⟨i, j⟩⟩⟩⟩⟩ <;> rfl

/-- The number of distinct nodes of a `J × n` grid with the shared endpoints `(i ≠ 0, j = 0)` removed: `J n' + 1`
for `J = J' + 1` and `n = n' + 1`. -/
theorem sum_sharedEndpoint_ite (J' n' : ℕ) :
    ∑ i : Fin (J' + 1), ∑ j : Fin (n' + 1), (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1 : ℕ) =
      (J' + 1) * n' + 1 := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ne_eq, not_true_eq_false, false_and, ite_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Fin.val_succ, Nat.succ_ne_zero,
    not_false_eq_true, true_and]
  have hrow : ∑ j : Fin (n' + 1), (if j.val = 0 then 0 else 1 : ℕ) = n' := by
    rw [Fin.sum_univ_succ]
    simp
  rw [hrow]
  ring

/-- **The number of evaluations.** `Fintype.card (DirApproxV3KLEval P) = dirApproxV3KLEvalTotal J J_cov K_Pic N_val`
for `J ≥ 1`. -/
theorem dirApproxV3KLEval_card_total (P : DirApproxParams) (hJ : 1 ≤ P.J) :
    Fintype.card (DirApproxV3KLEval P) = dirApproxV3KLEvalTotal P.J P.Jcov P.K P.Nval := by
  classical
  obtain ⟨J', hJ'⟩ : ∃ J', P.J = J' + 1 := ⟨P.J - 1, by omega⟩
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_equiv (dirApproxV3KLSlotEquiv P) (fun σ => dirApproxV3KLEvalCount P σ)
    (fun x => Sum.elim (fun _ : Unit => 1)
      (Sum.elim (fun _ : Unit => 2 * P.Jcov)
        (Sum.elim (fun _ : Fin (P.J + 1) => 2 * P.Jcov)
          (Sum.elim (fun x : Fin P.K × Fin P.J × Fin P.J =>
              (if x.2.1.val ≠ 0 ∧ x.2.2.val = 0 then 0 else 1 : ℕ))
            (Sum.elim (fun _ : Fin P.K × Posterior.HullIndex P.J => 2 * P.Jcov)
              (fun x : Fin P.J × Fin (P.Nval + 1) =>
                (if x.1.val ≠ 0 ∧ x.2.val = 0 then 0 else 1 : ℕ)))))) x)
    (fun σ => by cases σ <;> simp [dirApproxV3KLEvalCount, dirApproxV3KLSlotEquiv])]
  have h1 : ∑ i : Fin P.J, ∑ j : Fin P.J,
      (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1 : ℕ) = P.J * (P.J - 1) + 1 := by
    rw [hJ']
    simpa using sum_sharedEndpoint_ite J' J'
  have hnode : ∑ x : Fin P.K × Fin P.J × Fin P.J,
      (if x.2.1.val ≠ 0 ∧ x.2.2.val = 0 then 0 else 1 : ℕ) = P.K * (P.J * (P.J - 1) + 1) := by
    simp only [Fintype.sum_prod_type, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hval : ∑ x : Fin P.J × Fin (P.Nval + 1),
      (if x.1.val ≠ 0 ∧ x.2.val = 0 then 0 else 1 : ℕ) = P.J * P.Nval + 1 := by
    rw [Fintype.sum_prod_type, hJ']
    simpa using sum_sharedEndpoint_ite J' P.Nval
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hnode, hval]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool, smul_eq_mul]
  unfold dirApproxV3KLEvalTotal
  ring

/-- **The number of evaluations is the allowance of the coarse step**: no over-count, since the shared endpoints of the
Picard and validation nodes carry no evaluation. -/
theorem dirApproxV3KLEval_card (P : DirApproxParams) (hJ : 1 ≤ P.J) :
    Fintype.card (DirApproxV3KLEval P) = dirApproxV3KLCoarseAllowance P := by
  rw [dirApproxV3KLEval_card_total P hJ]
  rfl

/-- The time `u` of a slot (`s` for the cache and the starting run, `s + log v_{l+1}` for the Euler point `eulerCov l`,
`s + 3h` for an auxiliary point, the Lobatto node of a Picard node, the validation node of a validation estimate).  The
query points of a probe or estimate are made at `u + log b`; the raw cache is queried at `s` itself. -/
def dirApproxV3KLSlotTime (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) :
    DirApproxV3KLSlot P → ℝ
  | .cache => s
  | .startCov => s
  | .eulerCov l => dirApproxV3KLTime P s h l.succ
  | .node _ i j => coarseNode hJ s h i j
  | .auxCov _ _ => s + 3 * h
  | .validation i j => dirApproxValNode hNv s h i j

/-- The time at which the score evaluation `e` is made: the raw cache at `s`; every other evaluation (a probe, a node
estimate) at `u + log b` with `b = queryScale a` (`approxProbeEvaluation`). -/
def dirApproxV3KLEvalTime {P : DirApproxParams} (a : ℝ) (u : DirApproxV3KLSlot P → ℝ)
    (e : DirApproxV3KLEval P) : ℝ :=
  if e.1 = DirApproxV3KLSlot.cache then u e.1 else u e.1 + Real.log (Oracle.queryScale a)

/-- The time of the Euler point `l` is the time `u_{l+1} = s + log v_{l+1}` of the quadrature point `j = l + 1`. -/
theorem dirApproxV3KLSlotTime_eulerCov (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
    (l : Fin (P.J + 1)) :
    dirApproxV3KLSlotTime P hJ hNv s h (.eulerCov l) = s + Real.log (dirApproxV3KLScale P h l.succ) := rfl

/-- The last Euler slot is the look-ahead point `s + 3h` (`0 ≤ h`). -/
theorem dirApproxV3KLSlotTime_eulerCov_last (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    dirApproxV3KLSlotTime P hJ hNv s h (.eulerCov (Fin.last P.J)) = s + 3 * h := by
  show dirApproxV3KLTime P s h (Fin.last P.J).succ = _
  rw [dirApproxV3KLTime, show (Fin.last P.J).succ = Fin.last (P.J + 1) from rfl,
    dirApproxV3KLScale_last P h hh, Real.log_exp]

/-- The class-wise prescribed thresholds of the evaluations (the manuscript's single bound
`c_cov √a_h L_h` of `eq:prescribed-score-error` for all of them; they are kept separate so that a consumer can
use a larger bound for one class). -/
structure DirApproxV3KLThresholds where
  cache : ℝ
  probe : ℝ
  node : ℝ
  validation : ℝ

/-- One threshold `θ` for every class. -/
def DirApproxV3KLThresholds.uniform (θ : ℝ) : DirApproxV3KLThresholds := ⟨θ, θ, θ, θ⟩

/-- The prescribed score error threshold of an evaluation: the bound on `‖m̂_t(x^q) - m_t(x^q)‖`. -/
def dirApproxV3KLEvalThreshold (P : DirApproxParams) (k : DirApproxV3KLThresholds)
    (e : DirApproxV3KLEval P) : ℝ :=
  match e.1 with
  | .cache => k.cache
  | .startCov => k.probe
  | .eulerCov _ => k.probe
  | .node _ _ _ => k.node
  | .auxCov _ _ => k.probe
  | .validation _ _ => k.validation

/-- Every threshold is at least `θ_min` as soon as every class threshold is. -/
theorem dirApproxV3KLEvalThreshold_ge (P : DirApproxParams) (k : DirApproxV3KLThresholds) {θmin : ℝ}
    (h0 : θmin ≤ k.cache) (h1 : θmin ≤ k.probe) (h2 : θmin ≤ k.node) (h3 : θmin ≤ k.validation)
    (e : DirApproxV3KLEval P) : θmin ≤ dirApproxV3KLEvalThreshold P k e := by
  obtain ⟨σ, i⟩ := e
  cases σ <;> simpa [dirApproxV3KLEvalThreshold]

/-- **A probe score error at most `θ` gives a returned estimate error at most `θ`**: the returned estimate is
`b⁻¹ m̂_{u+log b}(x^est)` with `b ≥ 1`, so no extra factor appears (the v2 threshold carried `b`, because the
manuscript's bound was then on the rescaled estimate). -/
theorem probe_returnedError_le {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u a θ : ℝ)
    (ha : 0 < a) (x anchor g : EuclideanSpace ℝ ι)
    (h : ‖Tests.meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a))
        (Oracle.estimateQuery a x anchor g)‖ ≤ θ) :
    ‖Tests.covarianceProbeEstimate field u a x anchor g -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor g‖ ≤ θ := by
  rw [covarianceProbeEstimate_error_norm prior field u a ha]
  have hb := Oracle.queryScale_pos ha
  have hb1 := one_le_queryScale ha.le
  have hinv : (Oracle.queryScale a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hn := norm_nonneg (Tests.meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a))
        (Oracle.estimateQuery a x anchor g))
  calc (Oracle.queryScale a)⁻¹ * _ ≤ 1 * ‖Tests.meanHistoryScoreError prior field
        (u + Real.log (Oracle.queryScale a)) (Oracle.estimateQuery a x anchor g)‖ :=
        mul_le_mul_of_nonneg_right hinv hn
    _ ≤ θ := by simpa using h

end SqrtDiffusion.Algorithm.DirectApprox
