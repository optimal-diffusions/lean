import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLitDef
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExcClean

/-!
# The literal predictor exception: the probability bound (slice E, part 1)

`docs/upper/full-coverage-20261020/LITERAL-EVENT-SIGNATURES.md`, Slice E.  Manuscript: `top_down_proof.tex`, lines 1060-1100
(`prop:certificate`(ii)).

For every finite measure `μ ≤ q_s` of starting points (the restriction to the good starting points is applied *before* the Gaussian arrays are drawn; no independence of
adaptive intervals and no normalization of `μ` is used)

`(μ ⊗ ν)(dirKLLitException) ≤ e^{-𝔏₁} + dirKLLitScoreBound S h ε_sc + dirKLMsRandBound S h μ`,

the right-hand side of the bound of the old event `dirKLMsException` (`dirKLMs_exception_le`) with the replica term of the median replaced by the per-replica term of the
literal event (`c_rep = dirKLRepConst`).  The pieces:

* `dirKLLit_firstFailure_le`: the first raw failure of the retained family at the uniform threshold `θ = c_cov √a_h L_h` (the cache included), from `dirKLLit_firstFailure_le_of_dom`
  with the domination `dirKLPred_hdomW`;
* `dirKLLit_replica_le`: the individual replica failure, retained at the last Euler slot, from `prefixKLArrayFailure_source_seed_retained_le` for `μ.restrict dirKLPredStart`;
* `dirKLLit_exception_le_rep`, `dirKLLit_exception_le`: the assembly with the covering `dirKLLit_subset_union` and the reused randomization pieces;
* `dirKLLitScoreBound_le_clean`: `dirKLLitScoreBound S h ε_sc ≤ K 𝔏₂⁹ h ε_sc²/η` with the same absolute constant `K = dirKLPredScoreConst S` as the old bound.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

/-- **The prescribed score error bounds of the literal event with replica tolerance `c_rep/𝔏₂`**: the first term is the first raw failure at the uniform threshold
`c_cov √a_h L_h` (`C_dom = C_cand e²`), the second the individual forward KL replicas (`576 e³ J 𝔏₂²/(c_a c_rep²) · h̄ ε_sc²/η`). -/
def dirKLLitScoreBoundRep (S : DirApproxSchedData) (h εsc c_rep : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 *
    S.sched.barH h * εsc ^ 2 / S.eta) +
  ENNReal.ofReal ((576 * Real.exp 3 * (S.J : ℝ) * S.L2 ^ 2 / (S.c.ca * c_rep ^ 2)) * S.sched.barH h * εsc ^ 2 / S.eta)

/-- **The bound of (ii) for the literal event** (`c_rep = dirKLRepConst`, decision D1). -/
def dirKLLitScoreBound (S : DirApproxSchedData) (h εsc : ℝ) : ℝ≥0∞ :=
  dirKLLitScoreBoundRep S h εsc dirKLRepConst

theorem dirKLLitScoreBound_eq (S : DirApproxSchedData) (h εsc : ℝ) :
    dirKLLitScoreBound S h εsc = dirKLLitScoreBoundRep S h εsc dirKLRepConst := rfl

/-- Restriction of the starting measure to a set `A` of starting points that carries the event, applied before the seeds are drawn. -/
theorem prod_le_restrict_prod_of_subset {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] [SFinite μ] {A : Set α} (hA : MeasurableSet A) {X Y : Set (α × β)}
    (hX : X ⊆ Y ∩ {q | q.1 ∈ A}) :
    (μ.prod ν) X ≤ ((μ.restrict A).prod ν) Y := by
  have e1 : (μ.restrict A).prod ν = (μ.prod ν).restrict (A ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e1]
  refine le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)
  intro q hq
  exact ⟨(hX hq).1, (hX hq).2, mem_univ _⟩

section Bound

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s)

include G hlo hhi hκ hκmix hprior hscore hmu

/-- **The first raw failure of the retained family at the uniform threshold** (`dirKLLit_firstFailure_le_of_dom` with `RetAll = dirKLPredRetAll` and the domination
`dirKLPred_hdomW`): the weighted mass is at most the first term of `dirKLLitScoreBound`. -/
theorem dirKLLit_firstFailure_le
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (⋃ e : DirApproxV3KLEval (schedParams S h),
          dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
            (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
            (klSched S h) (dirKLPredRetAll S h prior score s) e ∩
          {q | dirApproxV3KLEvalThreshold (schedParams S h)
              (DirApproxV3KLThresholds.uniform (S.X.cCov * Real.sqrt (S.prec h) * S.tol h)) e <
            ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
              (dirApproxV3KLEvalTime (schedParams S h).a
                (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
              (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖}) ≤
      ENNReal.ofReal ((256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 *
        S.sched.barH h * εsc ^ 2 / S.eta) := by
  have Gd := dirKLPred_guards G hlo hhi
  have hdomW := dirKLPred_hdomW G hlo hhi hκ hκmix prior hprior score hscore s μ hmu (dirKLPredRetAll S h prior score s)
    (fun q hq e he => hq.2 e he)
  have hCd0 : 0 ≤ dirKLCandConst S * Real.exp 2 := Gd.hCd1.trans' zero_le_one
  exact dirKLLit_firstFailure_le_of_dom prior score s hscore (dirKLPredRetAll S h prior score s)
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) umax εsc hass
    (fun e => (dirKLPred_evalTime_le hlo s e).trans hu) hCd0 hdomW

variable (c_rep : ℝ) (hrep : 0 < c_rep) (hc : c_rep ≤ dirKLRepConst)
include hrep hc

/-- **The individual replica failure, retained at the last Euler slot**: the weighted mass of `dirKLLitReplicaAddr ∩ dirKLAsmRetained (.eulerCov last) ∩ dirKLPredRetAll`
is at most the second term of `dirKLLitScoreBoundRep`.  The retention at the last Euler slot places the starting point in `dirKLPredStart`; the restriction of `μ` to it
is applied before the arrays are drawn (`prefixKLArrayFailure_source_seed_retained_le`). -/
theorem dirKLLit_replica_le
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLLitReplicaAddr S h prior score s c_rep ∩
          dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
            (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
            (klSched S h) (.eulerCov (Fin.last (schedParams S h).J)) ∩ dirKLPredRetAll S h prior score s) ≤
      ENNReal.ofReal ((576 * Real.exp 3 * (S.J : ℝ) * S.L2 ^ 2 / (S.c.ca * c_rep ^ 2)) * S.sched.barH h * εsc ^ 2 /
        S.eta) := by
  have Gd := dirKLPred_guards G hlo hhi
  have hA : MeasurableSet (dirKLPredStart S h prior score s) := measurableSet_dirKLPredStart S h prior score s hscore
  have hb := prefixKLArrayFailure_source_seed_retained_le G hlo hhi prior hprior score hscore s μ hmu umax εsc c_rep hrep hass hu
  refine le_trans (prod_le_restrict_prod_of_subset μ (dirApproxV3KLSeedLaw (schedParams S h) ι) hA
    (Y := {q | prefixKLArrayFailure prior (schedParams S h) s h q.1 (c_rep / S.L2)
        (ScoreProgram.run score (dirApproxV3KLPrefixProgram (schedParams S h) s h q.1 (dirApproxV3KLToSeeds q.2))).1} ∩
      dirKLPredRetKL S h prior score s) ?_) hb
  rintro q ⟨⟨hrp, hret⟩, hall⟩
  refine ⟨⟨?_, hall.1⟩, ?_⟩
  · rw [← dirKLLitReplicaFail_eq_addr] at hrp
    exact hrp
  · exact dirKLPredStart_of_retained rfl Gd.Num (dirKLGood_start_lt_euler (Fin.last _)) hret

omit hrep hc
variable (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
include hκlow hrep hc

/-- **The probability of the literal first exception of the approximate-score coarse step** (`prop:certificate`(ii), replica tolerance `c_rep/𝔏₂`).  For every finite
`μ ≤ q_s` (no normalization, no independence of adaptive intervals; the restriction to the good starting points is applied before the Gaussian arrays are drawn), a time
`s ≤ u_max = -½ log δ` and the covering bound `dim_δ(π) ≤ d⋆`,

`(μ ⊗ ν)(dirKLLitException) ≤ e^{-𝔏₁} + dirKLLitScoreBoundRep S h ε_sc c_rep + dirKLMsRandBound S h μ`. -/
theorem dirKLLit_exception_le_rep
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
    (hs : s ≤ -Real.log S.data.delta / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) S.data.delta prior.support ≤ S.data.dstar) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLLitException S h prior score s c_rep) ≤
      ENNReal.ofReal (Real.exp (-S.L1)) + dirKLLitScoreBoundRep S h εsc c_rep + dirKLMsRandBound S h μ := by
  have Gd := dirKLPred_guards G hlo hhi
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have h3 := S.three_h_le_log_two hlo hhi
  have hJ1 : 1 ≤ (schedParams S h).J := S.sched.common.J_pos
  have ha := S.prec_pos h
  have hkl := Gd.hkl
  have hA := dirKLGood_startLoc_failure_le prior (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta)
    (klSched S h) μ hmu (δ := S.data.delta) (dstar := S.data.dstar) (p := S.L1) S.data.delta_pos hs hd S.L1_pos.le rfl rfl
  have hC := dirKLGood_deliv_le prior (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
    (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h) (klSched S h)
    Gd.hGs Gd.hGf Gd.hGn Gd.hGv hscore hh.le h3 hkl.hκ hkl.hK0 hkl.h3κ hJ1 ha hkl.hc0 hkl.hD hkl.hrate hkl.hK0' hkl.hL
    hkl.hLD hkl.hδ hkl.hB μ
  have hD1 := dirKL_union_rej_le (prior := prior) (hJ := schedParams_two_le_J S h) (s := s) (h := h) (score := score)
    (Ec := S.Ec h) (k := kSide S dirKLPredTheta) Gd.hGs Gd.hGf hscore hh.le h3 μ
  have hD2 := dirKL_klRej_measure_le (prior := prior) (s := s) (h := h) (score := score) (kl := klSched S h)
    (c0' := 1 / (8 * S.L2)) hscore hh.le h3 hkl.hκ hkl.hK0 hkl.h3κ hJ1 ha hkl.hc0 hkl.hD hkl.hrate hkl.hK0' hkl.hL hkl.hLD
    hkl.hδ hkl.hB (hmargin_sched_rej hlo hhi G) μ
  have hFF := dirKLLit_firstFailure_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu
  have hRep := dirKLLit_replica_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu c_rep hrep hc umax εsc hass hu
  have hE := dirKLPred_retAll_compl_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu
  have hU := dirKLLit_subset_union G hlo hhi prior score s hc (dirKLPredRetAll S h prior score s)
  -- the covering
  let FF : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
    ⋃ e : DirApproxV3KLEval (schedParams S h),
      dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) (dirKLPredRetAll S h prior score s) e ∩
      {q | dirApproxV3KLEvalThreshold (schedParams S h)
          (DirApproxV3KLThresholds.uniform (S.X.cCov * Real.sqrt (S.prec h) * S.tol h)) e <
        ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖}
  let T7 : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
    dirKLLitReplicaAddr S h prior score s c_rep ∩
      dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) (.eulerCov (Fin.last (schedParams S h).J)) ∩ dirKLPredRetAll S h prior score s
  let T3 : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
    ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (S.Ec h) σ
  let T4 : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
    dirKLKLRejFlag prior (schedParams S h) s h score (klSched S h) (1 / (8 * S.L2))
  have hsub : dirKLLitException S h prior score s c_rep ⊆
      (((((dirKLMsStartFail S h prior score s ∪ FF) ∪ T7) ∪ dirKLMsFalseDecision S h prior score s) ∪ T3) ∪ T4) ∪
        (dirKLPredRetAll S h prior score s)ᶜ := by
    intro q hq
    have key : q ∈ dirKLLitAddrFail S h prior score s (S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ∪
        dirKLLitReplicaAddr S h prior score s c_rep →
        q ∈ (((((dirKLMsStartFail S h prior score s ∪ FF) ∪ T7) ∪ dirKLMsFalseDecision S h prior score s) ∪ T3) ∪ T4) ∪
          (dirKLPredRetAll S h prior score s)ᶜ := by
      intro hq'
      rcases hU hq' with (((hu1 | hu1) | hu1) | hu1) | hu1
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hu1)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hu1)))
      · exact Or.inr hu1
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hu1)))))
      · by_cases hr : q ∈ dirKLPredRetAll S h prior score s
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hu1, hr⟩))))
        · exact Or.inr hr
    rw [dirKLLitException_eq_addr] at hq
    rcases hq with ((hq | hq) | hq) | hq
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq)))))
    · rcases hq with (hq | hq) | hq
      · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
      · rcases hq with hq | hq
        · exact Or.inl (Or.inl (Or.inr hq))
        · exact Or.inl (Or.inr hq)
      · exact Or.inr hq
    · exact key (Or.inl hq)
    · exact key (Or.inr hq)
  have hsum : (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLLitException S h prior score s c_rep) ≤
      ENNReal.ofReal (Real.exp (-S.L1)) + (ENNReal.ofReal ((256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) /
          (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal ((576 * Real.exp 3 * (S.J : ℝ) * S.L2 ^ 2 / (S.c.ca * c_rep ^ 2)) * S.sched.barH h * εsc ^ 2 /
          S.eta)) +
        μ univ * (∑ σ, dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ +
          dirKLNodeBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta / 90)) +
          dirKLValBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta / 90)) +
          ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) +
        μ univ * ∑ σ, dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ +
        μ univ * ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32))) +
        dirKLPredRandBound S h μ := by
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans (add_le_add ?_ hE)
    refine (measure_union_le _ _).trans (add_le_add ?_ hD2)
    refine (measure_union_le _ _).trans (add_le_add ?_ hD1)
    refine (measure_union_le _ _).trans (add_le_add ?_ hC)
    refine (measure_union_le _ _).trans ?_
    rw [← add_assoc]
    exact add_le_add ((measure_union_le _ _).trans (add_le_add hA hFF)) hRep
  refine hsum.trans (le_of_eq ?_)
  unfold dirKLMsRandBound dirKLLitScoreBoundRep
  ring

omit hκlow hrep hc

end Bound

section Specialized

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1) (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s)

include G hlo hhi hκ hκmix hκlow hprior hscore hmu

/-- **The probability of the literal first exception** (`prop:certificate`(ii), `c_rep = dirKLRepConst`): for every finite `μ ≤ q_s`, `s ≤ u_max = -½ log δ` and `dim_δ(π) ≤ d⋆`,

`(μ ⊗ ν)(dirKLLitException) ≤ e^{-𝔏₁} + dirKLLitScoreBound S h ε_sc + dirKLMsRandBound S h μ`.

The pre-draw restriction of `μ` to the good starting points is applied before the Gaussian arrays are drawn; no independence and no normalization is assumed. -/
theorem dirKLLit_exception_le
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
    (hs : s ≤ -Real.log S.data.delta / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) S.data.delta prior.support ≤ S.data.dstar) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLLitException S h prior score s dirKLRepConst) ≤
      ENNReal.ofReal (Real.exp (-S.L1)) + dirKLLitScoreBound S h εsc + dirKLMsRandBound S h μ :=
  dirKLLit_exception_le_rep G hlo hhi hκ hκmix prior hprior score hscore s μ hmu dirKLRepConst
    dirKLRepConst_pos le_rfl hκlow umax εsc hass hu hs hd

omit hκ hκmix hκlow hprior hscore hmu

/-- **`dirKLLitScoreBound` in the manuscript's form `𝔏₂^C h ε_sc²/η`**: at every coarse step size, `dirKLLitScoreBound S h ε_sc ≤ K 𝔏₂⁹ h ε_sc²/η` with the absolute constant
`K = dirKLPredScoreConst S` of `dirKLPredScoreBound_le_clean` (the replica term `576 e³ J 𝔏₂²/(c_a c_rep²) ≤ 1152 e³ C₀/(c_a c_rep²) · 𝔏₂⁹` by `J ≤ 2 C₀ 𝔏₁`, `𝔏₁ ≤ 𝔏₂`). -/
theorem dirKLLitScoreBound_le_clean (εsc : ℝ) :
    dirKLLitScoreBound S h εsc ≤
      ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) := by
  have hη := S.eta_pos'
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hL2 := S.L2_pos
  have hL1 := S.L1_pos
  have hrc := dirKLRepConst_pos
  have hca := S.c.ca_pos
  have hcc := S.X.cCov_pos
  have hC0 := S.c.one_le_C0
  have hCd : 0 ≤ dirKLCandConst S * Real.exp 2 := by
    have := (Real.exp_pos (1 + 624 * interpolationRemainderConstant 2 * (S.c.C0 + 1) ^ 4))
    unfold dirKLCandConst; positivity
  have hX : 0 ≤ h * εsc ^ 2 / S.eta := by positivity
  have hbar := barH_eq_of_hF_le hlo
  unfold dirKLLitScoreBound dirKLLitScoreBoundRep
  rw [hbar]
  have hK1 : 0 ≤ 256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca) := by positivity
  have hrepnn : 0 ≤ 576 * Real.exp 3 * (S.J : ℝ) * S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2) := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hJ := S.J_le'
  have hL12 := S.L1_le_L2
  have hrep : 576 * Real.exp 3 * (S.J : ℝ) * S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2) ≤
      1152 * Real.exp 3 * S.c.C0 / (S.c.ca * dirKLRepConst ^ 2) * S.L2 ^ 9 := by
    have hrc := dirKLRepConst_pos
    have hexp := (Real.exp_pos 3).le
    calc 576 * Real.exp 3 * (S.J : ℝ) * S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2)
        ≤ 576 * Real.exp 3 * (2 * S.c.C0 * S.L1) * S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2) := by gcongr
      _ = 1152 * Real.exp 3 * S.c.C0 / (S.c.ca * dirKLRepConst ^ 2) * (S.L1 * S.L2 ^ 2) := by field_simp; ring
      _ ≤ 1152 * Real.exp 3 * S.c.C0 / (S.c.ca * dirKLRepConst ^ 2) * S.L2 ^ 9 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h9 : S.L2 ^ 3 ≤ S.L2 ^ 9 := pow_le_pow_right₀ (by linarith [S.L1_ge, hL12]) (by norm_num)
          calc S.L1 * S.L2 ^ 2 ≤ S.L2 * S.L2 ^ 2 := by gcongr
            _ = S.L2 ^ 3 := by ring
            _ ≤ S.L2 ^ 9 := h9
  unfold dirKLPredScoreConst
  calc 256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca) * S.L2 ^ 9 * h * εsc ^ 2 / S.eta +
        576 * Real.exp 3 * (S.J : ℝ) * S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2) * h * εsc ^ 2 / S.eta
      = (256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca) * S.L2 ^ 9) *
          (h * εsc ^ 2 / S.eta) +
        (576 * Real.exp 3 * (S.J : ℝ) * S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2)) * (h * εsc ^ 2 / S.eta) := by ring
    _ ≤ (256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca) * S.L2 ^ 9) *
          (h * εsc ^ 2 / S.eta) +
        (1152 * Real.exp 3 * S.c.C0 / (S.c.ca * dirKLRepConst ^ 2) * S.L2 ^ 9) * (h * εsc ^ 2 / S.eta) := by gcongr
    _ = _ := by ring

end Specialized

end SqrtDiffusion.Algorithm.DirectApprox
