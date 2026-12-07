import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExcMargin

/-!
# `prop:first-exception` for the approximate-score coarse step: the probability of the first exception

`docs/implementation/T5-v3-firstexc.md`.  For every finite restricted measure `μ ≤ q_s` of starting points (a weight `w ∈ [0,1]` against `q_s` is the case `μ = q_s.withDensity w`),

`(μ ⊗ ν)(dirKLMsException) ≤ e^{-𝔏₁}                                   (the starting posterior moment bound)`
`  + 𝔏₂⁹ h̄ ε_sc²/η-terms (dirKLPredScoreBound)                          (the prescribed score error bounds)`
`  + dirKLMsRandBound                                                    (randomization: density comparison, false decisions, false rejections)`.

* `dirKLGood_scoreFailure_subset_last`, `dirKLGood_firstScoreFailure_A`: `dirKLPred` versions of `dirKL_scoreFailure_subset_last`, `dirKLAsm_firstScoreFailure_A` for the
  localization without the forward KL part at the last Euler slot (`dirKLGoodLoc`, `dirKLGoodRetE`), with the A-split of the median piece (the pre-draw hypotheses of
  `lem:forward-kl-score` are used only for `μ.restrict A`, `A = dirKLPredStart`);
* `dirKLMs_scoreException_le`: `(μ ⊗ ν)(dirKLMsScoreException ∩ dirKLPredRetAll) ≤ dirKLPredScoreBound`;
* `dirKLMsRandBound`, `dirKLMs_exception_le`: the total.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

section Program

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- **The first score failure lies in the failures of the prescribed bounds of the evaluations and the median score error.**  At a retained
history (reached, no earlier exception) with the localization and the anchor accuracy of the slot and the retention `RetAll`, a violated
score condition at a slot is a violated prescribed bound of one of its evaluations (cache `E_c`, probes `c_cov√a L`, node and validation
estimates), or, at the last Euler slot, the median score error of the forward KL statistic. -/
theorem dirKLGood_scoreFailure_subset_last (ha : 0 < P.a) (RetAll : Set Ω) :
    ((⋃ σ, dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ ∩ dirKLGoodLoc prior P hJ s h score k kl σ ∩
        dirKLAsmAnc prior P hJ hNv s h score k kn kv σ ∩
        (dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ)ᶜ) ∩ RetAll) ⊆
      (⋃ e : DirApproxV3KLEval P, dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e ∩
        {q | dirApproxV3KLEvalThreshold P (dirKLAsmThresholds P k kn kv Ec) e <
          ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
            (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e)
            (dirKLAsmEvalQuery P hJ hNv s h score e q)‖}) ∪
      (dirKLMedianFail (P := P) prior s h score kl.η ∩ RetAll ∩
        dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov (Fin.last P.J))) := by
  rintro q ⟨hq, hret⟩
  obtain ⟨σ, ⟨⟨⟨hr, hl⟩, hanc⟩, hs⟩⟩ := mem_iUnion.mp hq
  have hmem : ∀ e : DirApproxV3KLEval P, e.1 = σ → q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e := by
    intro e he
    subst he
    exact ⟨⟨⟨hr, hl⟩, hanc⟩, hret⟩
  have hb := Oracle.queryScale_pos ha
  cases σ with
  | cache =>
    left
    refine mem_iUnion.mpr ⟨⟨.cache, ⟨0, by simp [dirApproxV3KLEvalCount]⟩⟩, hmem _ rfl, ?_⟩
    have hs' : Ec < ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ := not_le.1 hs
    simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery, Tests.meanHistoryScoreError, dirApproxV3Cache] using hs'
  | startCov =>
    left
    obtain ⟨i, hi⟩ := dirKL_probe_fail_exists prior (Oracle.normalizedField score) s P.a k.cCov P.L ha q.1
      (dirApproxV3Cache score s q.1) (q.2 .startCov) hs
    refine mem_iUnion.mpr ⟨⟨.startCov, i⟩, hmem _ rfl, ?_⟩
    simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery] using hi
  | eulerCov l =>
    by_cases hp : Tests.covarianceReturnedErrorBoundsA prior (Oracle.normalizedField score)
        (dirApproxV3KLTime P s h l.succ) P.a k.cCov P.L
        (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
        (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) P.Jcov (q.2 (.eulerCov l))
    · right
      by_cases hl : l = Fin.last P.J
      · subst hl
        refine ⟨⟨?_, hret⟩, hr⟩
        by_contra hmed
        apply hs
        refine ⟨hp, fun _ => ?_⟩
        have : |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
            (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
          Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
            (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤ kl.η := not_lt.1 hmed
        exact this
      · exact absurd ⟨hp, fun hl' => absurd hl' hl⟩ hs
    · left
      obtain ⟨i, hi⟩ := dirKL_probe_fail_exists prior (Oracle.normalizedField score)
        (dirApproxV3KLTime P s h l.succ) P.a k.cCov P.L ha _ _ (q.2 (.eulerCov l)) hp
      refine mem_iUnion.mpr ⟨⟨.eulerCov l, i⟩, hmem _ rfl, ?_⟩
      simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
        dirKLAsmEvalQuery] using hi
  | node kk i j =>
    left
    by_cases hns : i.val ≠ 0 ∧ j.val = 0
    · exact (hs (fun h' => absurd hns h')).elim
    · have hcount : 0 < dirApproxV3KLEvalCount P (.node kk i j) := by
        show 0 < (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1)
        split_ifs
        all_goals omega
      have hs' : ¬ ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
          (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
          (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node kk i j)) -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) (coarseNode hJ s h i j) P.a
          (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
          (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node kk i j))‖ ≤ kn.cCov * Real.sqrt P.a * P.L :=
        fun hle => hs (fun _ => hle)
      have := dirKL_est_fail prior (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a _ ha _ _ _ hs'
      refine mem_iUnion.mpr ⟨⟨.node kk i j, ⟨0, hcount⟩⟩, hmem _ rfl, ?_⟩
      simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
        dirKLAsmEvalQuery] using this
  | auxCov kk p =>
    left
    obtain ⟨i, hi⟩ := dirKL_probe_fail_exists prior (Oracle.normalizedField score) (s + 3 * h) P.a k.cCov P.L ha _ _
      (q.2 (.auxCov kk p)) hs
    refine mem_iUnion.mpr ⟨⟨.auxCov kk p, i⟩, hmem _ rfl, ?_⟩
    simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery] using hi
  | validation i j =>
    left
    by_cases hns : i.val ≠ 0 ∧ j.val = 0
    · exact (hs (fun h' => absurd hns h')).elim
    · have hcount : 0 < dirApproxV3KLEvalCount P (.validation i j) := by
        show 0 < (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1)
        split_ifs
        all_goals omega
      have hs' : ¬ ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (dirApproxValNode hNv s h i j) P.a
          (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
          (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j)) -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) (dirApproxValNode hNv s h i j) P.a
          (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
          (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j))‖ ≤ kv.cCov * Real.sqrt P.a * P.L :=
        fun hle => hs (fun _ => hle)
      have := dirKL_est_fail prior (Oracle.normalizedField score) (dirApproxValNode hNv s h i j) P.a _ ha _ _ _ hs'
      refine mem_iUnion.mpr ⟨⟨.validation i j, ⟨0, hcount⟩⟩, hmem _ rfl, ?_⟩
      simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
        dirKLAsmEvalQuery] using this

end Program

section Schedule

open DirApproxSchedData

variable {ι : Type u} [Fintype ι]

/-- **Item (ii) of `prop:predictor-certificate` on the good starting points.**  `dirKLAsm_firstScoreFailure` with the pre-draw hypotheses `hyp` of `lem:forward-kl-score`
for `μ.restrict A` only, where `A` is a set of starting points carrying the starting event, the covariance bound and the cache accuracy, such that every history
retained at the last Euler slot starts in `A` (`hlast`; `dirKLPredStart_of_retained`).  The retention event `RetAll` has to contain the forward KL retention only for starting
points in `A` (`hRet`). -/
theorem dirKLGood_firstScoreFailure_A (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)
    (hkc : k.cCov = S.X.cCov) (hknc : kn.cCov = S.X.cCov) (hkvc : kv.cCov = S.X.cCov)
    (hEc : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ Ec)
    (A : Set (EuclideanSpace ℝ ι))
    (hlast : ∀ q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι,
      q ∈ dirKLAsmRetained prior (schedParams S h) hJ hNv s h score k kn kv Ec kl
        (.eulerCov (Fin.last (schedParams S h).J)) → q.1 ∈ A)
    (RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι))
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e ≤ umax)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdom : ∀ e : DirApproxV3KLEval (schedParams S h),
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll e)
        (dirKLAsmEvalQuery (schedParams S h) hJ hNv s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e))
    (L c Cn traceBudget Bδ ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (hϑ : 0 < ϑ) (hη : kl.η = ϑ / S.L2)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) (μ.restrict A) s (Real.exp (3 * h)) (S.prec h) L c Cn
      traceBudget Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    (hRet : ∀ q ∈ RetAll, q.1 ∈ A → (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j) ∈
      Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
        (fun z => dirApproxV3Cache score s z) barX) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((⋃ σ, dirKLAsmRetained prior (schedParams S h) hJ hNv s h score k kn kv Ec kl σ ∩
            dirKLGoodLoc prior (schedParams S h) hJ s h score k kl σ ∩
            dirKLAsmAnc prior (schedParams S h) hJ hNv s h score k kn kv σ ∩
            (dirKLAsmScore prior (schedParams S h) hJ hNv s h score k kn kv Ec kl σ)ᶜ) ∩ RetAll) ≤
      ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta) := by
  have ha := S.prec_pos h
  refine (measure_mono (dirKLGood_scoreFailure_subset_last prior (schedParams S h) hJ hNv s h score k kn kv Ec kl ha
    RetAll)).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact dirApproxV3KL_firstScoreFailure_le_sched S (dirKLAsmThresholds (schedParams S h) k kn kv Ec) hEc
      (by simp only [dirKLAsmThresholds, hkc]; exact le_rfl)
      (by simp only [dirKLAsmThresholds, hknc]; exact le_rfl)
      (by simp only [dirKLAsmThresholds, hkvc]; exact le_rfl) prior (Oracle.normalizedField score)
      (Oracle.measurable_normalizedField hscore) (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h)
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
      (dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll)
      (dirKLAsmEvalQuery (schedParams S h) hJ hNv s h score)
      (fun e => measurable_dirKLAsmEvalQuery hJ hNv s h score hscore e) umax εsc hass hu hCd hdom
  · -- the median piece lies over the good starting points
    set X := dirKLMedianFail (P := schedParams S h) prior s h score kl.η ∩ RetAll ∩
      dirKLAsmRetained prior (schedParams S h) hJ hNv s h score k kn kv Ec kl
        (.eulerCov (Fin.last (schedParams S h).J)) with hX
    have hXA : X ⊆ {q | q.1 ∈ A} := fun q hq => hlast q hq.2
    have h1 : (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) X ≤
        ((μ.restrict A).prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) X := by
      have e1 : (μ.restrict A).prod (dirApproxV3KLSeedLaw (schedParams S h) ι) =
          (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)).restrict (A ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [e1]
      refine le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)
      intro q hq
      exact ⟨hq, hXA hq, mem_univ _⟩
    refine h1.trans ((measure_mono (t := dirKLMedianFail (P := schedParams S h) prior s h score (ϑ / S.L2) ∩
      (RetAll ∩ {q | q.1 ∈ A})) ?_).trans ?_)
    · intro q hq
      refine ⟨?_, hq.1.2, hXA hq⟩
      have := hq.1.1
      rw [hη] at this
      exact this
    · exact dirKL_medianFail_le S hh hupper (μ.restrict A) prior score s L c Cn traceBudget Bδ εsc ϑ hL hc0 hCn hT hB hϑ
        hscore barX hb hyp (RetAll ∩ {q | q.1 ∈ A}) (fun q hq => hRet q hq.1 hq.2)

end Schedule

section Bound

/-- **The randomization bound of the first exception** (`μ(univ)` times the budgets): the density comparison `dirKLPredRandBound`, the false decisions (the stage, node and validation
budgets and the median event `exp(-9 J_cov/32)`), and the false rejections (the stage budgets and the median event). -/
def dirKLMsRandBound (S : DirApproxSchedData) (h : ℝ) {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) : ℝ≥0∞ :=
  dirKLPredRandBound S h μ +
    μ univ * (∑ σ, dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ +
      dirKLNodeBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta / 90)) +
      dirKLValBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta / 90)) +
      ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) +
    μ univ * (∑ σ, dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ +
      ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32))))

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s)

include G hlo hhi hκ hκmix hprior hscore hmu

/-- **The prescribed score error bounds: the weighted first score exception on the retention event** (`prop:predictor-certificate` (ii) for `dirKLMsScoreException`).  As
`dirKLPred_firstScoreFailure`, for the localization without the forward KL part at the last Euler slot; the pre-draw hypotheses of `lem:forward-kl-score` are used for
`μ.restrict dirKLPredStart` only. -/
theorem dirKLMs_scoreException_le
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLMsScoreException S h prior score s ∩ dirKLPredRetAll S h prior score s) ≤
      dirKLPredScoreBound S h εsc := by
  have Gd := dirKLPred_guards G hlo hhi
  have hh0 : 0 ≤ h := (S.sched.hF_pos.trans_le hlo).le
  have h3 := S.three_h_le_log_two hlo hhi
  have hp2 : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hL : 0 < S.L1 := S.L1_pos
  have hmarg : ((Real.exp (3 * h) - 1) * S.Ec h / Real.sqrt (S.prec h) +
      Real.sqrt (S.prec h) * (Real.exp (3 * h) * S.Ec h + 385 * Real.sqrt (17 * S.d1))) ^ 2 ≤ 1 / S.L1 := by
    have hJ0 : 0 < S.J := S.sched.common.J_pos
    exact Gd.hmargin ⟨.eulerCov 0, ⟨0, by show 0 < 2 * S.J; omega⟩⟩ (by simp)
  have hyp := dirKLPred_klScoreHyp hlo hhi prior hprior score hscore s μ hmu Gd.Num Gd.hcfpos umax εsc hass hu hmarg
  have hdomW := dirKLPred_hdomW G hlo hhi hκ hκmix prior hprior score hscore s μ hmu (dirKLPredRetAll S h prior score s)
    (fun q hq e he => hq.2 e he)
  have hCd0 : 0 ≤ dirKLCandConst S * Real.exp 2 := Gd.hCd1.trans' zero_le_one
  exact dirKLGood_firstScoreFailure_A S hh0 h3 (schedParams_two_le_J S h) (schedParams_Nval_pos S h) μ prior score
    hscore s (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
    (klSched S h) rfl rfl rfl Gd.hEc (dirKLPredStart S h prior score s)
    (fun q hq => dirKLPredStart_of_retained rfl Gd.Num (dirKLGood_start_lt_euler (Fin.last _)) hq)
    (dirKLPredRetAll S h prior score s) umax εsc hass
    (fun e => (dirKLPred_evalTime_le hlo s e).trans hu) hCd0 hdomW S.L1 1 (Real.exp 1)
    (S.prec h * (16 * S.d1 / dirKLPredTheta))
    ((Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2) dirKLRepConst hL one_pos
    (Real.exp_pos 1).le
    (by have := S.sched.common.one_lt_d1; have := S.prec_pos h; unfold dirKLPredTheta; positivity) (sq_nonneg _)
    dirKLRepConst_pos rfl (dirKLPredBarX S h prior s)
    (fun j => Posterior.measurable_eulerMap prior hp2 s _) hyp (fun q hq hqA => hq.1 hqA)

variable (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
include hκlow

/-- **The probability of the first exception of the approximate-score coarse step** (`prop:first-exception`, the per-step ingredient).  For every finite `μ ≤ q_s`
(a starting weight `w ∈ [0,1]` against `q_s` is `μ = q_s.withDensity w`), a time `s ≤ u_max = -½ log δ` and the covering bound `dim_δ(π) ≤ d⋆`,

`(μ ⊗ ν)(dirKLMsException) ≤ e^{-𝔏₁} + dirKLPredScoreBound S h ε_sc + dirKLMsRandBound S h μ`.

The first term is the starting posterior moment bound (`dirKLGood_startLoc_failure_le`), the second the prescribed score error bounds (`dirKLMs_scoreException_le`, the explicit
`𝔏₂⁹ h̄ ε_sc²/η`-terms, `≤ K 𝔏₂⁹ h ε_sc²/η` by `dirKLPredScoreBound_le_clean`), the third the exceptional events of randomization. -/
theorem dirKLMs_exception_le
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
    (hs : s ≤ -Real.log S.data.delta / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) S.data.delta prior.support ≤ S.data.dstar) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLMsException S h prior score s) ≤
      ENNReal.ofReal (Real.exp (-S.L1)) + dirKLPredScoreBound S h εsc + dirKLMsRandBound S h μ := by
  have Gd := dirKLPred_guards G hlo hhi
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have h3 := S.three_h_le_log_two hlo hhi
  have hJ1 : 1 ≤ (schedParams S h).J := S.sched.common.J_pos
  have ha := S.prec_pos h
  have hkl := Gd.hkl
  -- the five components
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
  have hB := dirKLMs_scoreException_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu
  have hE := dirKLPred_retAll_compl_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu umax εsc hass hu
  -- the covering
  have hsub : dirKLMsException S h prior score s ⊆
      ((((dirKLMsStartFail S h prior score s ∪ (dirKLMsScoreException S h prior score s ∩ dirKLPredRetAll S h prior score s)) ∪
        dirKLMsFalseDecision S h prior score s) ∪
        (⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
          dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (S.Ec h) σ)) ∪
        dirKLKLRejFlag prior (schedParams S h) s h score (klSched S h) (1 / (8 * S.L2))) ∪
        (dirKLPredRetAll S h prior score s)ᶜ := by
    intro q hq
    rcases hq with (hq | hq) | ((hq | hq) | hq)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
    · by_cases hr : q ∈ dirKLPredRetAll S h prior score s
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, hr⟩))))
      · exact Or.inr hr
    · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
    · rcases hq with hq | hq
      · exact Or.inl (Or.inl (Or.inr hq))
      · exact Or.inl (Or.inr hq)
    · exact Or.inr hq
  have hsum : (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLMsException S h prior score s) ≤
      ENNReal.ofReal (Real.exp (-S.L1)) + dirKLPredScoreBound S h εsc +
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
    exact (measure_union_le _ _).trans (add_le_add hA hB)
  refine hsum.trans (le_of_eq ?_)
  unfold dirKLMsRandBound
  ring

end Bound

end SqrtDiffusion.Algorithm.DirectApprox
