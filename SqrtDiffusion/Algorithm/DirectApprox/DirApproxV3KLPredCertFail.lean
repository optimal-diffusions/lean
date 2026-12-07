import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertSet

/-!
# `prop:predictor-certificate` (ii) for approximate scores, restricted to the good starting points

`docs/implementation/T5-v3-predcert.md`.  `dirKLAsm_firstScoreFailure` (`DirApproxV3KLAsmFail`) bounds the first prescribed score exception on the retention event with the pre-draw
hypotheses `Tests.KLScoreHyp` of `lem:forward-kl-score` for the whole restricted measure of starting points.  These hypotheses hold only on the good starting points
(`dirKLPredStart`), and the median score error of the forward KL statistic only matters at histories retained at the last Euler slot, which start at good points.

* `dirKL_scoreFailure_subset_last`: `dirKL_scoreFailure_subset` with the median piece intersected with the histories retained at the last Euler slot;
* `dirKLAsm_firstScoreFailure_A`: the weighted bound of (ii) under `KLScoreHyp` for `μ.restrict A` and `Retained(eulerCov last) ⊆ {z ∈ A}`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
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
theorem dirKL_scoreFailure_subset_last (ha : 0 < P.a) (RetAll : Set Ω) :
    ((⋃ σ, dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ ∩ dirKLAsmLoc prior P hJ s h score k kl σ ∩
        dirKLAsmAnc prior P hJ hNv s h score k kn kv σ ∩
        (dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ)ᶜ) ∩ RetAll) ⊆
      (⋃ e : DirApproxV3KLEval P, dirKLAsmRetainedE prior P hJ hNv s h score k kn kv Ec kl RetAll e ∩
        {q | dirApproxV3KLEvalThreshold P (dirKLAsmThresholds P k kn kv Ec) e <
          ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
            (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e)
            (dirKLAsmEvalQuery P hJ hNv s h score e q)‖}) ∪
      (dirKLMedianFail (P := P) prior s h score kl.η ∩ RetAll ∩
        dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov (Fin.last P.J))) := by
  rintro q ⟨hq, hret⟩
  obtain ⟨σ, ⟨⟨⟨hr, hl⟩, hanc⟩, hs⟩⟩ := mem_iUnion.mp hq
  have hmem : ∀ e : DirApproxV3KLEval P, e.1 = σ → q ∈ dirKLAsmRetainedE prior P hJ hNv s h score k kn kv Ec kl RetAll e := by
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
theorem dirKLAsm_firstScoreFailure_A (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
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
        (dirKLAsmRetainedE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll e)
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
            dirKLAsmLoc prior (schedParams S h) hJ s h score k kl σ ∩
            dirKLAsmAnc prior (schedParams S h) hJ hNv s h score k kn kv σ ∩
            (dirKLAsmScore prior (schedParams S h) hJ hNv s h score k kn kv Ec kl σ)ᶜ) ∩ RetAll) ≤
      ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta) := by
  have ha := S.prec_pos h
  refine (measure_mono (dirKL_scoreFailure_subset_last prior (schedParams S h) hJ hNv s h score k kn kv Ec kl ha
    RetAll)).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact dirApproxV3KL_firstScoreFailure_le_sched S (dirKLAsmThresholds (schedParams S h) k kn kv Ec) hEc
      (by simp only [dirKLAsmThresholds, hkc]; exact le_rfl)
      (by simp only [dirKLAsmThresholds, hknc]; exact le_rfl)
      (by simp only [dirKLAsmThresholds, hkvc]; exact le_rfl) prior (Oracle.normalizedField score)
      (Oracle.measurable_normalizedField hscore) (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h)
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
      (dirKLAsmRetainedE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll)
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

end SqrtDiffusion.Algorithm.DirectApprox
