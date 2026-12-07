import DiffusionLower.Companion.ProgramLeafMeasurability
import DiffusionLower.Companion.ProgramSequenceMeasurability
import DiffusionLower.Companion.CovarianceRecordMeasurability

/-!
# Actual covariance/test families on arbitrary raw-reply prefixes

The pair program returns its actual normalized raw values; only the later
assembly rescales them by the inverse query scale. Every returned record field,
including the complete ordered query list, is measured in its natural space.
No score field, execution law, accuracy, or test-correctness premise occurs.
The exact contract received distinct sec6_upper review and root release.
-/

noncomputable section
open MeasureTheory
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution

namespace DiffusionLower.Companion.ProgramMeasurability

open DiffusionLower.Companion.CovarianceRecords
universe u
variable {d J : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem estimateQuery {a : Ω → ℝ} {x center g : Ω → Euc d}
    (ha : Measurable a) (hx : Measurable x) (hc : Measurable center) (hg : Measurable g) :
    Measurable (fun w => Oracle.estimateQuery (a w) (x w) (center w) (g w)) :=
  (measurable_const.add ha).sqrt.inv.smul ((hx.add (ha.smul hc)).add (ha.sqrt.smul hg))

theorem probeEvaluation {time a : Ω → ℝ} {x center g : Ω → Euc d}
    (ht : Measurable time) (ha : Measurable a) (hx : Measurable x)
    (hc : Measurable center) (hg : Measurable g) :
    Measurable (fun w => approxProbeEvaluation (time w) (a w) (x w) (center w) (g w)) :=
  measurable_scoreQuery (ht.add (measurable_const.add ha).sqrt.log) (estimateQuery ha hx hc hg)

/-- Both actual normalized raw answers are retained before covariance assembly. -/
theorem probePair {time a : Ω → ℝ} {x center : Ω → Euc d} {g : Ω → Euc d × Euc d}
    (ht : Measurable time) (ha : Measurable a) (hx : Measurable x)
    (hc : Measurable center) (hg : Measurable g) :
    FamilyMeasurable (fun w => approxProbePairProgram (time w) (a w) (x w) (center w) (g w)) (0, 0) := by
  have hp := normalizedAsk (probeEvaluation ht ha hx hc hg.fst)
  have hm := (normalizedAsk (probeEvaluation ht ha hx hc hg.snd)).precomp
    (measurable_fst : Measurable (Prod.fst : Ω × Euc d → Ω))
  exact bind _ _ 0 (0, 0) hp
    (map _ (fun z : (Ω × Euc d) × Euc d => (z.1.2, z.2)) 0 (0, 0) hm
      (measurable_fst.snd.prodMk measurable_snd))

/-- The full query list, with positive then negative at every Fin index. -/
theorem covarianceQueries (J : ℕ) {time a : Ω → ℝ} {x center : Ω → Euc d}
    {gs : Ω → Fin J → Euc d × Euc d}
    (ht : Measurable time) (ha : Measurable a) (hx : Measurable x)
    (hc : Measurable center) (hg : Measurable gs) :
    Measurable (fun w => Tests.covarianceQueryEvaluations (time w) (a w) (x w) (center w) J (gs w)) := by
  induction J with
  | zero => simpa only [Tests.covarianceQueryEvaluations, List.ofFn_zero, List.flatten_nil] using measurable_const
  | succ J ih =>
    have htail : Measurable (fun w => Tests.covarianceQueryEvaluations (time w) (a w)
        (x w) (center w) J (fun i => gs w i.succ)) :=
      ih (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hg)
    have hp := probeEvaluation ht ha hx hc (((measurable_pi_apply 0).comp hg).fst)
    have hm := probeEvaluation ht ha hx hc (((measurable_pi_apply 0).comp hg).snd)
    simpa only [Tests.covarianceQueryEvaluations, List.ofFn_succ, List.flatten_cons,
      List.cons_append, List.nil_append, approxProbeEvaluation, Function.comp_apply] using
      measurable_finiteList_cons hp (measurable_finiteList_cons hm htail)

/-- The exact eight-field assembly is measurable in its data and raw arrays. -/
theorem assembleCovariance {time a : Ω → ℝ} {x center : Ω → Euc d}
    {gs raw : Ω → Fin J → Euc d × Euc d}
    (ht : Measurable time) (ha : Measurable a) (hx : Measurable x)
    (hc : Measurable center) (hg : Measurable gs) (hr : Measurable raw) :
    Measurable (fun w => approxAssembleCovariance (time w) (a w) (x w) (center w) J (gs w) (raw w)) := by
  have hb : Measurable (fun w => (Oracle.queryScale (a w))⁻¹) := (measurable_const.add ha).sqrt.inv
  have hp : Measurable (fun w i => (Oracle.queryScale (a w))⁻¹ • (raw w i).1) :=
    Measurable.of_eval fun i => hb.smul (((measurable_pi_apply i).comp hr).fst)
  have hm : Measurable (fun w i => (Oracle.queryScale (a w))⁻¹ • (raw w i).2) :=
    Measurable.of_eval fun i => hb.smul (((measurable_pi_apply i).comp hr).snd)
  have hprobe : Measurable (fun w i => (Real.sqrt (2 * a w))⁻¹ •
      ((Oracle.queryScale (a w))⁻¹ • (raw w i).1 - (Oracle.queryScale (a w))⁻¹ • (raw w i).2)) :=
    Measurable.of_eval fun i => (ha.const_mul 2).sqrt.inv.smul
      (((measurable_pi_apply i).comp hp).sub ((measurable_pi_apply i).comp hm))
  apply covariance_mk hc
    (Measurable.of_eval fun i => estimateQuery ha hx hc (((measurable_pi_apply i).comp hg).fst))
    (Measurable.of_eval fun i => estimateQuery ha hx hc (((measurable_pi_apply i).comp hg).snd)) hp hm hprobe
  · exact ((Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp hprobe).norm.pow_const 2)).const_mul (J : ℝ)⁻¹).sqrt
  · exact covarianceQueries J ht ha hx hc hg

theorem covarianceCached {time a : Ω → ℝ} {x center : Ω → Euc d}
    {gs : Ω → Fin J → Euc d × Euc d}
    (ht : Measurable time) (ha : Measurable a) (hx : Measurable x)
    (hc : Measurable center) (hg : Measurable gs) :
    FamilyMeasurable (fun w => approxCovarianceCachedProgram (time w) (a w) (x w) (center w) J (gs w))
      (zeroCovarianceRun d J) := by
  have hp := sequence J (fun i w => approxProbePairProgram (time w) (a w) (x w) (center w) (gs w i))
    (0, 0) (fun i => probePair ht ha hx hc ((measurable_pi_apply i).comp hg))
  exact map _ _ (fun _ : Fin J => (0, 0)) (zeroCovarianceRun d J) hp
    (assembleCovariance (ht.comp measurable_fst) (ha.comp measurable_fst)
      (hx.comp measurable_fst) (hc.comp measurable_fst) (hg.comp measurable_fst) measurable_snd)

theorem covarianceRecord {time a : Ω → ℝ} {x center : Ω → Euc d}
    {gs : Ω → Fin J → Euc d × Euc d}
    (ht : Measurable time) (ha : Measurable a) (hx : Measurable x)
    (hc : Measurable center) (hg : Measurable gs) :
    FamilyMeasurable (fun w => dirApproxV3CovProgram (time w) (a w) (x w) (center w) J (gs w))
      (zeroCovRecord d J) :=
  map _ _ (zeroCovarianceRun d J) (zeroCovRecord d J) (covarianceCached ht ha hx hc hg)
    (covRecord_mk (ht.comp measurable_fst) (hx.comp measurable_fst) (hc.comp measurable_fst)
      (hg.comp measurable_fst) measurable_snd)

theorem antitheticRun {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun w => Tests.covarianceRunAntithetic (r w)) := by
  unfold Tests.covarianceRunAntithetic
  apply covariance_mk <;> fun_prop

theorem covarianceAntithetic {time a : Ω → ℝ} {x center : Ω → Euc d}
    {g : Ω → Fin J → Euc d}
    (ht : Measurable time) (ha : Measurable a) (hx : Measurable x)
    (hc : Measurable center) (hg : Measurable g) :
    FamilyMeasurable (fun w => dirApproxV3KLCovProgram (time w) (a w) (x w) (center w) J (g w))
      (zeroCovRecord d J) := by
  have hpair : Measurable (fun w => dirApproxV3KLPairOf (g w)) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp hg).prodMk
      (((measurable_pi_apply i).comp hg).neg)
  exact map _ _ (zeroCovRecord d J) (zeroCovRecord d J) (covarianceRecord ht ha hx hc hpair)
    (covRecord_mk (covRecord_time measurable_snd) (covRecord_point measurable_snd)
      (covRecord_center measurable_snd) (covRecord_seeds measurable_snd)
      (antitheticRun (covRecord_run measurable_snd)))

theorem firstProbe {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun w => dirApproxFirstProbe (r w)) := by
  by_cases hJ : 0 < J
  · simpa only [dirApproxFirstProbe, dite_eq_left hJ, Function.comp_def] using
      (measurable_pi_apply (⟨0, hJ⟩ : Fin J)).comp (covariance_plusEstimates hr)
  · simpa only [dirApproxFirstProbe, dite_eq_right hJ] using (measurable_const : Measurable (fun _ : Ω => (0 : Euc d)))

theorem momentStatistic {v : Ω → ℝ} {cache : Ω → Euc d}
    {r : Ω → Tests.CovarianceRun (ι := Fin d) J}
    (hv : Measurable v) (hc : Measurable cache) (hr : Measurable r) :
    Measurable (fun w => dirApproxMomentStatistic (v w) (cache w) (r w)) :=
  (hv.inv.pow_const 2 |>.mul (covariance_statistic hr)).add
    (((hv.inv.smul (firstProbe hr)).sub hc).norm.pow_const 2)

theorem accepts {stat kappa tolerance : Ω → ℝ}
    (hs : Measurable stat) (hk : Measurable kappa) (ht : Measurable tolerance) :
    Measurable (fun w => approxAccepts (stat w) (kappa w) (tolerance w)) := by
  apply measurable_to_bool
  have he : (fun w => approxAccepts (stat w) (kappa w) (tolerance w)) ⁻¹' {true} =
      {w | stat w ≤ kappa w * tolerance w} := by
    ext w
    simp [approxAccepts]
  rw [he]
  exact measurableSet_le hs (hk.mul ht)

end DiffusionLower.Companion.ProgramMeasurability
