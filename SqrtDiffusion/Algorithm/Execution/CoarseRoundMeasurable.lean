import SqrtDiffusion.Algorithm.Execution.CoarseDataMeasurable
import SqrtDiffusion.Algorithm.Execution.ShortCircuitMeasurable

/-! # Joint measurability of literal nodal calls and actually reached auxiliary tests -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram MeasureTheory
universe u v
variable {ι : Type u} [Fintype ι] {α : Type v} [MeasurableSpace α]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar δ L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (hscore : Measurable (Function.uncurry score))
variable {z m : α → EuclideanSpace ℝ ι} {previous : α → CoarseStored J ι}
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable previous)

include hscore hz hm hp in
theorem measurable_coarseRoundValues :
    Measurable (fun a => coarseRoundValues hJ s h (z a) (m a) score (previous a)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have he := measurable_coarseStoredEval hJ s h (coarseNode hJ s h i j) hz hm hp
  exact ((Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk he)).sub
    (hm.const_smul (Real.exp (coarseNode hJ s h i j - s)))

include hscore hz hm hp in
theorem measurable_coarseRoundEvents :
    Measurable (fun a => coarseRoundEvents hJ s h (z a) (m a) score (previous a)) := by
  apply measurable_scoreTrace_rows (show 0 < J by omega)
  intro i j
  exact measurable_scoreEvent_mk score hscore (fun _ => coarseNode hJ s h i j)
    (fun a => coarseStoredEval hJ s h (z a) (m a) (previous a) (coarseNode hJ s h i j))
    measurable_const (measurable_coarseStoredEval hJ s h _ hz hm hp)

include hscore hz hm hp in
theorem measurable_coarseRound_run :
    Measurable (fun a => run score (coarseRoundProgram hJ s h (z a) (m a) (previous a))) := by
  simp only [run_coarseRoundProgram]
  exact (measurable_coarseRoundValues hJ s h score hscore hz hm hp).prodMk
    (measurable_coarseRoundEvents hJ s h score hscore hz hm hp)

omit [Fintype ι] in
theorem measurable_coarseAuxAccept : Measurable (coarseAuxAccept (J := J) (ι := ι) L) := by
  change Measurable (fun r : CoarseAuxRecord J ι => if r.2.2.2.momentStatistic ≤ L then true else false)
  exact measurable_const.ite (measurableSet_le
    (measurable_momentStatistic.comp measurable_snd.snd.snd) measurable_const) measurable_const

include hscore hz hm in
theorem measurable_coarseAuxTest_run {values : α → CoarseArray J ι} (hv : Measurable values)
    (k : Posterior.HullIndex J) {gs : α → Fin J → E} (hg : Measurable gs) :
    Measurable (fun a => run score (coarseAuxTestProgram hJ s h Cstar (z a) (m a) δ (values a) k (gs a))) := by
  have hx := measurable_coarseAuxPoint hJ s h Cstar hz hm hv k
  have hr := measurable_moment_run score hscore (fun _ : α => s + 3 * h)
    (fun _ : α => Real.exp (3 * h)) (fun _ : α => δ)
    (fun a => coarseAuxPoint hJ s h Cstar (z a) (m a) (values a) k) m J gs
    measurable_const measurable_const measurable_const hx hm hg
  simp only [coarseAuxTestProgram, run_map]
  exact (measurable_const.prodMk (hx.prodMk (hg.prodMk hr.fst))).prodMk hr.snd

include hscore hz hm in
theorem measurable_coarseAuxBlock_run {values : α → CoarseArray J ι} (hv : Measurable values)
    {gs : α → Posterior.HullIndex J → Fin J → E} (hg : Measurable gs) :
    Measurable (fun a => run score (coarseAuxBlockProgram hJ s h Cstar (z a) (m a) δ L (values a) (gs a))) := by
  apply measurable_run_untilReject score _ (measurable_coarseAuxAccept L)
  intro i
  exact measurable_coarseAuxTest_run hJ s h Cstar δ score hscore hz hm hv _
    ((measurable_pi_apply _).comp hg)

end SqrtDiffusion.Algorithm.Execution
