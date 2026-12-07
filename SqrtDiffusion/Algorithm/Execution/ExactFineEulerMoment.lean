import SqrtDiffusion.Algorithm.Execution.FineEulerMomentReal
import SqrtDiffusion.Algorithm.Execution.FineEulerCalibration

/-! # Direct-source genuine first-row nominal probability bounds

The source runs K=J. The proof derives its positive row count, node times and
Euler budget from the existing source definitions and legal fine width. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (p : Parameters.ExactSchedule c data)
variable {H : Type*} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (μ : Measure H) (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d)) (A : Set H)

abbrev exactFineEulerKeptLaw :=
  fineEulerKeptLaw prior p.common.two_le_J μ s h (16 * p.common.d1) p.common.J z A

abbrev exactFineEulerRetained := fineEulerRetained prior s (16 * p.common.d1) z A

theorem exactFineEuler_image_le (hc : Parameters.FullReservationCalibration c)
    (hprior : MemLp id 2 prior) (hz : Measurable z) (hA : MeasurableSet A)
    (hh : 0 < h) (hhi : h ≤ p.hF)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (p.common.J - 1)) :
    (exactFineEulerKeptLaw p prior μ s h z A).map (fun r => (fineFirstRawEvent j r).1.point) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (fineNode p.common.two_le_J s h j) := by
  have hK : p.common.J - 1 + 1 = p.common.J := Nat.sub_add_cancel (by have := p.common.two_le_J; omega)
  have hb := fineEuler_record_image_le prior p.common.two_le_J μ s h (16 * p.common.d1)
    (p.common.J - 1) z A hprior hz hA hh hdom j
  rw [hK] at hb
  have ht := fineNode_time p.common.two_le_J s h hh j
  have hbudget := fineEuler_source_budget_le_one p hc
    (sub_nonneg.mpr ht.1.le) (by linarith : fineNode p.common.two_le_J s h j - s ≤ h) hhi
  refine hb.trans ?_
  apply Measure.le_iff.mpr
  intro B _
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hbudget)) bot_le

theorem exactFineEuler_moment_le (hc : Parameters.FullReservationCalibration c)
    (hprior : MemLp id 2 prior) (hz : Measurable z) (hA : MeasurableSet A)
    (hh : 0 < h) (hhi : h ≤ p.hF) (hu : s + h ≤ p.common.uMax)
    (hd : Channel.intrinsicDimension data.d data.delta prior.support ≤ data.dstar)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (p.common.J - 1)) :
    exactFineEulerKeptLaw p prior μ s h z A
      {r | NominalScoreBad prior (16 * p.common.d1) (fineFirstRawEvent j r)} ≤
      min (μ (exactFineEulerRetained p prior s z A)) (ENNReal.ofReal (Real.exp (1 - p.common.L1))) := by
  have hK : p.common.J - 1 + 1 = p.common.J := Nat.sub_add_cancel (by have := p.common.two_le_J; omega)
  have he := fineEuler_bad_measure_eq_fixed prior p.common.two_le_J μ s h (16 * p.common.d1)
    (p.common.J - 1) z A hz hA (16 * p.common.d1) j
  rw [hK] at he
  rw [he]
  have hb := nominalMoment_history_source_measure_le prior
    (exactFineEulerKeptLaw p prior μ s h z A) (fun r => (fineFirstRawEvent j r).1.point)
    (measurable_fineFirstPoint j) data.delta_pos
    (nominalMoment_common_time p.common ((fineNode_time p.common.two_le_J s h hh j).2.trans hu))
    (by simpa only [Fintype.card_fin] using hd) p.common.L1_pos.le (Real.exp_pos 1).le
    (exactFineEuler_image_le p prior μ s h z A hc hprior hz hA hh hhi hdom j)
  rw [fineEuler_kept_mass prior p.common.two_le_J μ s h (16 * p.common.d1) p.common.J z A hz hA] at hb
  simpa only [exactFineEulerKeptLaw, exactFineEulerRetained, Parameters.Common.d1, (show p.common.problem = data from rfl),
    ← Real.exp_add, sub_eq_add_neg] using hb

theorem exactFineEuler_moment_real_le [IsFiniteMeasure μ]
    (hc : Parameters.FullReservationCalibration c)
    (hprior : MemLp id 2 prior) (hz : Measurable z) (hA : MeasurableSet A)
    (hh : 0 < h) (hhi : h ≤ p.hF) (hu : s + h ≤ p.common.uMax)
    (hd : Channel.intrinsicDimension data.d data.delta prior.support ≤ data.dstar)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (p.common.J - 1)) :
    (exactFineEulerKeptLaw p prior μ s h z A).real
      {r | NominalScoreBad prior (16 * p.common.d1) (fineFirstRawEvent j r)} ≤
      min (μ.real (exactFineEulerRetained p prior s z A)) (Real.exp (1 - p.common.L1)) := by
  have hb := exactFineEuler_moment_le p prior μ s h z A hc hprior hz hA hh hhi hu hd hdom j
  have ht := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)) hb
  simpa only [Measure.real, ENNReal.toReal_min (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using ht

theorem exactFineEuler_indicator_le (hc : Parameters.FullReservationCalibration c)
    (hprior : MemLp id 2 prior) (hz : Measurable z) (hA : MeasurableSet A)
    (hh : 0 < h) (hhi : h ≤ p.hF) (hu : s + h ≤ p.common.uMax)
    (hd : Channel.intrinsicDimension data.d data.delta prior.support ≤ data.dstar)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (p.common.J - 1)) :
    (∫⁻ r, {r | NominalScoreBad prior (16 * p.common.d1) (fineFirstRawEvent j r)}.indicator
      (fun _ => (1 : ℝ≥0∞)) r ∂exactFineEulerKeptLaw p prior μ s h z A) ≤
      min (μ (exactFineEulerRetained p prior s z A)) (ENNReal.ofReal (Real.exp (1 - p.common.L1))) := by
  rw [fineEuler_bad_lintegral prior p.common.two_le_J μ s h (16 * p.common.d1) p.common.J z A]
  exact exactFineEuler_moment_le p prior μ s h z A hc hprior hz hA hh hhi hu hd hdom j

end SqrtDiffusion.Algorithm.Execution
