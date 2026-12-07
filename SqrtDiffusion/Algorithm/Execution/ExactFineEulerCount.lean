import SqrtDiffusion.Algorithm.Execution.ExactFineEulerMoment
import SqrtDiffusion.Algorithm.Execution.FineEulerCount

/-! # Source first-row expected nominal failures and their finite union

This counts only the J−1 actual first-row slots. Correlation between nodes,
coincident numerical values and all later raw rows are left unchanged. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (p : Parameters.ExactSchedule c data)
variable {H : Type*} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (μ : Measure H) (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d)) (A : Set H)
variable (hc : Parameters.FullReservationCalibration c) (hprior : MemLp id 2 prior)
variable (hz : Measurable z) (hA : MeasurableSet A) (hh : 0 < h) (hhi : h ≤ p.hF)
variable (hu : s + h ≤ p.common.uMax)
variable (hd : Channel.intrinsicDimension data.d data.delta prior.support ≤ data.dstar)
variable (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
include hc hprior hz hA hh hhi hu hd hdom

theorem exactFineEuler_countExpectation_le :
    (∫⁻ r, (fineFirstRowBadCount prior (16 * p.common.d1) r : ℝ≥0∞)
      ∂exactFineEulerKeptLaw p prior μ s h z A) ≤
      ((p.common.J - 1 : ℕ) : ℝ≥0∞) *
        min (μ (exactFineEulerRetained p prior s z A)) (ENNReal.ofReal (Real.exp (1 - p.common.L1))) := by
  have hK : p.common.J - 1 + 1 = p.common.J := Nat.sub_add_cancel (by have := p.common.two_le_J; omega)
  have he := fineEuler_countExpectation_eq_sum prior p.common.two_le_J μ s h (16 * p.common.d1)
    (p.common.J - 1) z A hz hA (16 * p.common.d1)
  rw [hK] at he
  rw [he]
  calc
    _ ≤ ∑ _j : Fin (p.common.J - 1),
        min (μ (exactFineEulerRetained p prior s z A)) (ENNReal.ofReal (Real.exp (1 - p.common.L1))) :=
      Finset.sum_le_sum (fun j _ => exactFineEuler_moment_le p prior μ s h z A hc hprior hz hA hh hhi hu hd hdom j)
    _ = _ := by simp

theorem exactFineEuler_rowProbability_le :
    exactFineEulerKeptLaw p prior μ s h z A
      {r | 0 < fineFirstRowBadCount prior (16 * p.common.d1) r} ≤
      min (μ (exactFineEulerRetained p prior s z A))
        (((p.common.J - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (1 - p.common.L1))) := by
  refine le_min ?_ ?_
  · have hb := measure_mono (μ := exactFineEulerKeptLaw p prior μ s h z A) (Set.subset_univ
      {r | 0 < fineFirstRowBadCount prior (16 * p.common.d1) r})
    rw [fineEuler_kept_mass prior p.common.two_le_J μ s h (16 * p.common.d1) p.common.J z A hz hA] at hb
    exact hb
  · exact (natCount_measure_pos_le_lintegral _ _ (measurable_fineFirstRowBadCount prior _)).trans
      ((exactFineEuler_countExpectation_le p prior μ s h z A hc hprior hz hA hh hhi hu hd hdom).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) bot_le))

theorem exactFineEuler_countIntegral_le [IsFiniteMeasure μ] :
    (∫ r, (fineFirstRowBadCount prior (16 * p.common.d1) r : ℝ)
      ∂exactFineEulerKeptLaw p prior μ s h z A) ≤
      ((p.common.J - 1 : ℕ) : ℝ) *
        min (μ.real (exactFineEulerRetained p prior s z A)) (Real.exp (1 - p.common.L1)) := by
  rw [natCount_integral_eq_toReal _ _ (measurable_fineFirstRowBadCount prior _)]
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)))
    (exactFineEuler_countExpectation_le p prior μ s h z A hc hprior hz hA hh hhi hu hd hdom)
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_min (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hb

theorem exactFineEuler_observedRow_event_le :
    exactFineEulerKeptLaw p prior μ s h z A
      {r | ∃ e ∈ fineFirstRow r, NominalScoreBad prior (16 * p.common.d1) e} ≤
      min (μ (exactFineEulerRetained p prior s z A))
        (((p.common.J - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (1 - p.common.L1))) := by
  simpa only [fineFirstRowBadCount, nominalScoreCount_pos_iff] using
    exactFineEuler_rowProbability_le p prior μ s h z A hc hprior hz hA hh hhi hu hd hdom

end SqrtDiffusion.Algorithm.Execution
