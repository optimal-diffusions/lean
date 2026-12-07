import SqrtDiffusion.Algorithm.Execution.CoarseEulerCount

/-! # Direct-source first coarse score-row image and genuine moment bounds -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (p : Parameters.ExactSchedule c data)
variable {H : Type*} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (μ : Measure H) (s h Cstar : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → Posterior.HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (A : Set H)

abbrev exactCoarseEulerKeptLaw :=
  coarseEulerKeptLaw prior p.common.two_le_J s h Cstar (1/p.common.L2^2) (p.tolerance h)
    p.common.L2⁻¹ (16*p.common.d1) z g0 g1 gs A μ
abbrev exactCoarseEulerRetained :=
  coarseEulerRetained prior p.common.two_le_J s h Cstar (1/p.common.L2^2) (p.tolerance h)
    p.common.L2⁻¹ (16*p.common.d1) z g0 g1 gs A

variable (hc : Parameters.FullReservationCalibration c) (hprior : MemLp id 2 prior)
variable (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs)
variable (hA : MeasurableSet A) (hlo : p.hF < h) (hhi : h ≤ p.hC)
variable (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
include hc hprior hz h0 h1 hg hA hlo hhi hdom

theorem exactCoarseEuler_image_le (i j : Fin p.common.J) :
    (exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A).map
      (fun r => (coarseFirstRawEvent i j r).1.point) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (coarseNode p.common.two_le_J s h i j) := by
  have hh := p.hF_pos.trans hlo
  have hb := coarseEuler_record_image_le prior p.common.two_le_J s h Cstar
    (1/p.common.L2^2) (p.tolerance h) p.common.L2⁻¹ (16*p.common.d1) z g0 g1 gs A μ
    hprior hz h0 h1 hg hA hh (one_div_pos.mpr (pow_pos p.common.L2_pos 2))
    (p.prefix_precision_le_tolerance hlo hhi) hdom i j
  have ht := coarseNode_time p.common.two_le_J s h hh i j
  have hs := Predictor.directCoarseStartup_pos p.common.J hh
  have hbudget := coarseEuler_source_budget_le_one p hc (by linarith [ht.1] : 0 ≤ coarseNode p.common.two_le_J s h i j-s)
    (by linarith [ht.2] : coarseNode p.common.two_le_J s h i j-s ≤ h) hlo hhi
  refine hb.trans ?_
  apply Measure.le_iff.mpr
  intro B _
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hbudget)) bot_le

variable (hu : s+3*h ≤ p.common.uMax)
variable (hd : Channel.intrinsicDimension data.d data.delta prior.support ≤ data.dstar)
include hu hd

theorem exactCoarseEuler_moment_le (i j : Fin p.common.J) :
    exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A
      {r | NominalScoreBad prior (16*p.common.d1) (coarseFirstRawEvent i j r)} ≤
      min (μ (exactCoarseEulerRetained p prior s h Cstar z g0 g1 gs A))
        (ENNReal.ofReal (Real.exp (1-p.common.L1))) := by
  rw [coarseEuler_bad_measure_eq_fixed prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
    (p.tolerance h) p.common.L2⁻¹ (16*p.common.d1) z g0 g1 gs A μ hz h0 h1 hg hA]
  have hh := p.hF_pos.trans hlo
  have ht := (coarseNode_time p.common.two_le_J s h hh i j).2
  have hb := nominalMoment_history_source_measure_le prior
    (exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A)
    (fun r => (coarseFirstRawEvent i j r).1.point) (measurable_coarseFirstPoint i j) data.delta_pos
    (nominalMoment_common_time p.common (by linarith : coarseNode p.common.two_le_J s h i j ≤ p.common.uMax))
    (by simpa only [Fintype.card_fin] using hd) p.common.L1_pos.le (Real.exp_pos 1).le
    (exactCoarseEuler_image_le p prior μ s h Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom i j)
  rw [coarseEuler_kept_mass prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
    (p.tolerance h) p.common.L2⁻¹ (16*p.common.d1) z g0 g1 gs A μ hz h0 h1 hg hA] at hb
  simpa only [exactCoarseEulerKeptLaw, exactCoarseEulerRetained, Parameters.Common.d1,
    (show p.common.problem = data from rfl), ← Real.exp_add, sub_eq_add_neg] using hb

theorem exactCoarseEuler_moment_real_le [IsFiniteMeasure μ] (i j : Fin p.common.J) :
    (exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A).real
      {r | NominalScoreBad prior (16*p.common.d1) (coarseFirstRawEvent i j r)} ≤
      min (μ.real (exactCoarseEulerRetained p prior s h Cstar z g0 g1 gs A))
        (Real.exp (1-p.common.L1)) := by
  have hb := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    (exactCoarseEuler_moment_le p prior μ s h Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd i j)
  simpa only [Measure.real, ENNReal.toReal_min (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hb

theorem exactCoarseEuler_indicator_le (i j : Fin p.common.J) :
    (∫⁻ r, {r | NominalScoreBad prior (16*p.common.d1) (coarseFirstRawEvent i j r)}.indicator
      (fun _ => (1 : ℝ≥0∞)) r ∂exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A) ≤
      min (μ (exactCoarseEulerRetained p prior s h Cstar z g0 g1 gs A))
        (ENNReal.ofReal (Real.exp (1-p.common.L1))) := by
  rw [coarseEuler_bad_lintegral prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
    (p.tolerance h) p.common.L2⁻¹ (16*p.common.d1) z g0 g1 gs A μ]
  exact exactCoarseEuler_moment_le p prior μ s h Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd i j

theorem exactCoarseEuler_indicator_real_le [IsFiniteMeasure μ] (i j : Fin p.common.J) :
    (∫ r, {r | NominalScoreBad prior (16*p.common.d1) (coarseFirstRawEvent i j r)}.indicator
      (fun _ => (1 : ℝ)) r ∂exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A) ≤
      min (μ.real (exactCoarseEulerRetained p prior s h Cstar z g0 g1 gs A)) (Real.exp (1-p.common.L1)) := by
  rw [coarseEuler_bad_integral prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
    (p.tolerance h) p.common.L2⁻¹ (16*p.common.d1) z g0 g1 gs A μ]
  exact exactCoarseEuler_moment_real_le p prior μ s h Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd i j

end SqrtDiffusion.Algorithm.Execution
