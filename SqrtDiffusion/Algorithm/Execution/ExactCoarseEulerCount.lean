import SqrtDiffusion.Algorithm.Execution.ExactCoarseEulerMoment

/-! # Source first coarse-row expected counts and the observed-entry union -/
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
variable (hc : Parameters.FullReservationCalibration c) (hprior : MemLp id 2 prior)
variable (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs)
variable (hA : MeasurableSet A) (hlo : p.hF < h) (hhi : h ≤ p.hC)
variable (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
variable (hu : s+3*h ≤ p.common.uMax)
variable (hd : Channel.intrinsicDimension data.d data.delta prior.support ≤ data.dstar)
include hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd

theorem exactCoarseEuler_countExpectation_le :
    (∫⁻ r, (coarseFirstRowBadCount prior (16*p.common.d1) r : ℝ≥0∞)
      ∂exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A) ≤
      ((p.common.J^2 : ℕ) : ℝ≥0∞) *
        min (μ (exactCoarseEulerRetained p prior s h Cstar z g0 g1 gs A))
          (ENNReal.ofReal (Real.exp (1-p.common.L1))) := by
  rw [coarseEuler_countExpectation_eq_sum prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
    (p.tolerance h) p.common.L2⁻¹ (16*p.common.d1) z g0 g1 gs A μ hz h0 h1 hg hA]
  calc
    _ ≤ ∑ _i : Fin p.common.J, ∑ _j : Fin p.common.J,
        min (μ (exactCoarseEulerRetained p prior s h Cstar z g0 g1 gs A))
          (ENNReal.ofReal (Real.exp (1-p.common.L1))) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        exactCoarseEuler_moment_le p prior μ s h Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd i j))
    _ = _ := by simp [pow_two, mul_assoc]

theorem exactCoarseEuler_rowProbability_le :
    exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A
      {r | 0 < coarseFirstRowBadCount prior (16*p.common.d1) r} ≤
      min (μ (exactCoarseEulerRetained p prior s h Cstar z g0 g1 gs A))
        (((p.common.J^2 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (1-p.common.L1))) := by
  refine le_min ?_ ?_
  · have hb := measure_mono (μ := exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A)
      (Set.subset_univ {r | 0 < coarseFirstRowBadCount prior (16*p.common.d1) r})
    rw [coarseEuler_kept_mass prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
      (p.tolerance h) p.common.L2⁻¹ (16*p.common.d1) z g0 g1 gs A μ hz h0 h1 hg hA] at hb
    exact hb
  · exact (natCount_measure_pos_le_lintegral _ _ (measurable_coarseFirstRowBadCount prior _)).trans
      ((exactCoarseEuler_countExpectation_le p prior μ s h Cstar z g0 g1 gs A
        hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) bot_le))

theorem exactCoarseEuler_countIntegral_le [IsFiniteMeasure μ] :
    (∫ r, (coarseFirstRowBadCount prior (16*p.common.d1) r : ℝ)
      ∂exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A) ≤
      ((p.common.J^2 : ℕ) : ℝ)*min (μ.real (exactCoarseEulerRetained p prior s h Cstar z g0 g1 gs A))
        (Real.exp (1-p.common.L1)) := by
  rw [natCount_integral_eq_toReal _ _ (measurable_coarseFirstRowBadCount prior _)]
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)))
    (exactCoarseEuler_countExpectation_le p prior μ s h Cstar z g0 g1 gs A
      hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd)
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_min (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hb

theorem exactCoarseEuler_observedRow_event_le :
    exactCoarseEulerKeptLaw p prior μ s h Cstar z g0 g1 gs A
      {r | ∃ e ∈ coarseFirstRow r, NominalScoreBad prior (16*p.common.d1) e} ≤
      min (μ (exactCoarseEulerRetained p prior s h Cstar z g0 g1 gs A))
        (((p.common.J^2 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (1-p.common.L1))) := by
  simpa only [coarseFirstRowBadCount_pos_iff] using
    exactCoarseEuler_rowProbability_le p prior μ s h Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd

end SqrtDiffusion.Algorithm.Execution
