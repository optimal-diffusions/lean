import SqrtDiffusion.Algorithm.Execution.CoarseEulerMoment

/-! # Ordinary node probabilities, indicators and genuine-good certificates -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar eps L ell D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (A : Set H) (μ : Measure H)

theorem coarseEuler_bad_lintegral (Dplus : ℝ) (i j : Fin J) :
    (∫⁻ r, {r | NominalScoreBad prior Dplus (coarseFirstRawEvent i j r)}.indicator
      (fun _ => (1 : ℝ≥0∞)) r ∂coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ) =
      coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
        {r | NominalScoreBad prior Dplus (coarseFirstRawEvent i j r)} :=
  lintegral_indicator_one (measurableSet_coarseFirstBad prior Dplus i j)

theorem coarseEuler_bad_integral (Dplus : ℝ) (i j : Fin J) :
    (∫ r, {r | NominalScoreBad prior Dplus (coarseFirstRawEvent i j r)}.indicator
      (fun _ => (1 : ℝ)) r ∂coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ) =
      (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ).real
        {r | NominalScoreBad prior Dplus (coarseFirstRawEvent i j r)} :=
  integral_indicator_one (measurableSet_coarseFirstBad prior Dplus i j)

theorem coarseEuler_node_certificate (Dplus : ℝ) (i j : Fin J) :
    MeasurableSet {r : CoarseEulerRecord H J ι | NominalScoreBad prior Dplus (coarseFirstRawEvent i j r)} ∧
      ∀ r : CoarseEulerRecord H J ι, ¬NominalScoreBad prior Dplus (coarseFirstRawEvent i j r) →
        Posterior.PosteriorExpMoment prior (coarseFirstRawEvent i j r).1.time
          (coarseFirstRawEvent i j r).1.point (1/32) Dplus :=
  ⟨measurableSet_coarseFirstBad prior Dplus i j, fun r hr =>
    nominalScore_good_certificate prior Dplus (coarseFirstRawEvent i j r) hr⟩

variable [IsFiniteMeasure μ]
variable (hprior : MemLp id 2 prior) (hz : Measurable z) (h0 : Measurable g0)
variable (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A)
variable (hh : 0 < h) (heps : 0 < eps) (hepsL : eps ≤ L)
variable (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
include hprior hz h0 h1 hg hA hh heps hepsL hdom

theorem coarseEuler_record_moment_real_le (i j : Fin J) {delta0 : ℝ} (hdelta : 0 < delta0)
    (htime : coarseNode hJ s h i j ≤ -Real.log delta0/2) (p : ℝ) :
    (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ).real
      {r | NominalScoreBad prior (16*Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support+p)
        (coarseFirstRawEvent i j r)} ≤
      min (μ.real (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A))
        (Real.exp (coarseEulerBudget (coarseNode hJ s h i j-s) D L-p)) := by
  have hb := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    (coarseEuler_record_moment_le prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
      hprior hz h0 h1 hg hA hh heps hepsL hdom i j hdelta htime p)
  simpa only [Measure.real, ENNReal.toReal_min (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hb

theorem coarseEuler_record_source_moment_real_le (i j : Fin J) {delta0 dstar p : ℝ}
    (hdelta : 0 < delta0) (htime : coarseNode hJ s h i j ≤ -Real.log delta0/2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support ≤ dstar) (hp : 0 ≤ p) :
    (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ).real
      {r | NominalScoreBad prior (16*(dstar+p)) (coarseFirstRawEvent i j r)} ≤
      min (μ.real (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A))
        (Real.exp (coarseEulerBudget (coarseNode hJ s h i j-s) D L-p)) := by
  have hb := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    (coarseEuler_record_source_moment_le prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
      hprior hz h0 h1 hg hA hh heps hepsL hdom i j hdelta htime hd hp)
  simpa only [Measure.real, ENNReal.toReal_min (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hb

end SqrtDiffusion.Algorithm.Execution
