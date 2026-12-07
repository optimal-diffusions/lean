import SqrtDiffusion.Algorithm.Execution.CoarseEulerTransport

/-! # Genuine stored-time moment events under the retained full coarse law -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar eps L ell D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (A : Set H) (μ : Measure H)

theorem measurableSet_coarseFirstBad (Dplus : ℝ) (i j : Fin J) :
    MeasurableSet {r : CoarseEulerRecord H J ι | NominalScoreBad prior Dplus (coarseFirstRawEvent i j r)} :=
  (measurable_coarseFirstRawEvent i j) (measurableSet_nominalScoreBad prior Dplus)

theorem coarseEuler_kept_apply (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A)
    (B : Set (CoarseEulerRecord H J ι)) (hB : MeasurableSet B) :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ B =
      μ (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A ∩
        coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior ⁻¹' B) := by
  rw [coarseEuler_kept_eq_map prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA,
    Measure.map_apply (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg) hB,
    Measure.restrict_apply (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg hB)]
  rw [Set.inter_comm]

theorem coarseEuler_bad_measure_eq_fixed (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) (Dplus : ℝ) (i j : Fin J) :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
      {r | NominalScoreBad prior Dplus (coarseFirstRawEvent i j r)} =
      coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
        {r | NominalMomentBad prior (coarseNode hJ s h i j) (coarseFirstRawEvent i j r).1.point Dplus} := by
  have hB : MeasurableSet {r : CoarseEulerRecord H J ι | NominalMomentBad prior
      (coarseNode hJ s h i j) (coarseFirstRawEvent i j r).1.point Dplus} :=
    (measurable_coarseFirstPoint i j) (measurableSet_nominalMomentBad_fixed prior _ _)
  rw [coarseEuler_kept_apply prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA _
    (measurableSet_coarseFirstBad prior Dplus i j),
    coarseEuler_kept_apply prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA _ hB]
  apply congrArg μ
  ext w
  by_cases hw : w ∈ coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A
  · have ht := coarseFirstRawEvent_time hJ s h Cstar eps L ell z g0 g1 gs prior w hw.2.2.2 i j
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hw, true_and, NominalScoreBad, ht]
  · simp only [Set.mem_inter_iff, hw, false_and]

theorem coarseEuler_bad_measure_eq_history (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) (Dplus : ℝ) (i j : Fin J) :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
      {r | NominalScoreBad prior Dplus (coarseFirstRawEvent i j r)} =
      μ (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A ∩
        {w | NominalMomentBad prior (coarseNode hJ s h i j)
          (Posterior.eulerMap prior s (coarseNode hJ s h i j-s) (z w)) Dplus}) := by
  rw [coarseEuler_kept_apply prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA _
    (measurableSet_coarseFirstBad prior Dplus i j)]
  apply congrArg μ
  ext w
  by_cases hw : w ∈ coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A
  · have ht := coarseFirstRawEvent_time hJ s h Cstar eps L ell z g0 g1 gs prior w hw.2.2.2 i j
    have hp := coarseFirstRawEvent_point hJ s h Cstar eps L ell z g0 g1 gs prior w hw.2.2.2 i j
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hw, true_and, NominalScoreBad, ht, hp]
  · simp only [Set.mem_inter_iff, hw, false_and]

variable (hprior : MemLp id 2 prior) (hz : Measurable z) (h0 : Measurable g0)
variable (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A)
variable (hh : 0 < h) (heps : 0 < eps) (hepsL : eps ≤ L)
variable (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
include hprior hz h0 h1 hg hA hh heps hepsL hdom

theorem coarseEuler_record_moment_le (i j : Fin J) {delta0 : ℝ} (hdelta : 0 < delta0)
    (htime : coarseNode hJ s h i j ≤ -Real.log delta0/2) (p : ℝ) :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
      {r | NominalScoreBad prior (16*Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support+p)
        (coarseFirstRawEvent i j r)} ≤
      min (μ (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A))
        (ENNReal.ofReal (Real.exp (coarseEulerBudget (coarseNode hJ s h i j-s) D L-p))) := by
  have hb := nominalMoment_history_log_measure_le prior
    (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ)
    (fun r => (coarseFirstRawEvent i j r).1.point) (measurable_coarseFirstPoint i j) hdelta htime
    (coarseEuler_record_image_le prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hprior hz h0 h1 hg hA hh heps hepsL hdom i j) p
  rw [← coarseEuler_bad_measure_eq_fixed prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA,
    coarseEuler_kept_mass prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA] at hb
  exact hb

theorem coarseEuler_record_source_moment_le (i j : Fin J) {delta0 dstar p : ℝ}
    (hdelta : 0 < delta0) (htime : coarseNode hJ s h i j ≤ -Real.log delta0/2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support ≤ dstar) (hp : 0 ≤ p) :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
      {r | NominalScoreBad prior (16*(dstar+p)) (coarseFirstRawEvent i j r)} ≤
      min (μ (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A))
        (ENNReal.ofReal (Real.exp (coarseEulerBudget (coarseNode hJ s h i j-s) D L-p))) := by
  have hb := nominalMoment_history_source_measure_le prior
    (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ)
    (fun r => (coarseFirstRawEvent i j r).1.point) (measurable_coarseFirstPoint i j) hdelta htime hd hp
    (Real.exp_pos _).le
    (coarseEuler_record_image_le prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hprior hz h0 h1 hg hA hh heps hepsL hdom i j)
  rw [← coarseEuler_bad_measure_eq_fixed prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA,
    coarseEuler_kept_mass prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA] at hb
  simpa only [← Real.exp_add, sub_eq_add_neg] using hb

end SqrtDiffusion.Algorithm.Execution
