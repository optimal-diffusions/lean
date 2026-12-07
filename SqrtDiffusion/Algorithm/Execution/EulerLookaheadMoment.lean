import SqrtDiffusion.Algorithm.Execution.EulerRetainedTransport

/-! # Genuine nominal moment failures at the reached Euler look-ahead

All probability statements refer to the full retained record law, or its literal
history preimage. Rejection by a later test never removes a reached point. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (μ : Measure H) (s h eps D L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
variable (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (A : Set H)

/-- Literal full-record law after the earlier-only keep restriction. -/
abbrev eulerPrefixKeptLaw : Measure (EulerPrefixRecord H J ι) :=
  (μ.map (eulerPrefixRecord prior s h eps L ell z g0 g1)).restrict
    (eulerPrefixRecordKeep prior s eps D z A)

theorem measurable_eulerLookaheadPoint (hz : Measurable z) :
    Measurable (fun w => prefixEuler (exactVarianceScore prior) s h (z w)) :=
  measurable_prefixEuler (exactVarianceScore prior) (measurable_exactVarianceScore prior)
    (fun _ => s) (fun _ => h) z measurable_const measurable_const hz

theorem eulerPrefix_kept_mass (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hA : MeasurableSet A) :
    eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A Set.univ =
      μ (eulerPrefixRetained prior s h eps D L ell z g0 g1 A) := by
  rw [eulerPrefixKeptLaw, Measure.restrict_apply_univ,
    Measure.map_apply (measurable_eulerPrefixRecord prior s h eps L ell z g0 g1 hz h0 h1)
      (measurableSet_eulerPrefixRecordKeep prior s eps D z A hz hA)]
  rfl

theorem eulerPrefix_record_bad_measure_eq (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hA : MeasurableSet A) (Dplus : ℝ) :
    eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A
      {r | NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r) Dplus} =
      μ (eulerPrefixRetained prior s h eps D L ell z g0 g1 A ∩
        {w | NominalMomentBad prior (s + 3 * h) (prefixEuler (exactVarianceScore prior) s h (z w)) Dplus}) := by
  have hB := measurableSet_nominalMomentBad_fixed prior (s + 3 * h) Dplus
  have hpoint := measurable_eulerLookaheadPoint prior s h z hz
  have he := congrArg (fun ν : Measure (EuclideanSpace ℝ ι) =>
      ν {x | NominalMomentBad prior (s + 3 * h) x Dplus})
    (eulerPrefix_record_image_eq prior μ s h eps D L ell z g0 g1 A hz h0 h1 hA)
  rw [Measure.map_apply (measurable_prefixStoredEuler s h z hz) hB,
    Measure.map_apply hpoint hB, Measure.restrict_apply (hpoint hB)] at he
  simpa only [Set.preimage_ofPred_eq, Set.inter_comm] using he

theorem eulerPrefix_record_moment_le (hprior : MemLp id 2 prior) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hA : MeasurableSet A)
    (hh : 0 ≤ h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
    {delta0 : ℝ} (hdelta : 0 < delta0) (htime : s + 3 * h ≤ -Real.log delta0 / 2) (p : ℝ) :
    eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A
      {r | NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r)
        (16 * Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support + p)} ≤
      min (μ (eulerPrefixRetained prior s h eps D L ell z g0 g1 A))
        (ENNReal.ofReal (Real.exp (eulerNominalBudget h D L - p))) := by
  have hb := nominalMoment_history_log_measure_le prior
    (eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A) (prefixStoredEuler s h z)
    (measurable_prefixStoredEuler s h z hz) hdelta htime
    (eulerPrefix_record_image_le prior μ s h eps D L ell z g0 g1 A hprior hz h0 h1 hA
      hh heps hepsL hdom) p
  rw [eulerPrefix_kept_mass prior μ s h eps D L ell z g0 g1 A hz h0 h1 hA] at hb
  exact hb

theorem eulerPrefix_history_moment_le (hprior : MemLp id 2 prior) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hA : MeasurableSet A)
    (hh : 0 ≤ h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
    {delta0 : ℝ} (hdelta : 0 < delta0) (htime : s + 3 * h ≤ -Real.log delta0 / 2) (p : ℝ) :
    μ (eulerPrefixRetained prior s h eps D L ell z g0 g1 A ∩
      {w | NominalMomentBad prior (s + 3 * h) (prefixEuler (exactVarianceScore prior) s h (z w))
        (16 * Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support + p)}) ≤
      min (μ (eulerPrefixRetained prior s h eps D L ell z g0 g1 A))
        (ENNReal.ofReal (Real.exp (eulerNominalBudget h D L - p))) := by
  rw [← eulerPrefix_record_bad_measure_eq prior μ s h eps D L ell z g0 g1 A hz h0 h1 hA]
  exact eulerPrefix_record_moment_le prior μ s h eps D L ell z g0 g1 A hprior hz h0 h1 hA
    hh heps hepsL hdom hdelta htime p

theorem eulerPrefix_record_source_moment_le (hprior : MemLp id 2 prior) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hA : MeasurableSet A)
    (hh : 0 ≤ h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
    {delta0 dstar p : ℝ} (hdelta : 0 < delta0) (htime : s + 3 * h ≤ -Real.log delta0 / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support ≤ dstar) (hp : 0 ≤ p) :
    eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A
      {r | NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r) (16 * (dstar + p))} ≤
      min (μ (eulerPrefixRetained prior s h eps D L ell z g0 g1 A))
        (ENNReal.ofReal (Real.exp (eulerNominalBudget h D L - p))) := by
  have hb := nominalMoment_history_source_measure_le prior
    (eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A) (prefixStoredEuler s h z)
    (measurable_prefixStoredEuler s h z hz) hdelta htime hd hp (Real.exp_pos _).le
    (eulerPrefix_record_image_le prior μ s h eps D L ell z g0 g1 A hprior hz h0 h1 hA
      hh heps hepsL hdom)
  rw [eulerPrefix_kept_mass prior μ s h eps D L ell z g0 g1 A hz h0 h1 hA] at hb
  simpa only [← Real.exp_add, sub_eq_add_neg] using hb

end SqrtDiffusion.Algorithm.Execution
