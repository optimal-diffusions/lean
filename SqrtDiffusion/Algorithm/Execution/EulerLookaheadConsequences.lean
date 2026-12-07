import SqrtDiffusion.Algorithm.Execution.EulerLookaheadMoment

/-! # Finite-history consequences of the actual look-ahead transport

The indicator and certificate statements retain the genuine posterior integral.
Further restrictions can depend on the observed point and the entire record. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (μ : Measure H) (s h eps D L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
variable (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (A : Set H)

theorem measurableSet_eulerPrefix_record_bad (hz : Measurable z) (Dplus : ℝ) :
    MeasurableSet {r : EulerPrefixRecord H J ι |
      NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r) Dplus} :=
  (measurable_prefixStoredEuler s h z hz) (measurableSet_nominalMomentBad_fixed prior _ _)

theorem eulerPrefix_record_lintegral (hz : Measurable z) (Dplus : ℝ) :
    (∫⁻ r, {r | NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r) Dplus}.indicator
      (fun _ => (1 : ℝ≥0∞)) r ∂eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A) =
      eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A
        {r | NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r) Dplus} :=
  nominalMoment_history_lintegral prior _ _ (measurable_prefixStoredEuler s h z hz) _ _

theorem eulerPrefix_record_integral (hz : Measurable z) (Dplus : ℝ) :
    (∫ r, {r | NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r) Dplus}.indicator
      (fun _ => (1 : ℝ)) r ∂eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A) =
      (eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A).real
        {r | NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r) Dplus} :=
  nominalMoment_history_integral prior _ _ (measurable_prefixStoredEuler s h z hz) _ _

omit [MeasurableSpace H] in
theorem eulerPrefix_record_good_certificate (Dplus : ℝ) (r : EulerPrefixRecord H J ι)
    (hr : ¬NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r) Dplus) :
    Posterior.PosteriorExpMoment prior (s + 3 * h) (prefixStoredEuler s h z r) (1 / 32) Dplus :=
  (nominalMoment_good_iff prior _ _ _).mp hr

theorem eulerPrefix_record_moment_real_le [IsFiniteMeasure μ]
    (hprior : MemLp id 2 prior) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hA : MeasurableSet A)
    (hh : 0 ≤ h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
    {delta0 : ℝ} (hdelta : 0 < delta0) (htime : s + 3 * h ≤ -Real.log delta0 / 2) (p : ℝ) :
    (eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A).real
      {r | NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r)
        (16 * Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support + p)} ≤
      min (μ.real (eulerPrefixRetained prior s h eps D L ell z g0 g1 A))
        (Real.exp (eulerNominalBudget h D L - p)) := by
  have hb := nominalMoment_history_real_le prior
    (eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A) (prefixStoredEuler s h z)
    (measurable_prefixStoredEuler s h z hz) hdelta htime (Real.exp_pos _).le
    (eulerPrefix_record_image_le prior μ s h eps D L ell z g0 g1 A hprior hz h0 h1 hA
      hh heps hepsL hdom) p
  unfold Measure.real at hb ⊢
  rw [eulerPrefix_kept_mass prior μ s h eps D L ell z g0 g1 A hz h0 h1 hA] at hb
  simpa only [← Real.exp_add, sub_eq_add_neg] using hb

theorem eulerPrefix_record_restricted_moment_le
    (hprior : MemLp id 2 prior) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hA : MeasurableSet A)
    (hh : 0 ≤ h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
    {delta0 : ℝ} (hdelta : 0 < delta0) (htime : s + 3 * h ≤ -Real.log delta0 / 2)
    (p : ℝ) (B : Set (EulerPrefixRecord H J ι)) :
    eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A
      ({r | NominalMomentBad prior (s + 3 * h) (prefixStoredEuler s h z r)
        (16 * Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support + p)} ∩ B) ≤
      min ((eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A).restrict B Set.univ)
        (ENNReal.ofReal (Real.exp (eulerNominalBudget h D L - p))) := by
  have hb := nominalMoment_history_restrict_of_domination prior
    (eulerPrefixKeptLaw prior μ s h eps D L ell z g0 g1 A) (prefixStoredEuler s h z)
    (measurable_prefixStoredEuler s h z hz) B hdelta htime (Real.exp_pos _).le
    (eulerPrefix_record_image_le prior μ s h eps D L ell z g0 g1 A hprior hz h0 h1 hA
      hh heps hepsL hdom) p
  simpa only [← Real.exp_add, sub_eq_add_neg] using hb

end SqrtDiffusion.Algorithm.Execution
