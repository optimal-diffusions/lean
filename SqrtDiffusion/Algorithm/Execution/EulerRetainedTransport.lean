import SqrtDiffusion.Algorithm.Execution.EulerPrefixRetention

/-! # Supported, unnormalized history transport to the actual Euler point

Only the reached starting projection is assumed dominated. The Euler image bound
is derived through the explicit good support set and the existing analytic map. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal

theorem retainedProjection_le_restrict {H E : Type*} [MeasurableSpace H] [MeasurableSpace E]
    (μ : Measure H) (q : Measure E) (z : H → E) (hz : Measurable z)
    (A R : Set H) (S : Set E) (hS : MeasurableSet S)
    (hRA : R ⊆ A) (hRS : R ⊆ z ⁻¹' S) (hdom : (μ.restrict A).map z ≤ q) :
    (μ.restrict R).map z ≤ q.restrict S := by
  have hd : (μ.restrict R).map z ≤ q :=
    (Measure.map_mono (Measure.restrict_mono hRA le_rfl) hz).trans hdom
  have hs : ((μ.restrict R).map z).restrict S = (μ.restrict R).map z := by
    rw [Measure.restrict_map hz hS, Measure.restrict_restrict (hz hS)]
    rw [Set.inter_eq_right.mpr hRS]
  rw [← hs]
  exact Measure.restrict_mono le_rfl hd

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (μ : Measure H) (s h eps D L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
variable (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (A : Set H)

theorem eulerPrefix_startProjection_le (hz : Measurable z) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) :
    (μ.restrict (eulerPrefixRetained prior s h eps D L ell z g0 g1 A)).map z ≤
      (Channel.outputLaw prior s).restrict (eulerStartGood prior s D L) :=
  retainedProjection_le_restrict μ (Channel.outputLaw prior s) z hz A _ _
    (measurableSet_eulerStartGood prior s D L)
    (eulerPrefixRetained_subset_reach prior s h eps D L ell z g0 g1 A)
    (eulerPrefixRetained_startGood prior s h eps D L ell z g0 g1 A heps hepsL) hdom

theorem eulerPrefix_image_le (hprior : MemLp id 2 prior) (hz : Measurable z)
    (hh : 0 ≤ h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) :
    (μ.restrict (eulerPrefixRetained prior s h eps D L ell z g0 g1 A)).map
      (fun w => prefixEuler (exactVarianceScore prior) s h (z w)) ≤
      ENNReal.ofReal (Real.exp (eulerNominalBudget h D L)) • Channel.outputLaw prior (s + 3 * h) := by
  classical
  have he := Posterior.measurable_eulerMap prior hprior s (3 * h)
  have hi := eulerPrefix_startProjection_le prior μ s h eps D L ell z g0 g1 A hz heps hepsL hdom
  have hp := Measure.map_mono hi he
  rw [Measure.map_map he hz] at hp
  have ht := hp.trans (Oracle.eulerMap_pushforward_le prior hprior s (3 * h) (by positivity)
    (measurableSet_eulerStartGood prior s D L) le_rfl
    (fun x hx => eulerStartGood_distortion prior hx))
  simpa only [Function.comp_def, prefixEuler_eq_eulerMap] using ht

theorem eulerPrefix_record_image_eq (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hA : MeasurableSet A) :
    ((μ.map (eulerPrefixRecord prior s h eps L ell z g0 g1)).restrict
      (eulerPrefixRecordKeep prior s eps D z A)).map (prefixStoredEuler s h z) =
      (μ.restrict (eulerPrefixRetained prior s h eps D L ell z g0 g1 A)).map
        (fun w => prefixEuler (exactVarianceScore prior) s h (z w)) := by
  rw [Measure.restrict_map (measurable_eulerPrefixRecord prior s h eps L ell z g0 g1 hz h0 h1)
    (measurableSet_eulerPrefixRecordKeep prior s eps D z A hz hA)]
  rw [Measure.map_map (measurable_prefixStoredEuler s h z hz)
    (measurable_eulerPrefixRecord prior s h eps L ell z g0 g1 hz h0 h1)]
  congr 1
  funext w
  exact prefixStoredEuler_record prior s h eps L ell z g0 g1 w

theorem eulerPrefix_record_recover (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hA : MeasurableSet A) :
    ((μ.map (eulerPrefixRecord prior s h eps L ell z g0 g1)).restrict
      (eulerPrefixRecordKeep prior s eps D z A)).map Prod.fst =
      μ.restrict (eulerPrefixRetained prior s h eps D L ell z g0 g1 A) := by
  rw [Measure.restrict_map (measurable_eulerPrefixRecord prior s h eps L ell z g0 g1 hz h0 h1)
    (measurableSet_eulerPrefixRecordKeep prior s eps D z A hz hA)]
  rw [Measure.map_map measurable_fst
    (measurable_eulerPrefixRecord prior s h eps L ell z g0 g1 hz h0 h1)]
  exact Measure.map_id

theorem eulerPrefix_record_image_le (hprior : MemLp id 2 prior) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hA : MeasurableSet A)
    (hh : 0 ≤ h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) :
    ((μ.map (eulerPrefixRecord prior s h eps L ell z g0 g1)).restrict
      (eulerPrefixRecordKeep prior s eps D z A)).map (prefixStoredEuler s h z) ≤
      ENNReal.ofReal (Real.exp (eulerNominalBudget h D L)) • Channel.outputLaw prior (s + 3 * h) := by
  rw [eulerPrefix_record_image_eq prior μ s h eps D L ell z g0 g1 A hz h0 h1 hA]
  exact eulerPrefix_image_le prior μ s h eps D L ell z g0 g1 A hprior hz hh heps hepsL hdom

theorem eulerPrefix_record_lintegral_le (hprior : MemLp id 2 prior) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hA : MeasurableSet A)
    (hh : 0 ≤ h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s)
    (f : EuclideanSpace ℝ ι → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r, f (prefixStoredEuler s h z r) ∂(μ.map (eulerPrefixRecord prior s h eps L ell z g0 g1)).restrict
      (eulerPrefixRecordKeep prior s eps D z A)) ≤
      ENNReal.ofReal (Real.exp (eulerNominalBudget h D L)) * ∫⁻ x, f x ∂Channel.outputLaw prior (s + 3 * h) :=
  dominatedHistory_lintegral_le _ _ _ (measurable_prefixStoredEuler s h z hz) _
    (eulerPrefix_record_image_le prior μ s h eps D L ell z g0 g1 A hprior hz h0 h1 hA
      hh heps hepsL hdom) f hf

end SqrtDiffusion.Algorithm.Execution
