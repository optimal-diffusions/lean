import DiffusionLower.SquareRoot.RevisedEmpiricalPosterior
import DiffusionLower.SquareRoot.RevisedGrid

/-! Literal revised off-window actual law of the independent finite cloud. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.SquareRoot.Revised

def outsideTail (m : ℕ) (w : ℝ) : ℝ :=
  2 * Real.exp (-(1/32) * min ((w/3)^2 / (m : ℝ)) (w/3))

def wordInformationCenter (m : ℕ) (t : ℝ) (x : Euc m) : ℝ :=
  ImportanceCutoff.informationMean (DiffusionLower.Cloud.Revised.wordLaw m) (wordLikelihood m t x)

theorem wordInformationCenter_eq_cloud {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    wordInformationCenter m t x =
      ∫ y, DiffusionLower.Cloud.Revised.information m t x y ∂DiffusionLower.Cloud.Revised.posterior m t x := by
  have h := integral_map (μ := wordPosterior m t x)
    (φ := (Subtype.val : Word m → Euc m)) (by fun_prop)
    ((DiffusionLower.Cloud.Revised.continuous_likelihood m t x).log
      (fun y => (DiffusionLower.Cloud.Revised.likelihood_pos hm ht x y).ne')).measurable.aestronglyMeasurable
  rw [map_wordPosterior hm ht x, DiffusionLower.Cloud.Revised.physicalPosterior_eq_posterior ht x] at h
  exact h.symm

theorem integrable_log_wordLikelihood {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    Integrable (fun y : Word m => Real.log (wordLikelihood m t x y)) (wordPosterior m t x) := by
  have h := DiffusionLower.Cloud.Revised.integrable_information_posterior hm ht x
  rw [← DiffusionLower.Cloud.Revised.physicalPosterior_eq_posterior ht x, ← map_wordPosterior hm ht x] at h
  exact (integrable_map_measure
    ((DiffusionLower.Cloud.Revised.continuous_likelihood m t x).log
      (fun y => (DiffusionLower.Cloud.Revised.likelihood_pos hm ht x y).ne')).measurable.aestronglyMeasurable
    (by fun_prop)).mp h

/-- The actual physical information tail, transported to its full-measure Word carrier. -/
theorem word_information_tail {m : ℕ} (hm : 1 ≤ m) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (x : Euc m) :
    (wordPosterior m t x).real {y | r < |Real.log (wordLikelihood m t x y) -
      wordInformationCenter m t x|} ≤
        2 * Real.exp (-(1 / 32) * min (r ^ 2 / (m : ℝ)) r) := by
  let s : Set (Euc m) := {y | r < |DiffusionLower.Cloud.Revised.information m t x y -
    ∫ z, DiffusionLower.Cloud.Revised.information m t x z ∂DiffusionLower.Cloud.Revised.posterior m t x|}
  have hmeas := ((DiffusionLower.Cloud.Revised.continuous_likelihood m t x).log
      (fun y => (DiffusionLower.Cloud.Revised.likelihood_pos hm ht x y).ne')).measurable
  have hnorm := (hmeas.sub_const (∫ z, DiffusionLower.Cloud.Revised.information m t x z ∂DiffusionLower.Cloud.Revised.posterior m t x)).norm
  have hs : MeasurableSet s := measurableSet_lt measurable_const
    (by simpa only [Real.norm_eq_abs, DiffusionLower.Cloud.Revised.information] using hnorm)
  have hmap := (map_wordPosterior hm ht x).trans (DiffusionLower.Cloud.Revised.physicalPosterior_eq_posterior ht x)
  have hp := congrArg (fun ν : Measure (Euc m) => ν s) hmap
  rw [Measure.map_apply (by fun_prop) hs] at hp
  have hpR := congrArg ENNReal.toReal hp
  calc
    _ = (DiffusionLower.Cloud.Revised.posterior m t x).real s := by
      rw [wordInformationCenter_eq_cloud hm ht x]
      exact hpR
    _ ≤ _ := DiffusionLower.Cloud.Revised.posterior_information_tail hm ht hr x

/-- Both literal cutoff tail events fit inside the strict actual tail at radius w/3. -/
theorem word_cutoff_tails_le {m : ℕ} (hm : 1 ≤ m) {t w : ℝ}
    (ht : 0 < t) (hw : 0 < w) (x : Euc m) :
    (wordPosterior m t x).real {y | Real.log (wordLikelihood m t x y) ≤
      wordInformationCenter m t x - w / 2} ≤ outsideTail m w ∧
    (wordPosterior m t x).real {y | wordInformationCenter m t x + w / 2 <
      Real.log (wordLikelihood m t x y)} ≤ outsideTail m w := by
  have := isProbabilityMeasure_wordPosterior hm ht x
  have htale := word_information_tail (r := w / 3) hm ht (by positivity) x
  constructor
  · apply le_trans (measureReal_mono (fun y hy => ?_)) htale
    change w / 3 < |Real.log (wordLikelihood m t x y) - wordInformationCenter m t x|
    have hh : Real.log (wordLikelihood m t x y) ≤ wordInformationCenter m t x - w / 2 := hy
    rw [abs_of_nonpos (by linarith)]
    linarith
  · apply le_trans (measureReal_mono (fun y hy => ?_)) htale
    change w / 3 < |Real.log (wordLikelihood m t x y) - wordInformationCenter m t x|
    have hh : wordInformationCenter m t x + w / 2 < Real.log (wordLikelihood m t x y) := hy
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The actual scalar and vector importance estimates bound the literal revealing set. -/
theorem cloud_revealing_outside_window {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    {esc t w : ℝ} (hesc : 0 < esc)
    (ht : (1:ℝ) / 2 < t) (hw : 0 < w) (x : Euc m) :
    (Real.log N < wordInformationCenter m t x - w →
      (cloudLaw m N).real {S | (t,x) ∈ revealingSet S esc} ≤
        Real.exp (-w / 2) + outsideTail m w / (esc ^ 2 * t / (16 * m))) ∧
    (wordInformationCenter m t x + w < Real.log N →
      (cloudLaw m N).real {S | (t,x) ∈ revealingSet S esc} ≤
        (Real.exp (-w / 4) + 2 * Real.sqrt (outsideTail m w)) / (esc ^ 2 * t / (16 * m))) := by
  have := DiffusionLower.Cloud.Revised.isProbabilityMeasure_wordLaw (show 0 < m by omega)
  have := isProbabilityMeasure_cloudLaw (N := N) hm
  have htpos : 0 < t := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < esc ^ 2 * t / (16 * m) := by positivity
  have hWm := measurable_wordLikelihood m t x
  have hWi := integrable_wordLikelihood hm htpos x
  have hWp := wordLikelihood_pos hm htpos x
  have hW1 := integral_wordLikelihood hm htpos x
  have hv := measurable_centeredTest m t x
  have hv1 := norm_centeredTest_le hm t x
  have hv0 := integral_centeredTest hm htpos x
  have htails := word_cutoff_tails_le hm htpos hw x
  constructor
  · intro hbelow
    have hh := ImportanceCutoff.below_information_cutoff (DiffusionLower.Cloud.Revised.wordLaw m) hWm hWi hWp hW1
      (integrable_log_wordLikelihood hm htpos x) hN hb hbelow
    have hs : {S : Cloud m N | (t,x) ∈ revealingSet S esc} ⊆
        {S | esc ^ 2 * t / (16 * m) <
          ImportanceCutoff.likelihoodAverage (wordLikelihood m t x) N S} := by
      intro S hS
      change esc ^ 2 * t / (16 * m) < ImportanceCutoff.likelihoodAverage (wordLikelihood m t x) N S
      rw [← likelihoodRatio_eq_average]
      exact (revealing_requires_averages hm hN S hesc x hS).1
    exact (measureReal_mono hs).trans
      (hh.trans (add_le_add le_rfl (div_le_div_of_nonneg_right htails.1 hb.le)))
  · intro habove
    have hh := ImportanceCutoff.above_information_cutoff (DiffusionLower.Cloud.Revised.wordLaw m) hWm hWi hWp hW1
      (integrable_log_wordLikelihood hm htpos x) hv hv1 hv0 hN habove
    have hUi := ImportanceCutoff.integrable_weightedAverage (DiffusionLower.Cloud.Revised.wordLaw m) hWi
      (fun y => (hWp y).le) hv hv1 N
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun S => norm_nonneg (centeredAverage S t x)) hUi.norm (esc ^ 2 * t / (16 * m))
    have hs : {S : Cloud m N | (t,x) ∈ revealingSet S esc} ⊆
        {S | esc ^ 2 * t / (16 * m) ≤ ‖centeredAverage S t x‖} := by
      intro S hS
      exact (revealing_requires_averages hm hN S hesc x hS).2.le
    apply (le_div_iff₀ hb).mpr
    calc
      _ ≤ (cloudLaw m N).real {S | esc ^ 2 * t / (16 * m) ≤ ‖centeredAverage S t x‖} *
          (esc ^ 2 * t / (16 * m)) :=
        mul_le_mul_of_nonneg_right (measureReal_mono hs) hb.le
      _ ≤ ∫ S, ‖centeredAverage S t x‖ ∂cloudLaw m N := by simpa only [cloudLaw, DiffusionLower.Cloud.Revised.wordsLaw, ImportanceCutoff.iidLaw, mul_comm] using hmk
      _ ≤ Real.exp (-w / 4) + 2 * Real.sqrt (outsideTail m w) :=
        hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htails.2) (by norm_num)))



end DiffusionLower.SquareRoot.Revised
