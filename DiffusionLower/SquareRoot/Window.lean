import DiffusionLower.SquareRoot.WindowParameters
import DiffusionLower.SquareRoot.EmpiricalPosterior
import DiffusionLower.SquareRoot.Family
import DiffusionLower.Cloud.InformationTail
import DiffusionLower.Dense.Input

/-! # The actual posterior cutoff and the uniform hidden-size revealing bound -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.SquareRoot
noncomputable section

/-- Absolute window constant, fixed before the input and algorithm parameters. -/
def sourceWindowConstant : ℝ := windowConstant Dense.terminalVariance 4 (1 / 144)

def sourceModerateCoefficient : ℝ := moderateCoefficient sourceWindowConstant

/-- The information center of the literal likelihood-weighted Word law. -/
def wordInformationCenter (m : ℕ) (t : ℝ) (x : Euc m) : ℝ :=
  ImportanceCutoff.informationMean (Dense.wordLaw m) (wordLikelihood m t x)

theorem wordInformationCenter_eq_cloud {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    wordInformationCenter m t x =
      ∫ y, Dense.information m t x y ∂Cloud.posterior m t x := by
  have h := integral_map (μ := wordPosterior m t x)
    (φ := (Subtype.val : Word m → Euc m)) (by fun_prop)
    (Dense.contDiff_information hm ht x).continuous.measurable.aestronglyMeasurable
  rw [map_wordPosterior hm ht x, Dense.physicalPosterior_eq_cloud hm ht x] at h
  exact h.symm

theorem integrable_log_wordLikelihood {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    Integrable (fun y : Word m => Real.log (wordLikelihood m t x y)) (wordPosterior m t x) := by
  have h := Cloud.integrable_information_posterior hm ht x
  rw [← Dense.physicalPosterior_eq_cloud hm ht x, ← map_wordPosterior hm ht x] at h
  exact (integrable_map_measure
    (Dense.contDiff_information hm ht x).continuous.measurable.aestronglyMeasurable
    (by fun_prop)).mp h

/-- The actual physical information tail, transported to its full-measure Word carrier. -/
theorem word_information_tail {m : ℕ} (hm : 1 ≤ m) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (x : Euc m) :
    (wordPosterior m t x).real {y | r < |Real.log (wordLikelihood m t x y) -
      wordInformationCenter m t x|} ≤
        4 * Real.exp (-(1 / 144) * min (r ^ 2 / (m : ℝ)) r) := by
  let s : Set (Euc m) := {y | r < |Dense.information m t x y -
    ∫ z, Dense.information m t x z ∂Cloud.posterior m t x|}
  have hmeas := (Dense.contDiff_information hm ht x).continuous.measurable
  have hnorm := (hmeas.sub_const (∫ z, Dense.information m t x z ∂Cloud.posterior m t x)).norm
  have hs : MeasurableSet s := measurableSet_lt measurable_const
    (by simpa only [Real.norm_eq_abs] using hnorm)
  have hmap := (map_wordPosterior hm ht x).trans (Dense.physicalPosterior_eq_cloud hm ht x)
  have hp := congrArg (fun ν : Measure (Euc m) => ν s) hmap
  rw [Measure.map_apply (by fun_prop) hs] at hp
  have hpR := congrArg ENNReal.toReal hp
  calc
    _ = (Cloud.posterior m t x).real s := by
      rw [wordInformationCenter_eq_cloud hm ht x]
      exact hpR
    _ ≤ _ := Cloud.posterior_information_tail hm ht hr x

/-- Both literal cutoff tail events fit inside the strict actual tail at radius w/3. -/
theorem word_cutoff_tails_le {m : ℕ} (hm : 1 ≤ m) {t w : ℝ}
    (ht : 0 < t) (hw : 0 < w) (x : Euc m) :
    (wordPosterior m t x).real {y | Real.log (wordLikelihood m t x y) ≤
      wordInformationCenter m t x - w / 2} ≤ windowTail m w 4 (1 / 144) ∧
    (wordPosterior m t x).real {y | wordInformationCenter m t x + w / 2 <
      Real.log (wordLikelihood m t x y)} ≤ windowTail m w 4 (1 / 144) := by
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
    {t0 esc t w : ℝ} (ht0 : 0 < t0) (hesc : 0 < esc)
    (ht : t0 / 2 < t) (hw : 0 < w) (x : Euc m) :
    (Real.log N < wordInformationCenter m t x - w →
      (cloudLaw m N).real {S | (t,x) ∈ revealingSet S t0 esc} ≤
        Real.exp (-w / 2) + windowTail m w 4 (1 / 144) / (esc ^ 2 * t / (144 * m))) ∧
    (wordInformationCenter m t x + w < Real.log N →
      (cloudLaw m N).real {S | (t,x) ∈ revealingSet S t0 esc} ≤
        (Real.exp (-w / 4) + 2 * windowTail m w 4 (1 / 144)) / (esc ^ 2 * t / (144 * m))) := by
  have := Dense.isProbabilityMeasure_wordLaw hm
  have := isProbabilityMeasure_cloudLaw hm N
  have htpos : 0 < t := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < esc ^ 2 * t / (144 * m) := by positivity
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
    have hh := ImportanceCutoff.below_cutoff (Dense.wordLaw m) hWm hWi hWp hW1 hN hb hbelow
    have hs : {S : Cloud m N | (t,x) ∈ revealingSet S t0 esc} ⊆
        {S | esc ^ 2 * t / (144 * m) <
          ImportanceCutoff.likelihoodAverage (wordLikelihood m t x) N S} := by
      intro S hS
      change esc ^ 2 * t / (144 * m) < ImportanceCutoff.likelihoodAverage (wordLikelihood m t x) N S
      rw [← likelihoodRatio_eq_average]
      exact (revealing_requires_averages hm hN S ht0 hesc x hS).1
    exact (measureReal_mono hs).trans
      (hh.trans (add_le_add le_rfl (div_le_div_of_nonneg_right htails.1 hb.le)))
  · intro habove
    have hh := ImportanceCutoff.above_cutoff (Dense.wordLaw m) hWm hWi hWp hW1 hv hv1 hv0 hN habove
    have hUi := ImportanceCutoff.integrable_weightedAverage (Dense.wordLaw m) hWi
      (fun y => (hWp y).le) hv hv1 N
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun S => norm_nonneg (centeredAverage S t x)) hUi.norm (esc ^ 2 * t / (144 * m))
    have hs : {S : Cloud m N | (t,x) ∈ revealingSet S t0 esc} ⊆
        {S | esc ^ 2 * t / (144 * m) ≤ ‖centeredAverage S t x‖} := by
      intro S hS
      exact (revealing_requires_averages hm hN S ht0 hesc x hS).2.le
    apply (le_div_iff₀ hb).mpr
    calc
      _ ≤ (cloudLaw m N).real {S | esc ^ 2 * t / (144 * m) ≤ ‖centeredAverage S t x‖} *
          (esc ^ 2 * t / (144 * m)) :=
        mul_le_mul_of_nonneg_right (measureReal_mono hs) hb.le
      _ ≤ ∫ S, ‖centeredAverage S t x‖ ∂cloudLaw m N := by simpa only [cloudLaw, ImportanceCutoff.iidLaw, mul_comm] using hmk
      _ ≤ Real.exp (-w / 4) + 2 * windowTail m w 4 (1 / 144) :=
        hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htails.2 (by norm_num)))


/-- The sparse candidate count is at most m squared throughout the actual regime. -/
theorem sizeCount_le_dimension_sq {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 1 ≤ w) :
    (sizeCount m w : ℝ) ≤ (m : ℝ) ^ 2 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw0 : 0 < w := by linarith
  have hq : (m : ℝ) / (4 * w) ≤ (m : ℝ) / 4 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) (by linarith)
  have hk := sizeCount_le_quotient_add_one (m := m) hw0
  have hlt : (sizeCount m w : ℝ) < ((m ^ 2 + 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  have hn : sizeCount m w < m ^ 2 + 1 := by exact_mod_cast hlt
  exact_mod_cast (by omega : sizeCount m w ≤ m ^ 2)

theorem sourceWindowConstant_ge_one : 1 ≤ sourceWindowConstant :=
  (windowConstant_bounds Dense.terminalVariance_pos (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) < 1 / 144)).1

theorem sourceModerateCoefficient_pos : 0 < sourceModerateCoefficient := by
  have := sourceWindowConstant_ge_one
  unfold sourceModerateCoefficient moderateCoefficient
  positivity

/-- Actual fixed-size revelation is at most m^-2 outside its own closed window. -/
theorem cloud_revealing_probability_le_outside {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    {esc t : ℝ} (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (hmoderate : logarithmicScale m esc ≤ sourceModerateCoefficient * m)
    (x : Euc m) (houtside : windowWidth m esc sourceWindowConstant <
      |Real.log N - wordInformationCenter m t x|) :
    (cloudLaw m N).real {S | (t,x) ∈ revealingSet S Dense.terminalVariance esc} ≤
      ((m : ℝ)^2)⁻¹ := by
  have := isProbabilityMeasure_cloudLaw hm N
  by_cases ht : Dense.terminalVariance / 2 < t
  · have hw := moderate_window_bounds hm hesc hesc1 sourceWindowConstant_ge_one hmoderate
    have hwpos : 0 < windowWidth m esc sourceWindowConstant := by linarith [hw.1]
    have hcut := cloud_revealing_outside_window hm hN Dense.terminalVariance_pos hesc ht hwpos x
    have hcal := calibrated_outside_window_bounds hm hesc hesc1 Dense.terminalVariance_pos ht
      (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 144) hmoderate
    rcases lt_abs.mp houtside with hlarge | hsmall
    · exact (hcut.2 (by linarith)).trans hcal.2
    · exact (hcut.1 (by linarith)).trans hcal.1
  · have hs : {S : Cloud m N | (t,x) ∈ revealingSet S Dense.terminalVariance esc} = ∅ := by
      ext S
      simp only [revealingSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h => (ht h).elim
    rw [hs]
    simp

/-- The actual uniform hidden index leaves at most one unbounded window probability. -/
theorem hidden_revealing_probability_real_le {m : ℕ} (hm : 1 ≤ m)
    {esc : ℝ} (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (hmoderate : logarithmicScale m esc ≤ sourceModerateCoefficient * m)
    (q : Query m) :
    (hiddenLaw m (windowWidth m esc sourceWindowConstant)).real
      {h | q ∈ hiddenRevealingSet h Dense.terminalVariance esc} ≤
        2 / (sizeCount m (windowWidth m esc sourceWindowConstant) : ℝ) := by
  classical
  let w := windowWidth m esc sourceWindowConstant
  let I := wordInformationCenter m q.1 q.2
  let k := sizeCount m w
  have hw : 1 ≤ w := (moderate_window_bounds hm hesc hesc1 sourceWindowConstant_ge_one hmoderate).1
  have hw0 : 0 < w := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast sizeCount_pos m w
  have hs : MeasurableSet {h : Hidden m w | q ∈ hiddenRevealingSet h Dense.terminalVariance esc} :=
    (measurableSet_joint_hiddenRevealingSet hm w Dense.terminalVariance esc).preimage
      (show Measurable (fun h : Hidden m w => (h,q)) from by fun_prop)
  let critical : Finset (Fin k) := Finset.univ.filter
    (fun ell => |Real.log (cloudSize w ell) - I| ≤ w)
  have hcard : critical.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    apply Fin.ext
    exact window_index_unique hw (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hnodal (ell : Fin k) :
      (cloudLaw m (cloudSize w ell)).real
        {S | q ∈ revealingSet S Dense.terminalVariance esc} ≤
          (if ell ∈ critical then 1 else 0) + ((m : ℝ)^2)⁻¹ := by
    have := isProbabilityMeasure_cloudLaw hm (cloudSize w ell)
    by_cases hc : ell ∈ critical
    · simp only [hc, ite_true]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
    · simp only [hc, ite_false, zero_add]
      apply cloud_revealing_probability_le_outside hm (cloudSize_pos hw0.le ell) hesc hesc1 hmoderate
      exact lt_of_not_ge (fun hh => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
  have hsum : (∑ ell : Fin k, (cloudLaw m (cloudSize w ell)).real
      {S | q ∈ revealingSet S Dense.terminalVariance esc}) ≤ 1 + (k : ℝ) * ((m : ℝ)^2)⁻¹ := by
    calc
      _ ≤ ∑ ell : Fin k, ((if ell ∈ critical then 1 else 0) + ((m : ℝ)^2)⁻¹) :=
        Finset.sum_le_sum (fun ell _ => hnodal ell)
      _ = (critical.card : ℝ) + (k : ℝ) * ((m : ℝ)^2)⁻¹ := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ _ := add_le_add (by exact_mod_cast hcard) le_rfl
  have haverage : (hiddenLaw m w).real
      {h | q ∈ hiddenRevealingSet h Dense.terminalVariance esc} ≤
        (k : ℝ)⁻¹ + ((m : ℝ)^2)⁻¹ := by
    rw [hiddenLaw_real_apply hm hs, ← Finset.mul_sum]
    calc
      _ ≤ (k : ℝ)⁻¹ * (1 + (k : ℝ) * ((m : ℝ)^2)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk0.le)
      _ = _ := by field_simp
  have hkbound : (k : ℝ) ≤ (m : ℝ)^2 := sizeCount_le_dimension_sq hm hw
  have hinv : ((m : ℝ)^2)⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk0 hkbound
  apply haverage.trans
  calc
    (k : ℝ)⁻¹ + ((m : ℝ)^2)⁻¹ ≤ (k : ℝ)⁻¹ + (k : ℝ)⁻¹ := add_le_add le_rfl hinv
    _ = 2 / k := by ring

/-- Actual all-query revealing probability in the ENNReal form consumed by reference reduction. -/
theorem hidden_revealing_probability_le {m : ℕ} (hm : 1 ≤ m)
    {esc : ℝ} (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (hmoderate : logarithmicScale m esc ≤ sourceModerateCoefficient * m)
    (q : Query m) :
    hiddenLaw m (windowWidth m esc sourceWindowConstant)
      {h | q ∈ hiddenRevealingSet h Dense.terminalVariance esc} ≤
        ENNReal.ofReal (2 / (sizeCount m (windowWidth m esc sourceWindowConstant) : ℝ)) := by
  have := isProbabilityMeasure_hiddenLaw hm (windowWidth m esc sourceWindowConstant)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hidden_revealing_probability_real_le hm hesc hesc1 hmoderate q)


/-- The literal revealing probability also retains its trivial probability cap. -/
theorem hidden_revealing_probability_le_min {m : ℕ} (hm : 1 ≤ m)
    {esc : ℝ} (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (hmoderate : logarithmicScale m esc ≤ sourceModerateCoefficient * m)
    (q : Query m) :
    hiddenLaw m (windowWidth m esc sourceWindowConstant)
      {h | q ∈ hiddenRevealingSet h Dense.terminalVariance esc} ≤
        min 1 (ENNReal.ofReal (2 /
          (sizeCount m (windowWidth m esc sourceWindowConstant) : ℝ))) := by
  have := isProbabilityMeasure_hiddenLaw hm (windowWidth m esc sourceWindowConstant)
  exact le_min prob_le_one (hidden_revealing_probability_le hm hesc hesc1 hmoderate q)

end
end DiffusionLower.SquareRoot
