import SqrtDiffusion.Channel.ExternalCover
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Basic.Real.ENatENNReal
open MeasureTheory Set
open scoped ENNReal NNReal
namespace SqrtDiffusion.Channel
variable {X : Type*} [PseudoEMetricSpace X]
noncomputable def externalCoverEntropy (r : ℝ≥0) (A : Set X) : ℝ≥0∞ :=
  (ENNReal.log (Metric.externalCoveringNumber r A).toENNReal).toENNReal
noncomputable def coveringDimensionCost (t : ℝ) (r : ℝ≥0) (A : Set X) : ℝ≥0∞ :=
  externalCoverEntropy r A + ENNReal.ofReal ((r:ℝ)^2/t)
noncomputable def intrinsicDimensionENN (d : ℕ) (t : ℝ) (A : Set X) : ℝ≥0∞ :=
  max 1 (min d (⨅ r : {r : ℝ≥0 // 0 < r}, coveringDimensionCost t r.1 A))
noncomputable def intrinsicDimension (d : ℕ) (t : ℝ) (A : Set X) : ℝ :=
  (intrinsicDimensionENN d t A).toReal
lemma externalCoverEntropy_infinite (r : ℝ≥0) (A : Set X)
    (h : Metric.externalCoveringNumber r A = ⊤) : externalCoverEntropy r A = ⊤ := by
  simp [externalCoverEntropy, h]
lemma intrinsicDimensionENN_ne_top (d : ℕ) (t : ℝ) (A : Set X) :
    intrinsicDimensionENN d t A ≠ ⊤ := by
  unfold intrinsicDimensionENN
  exact ne_of_lt (max_lt (by simp) (lt_of_le_of_lt (min_le_left _ _) (by simp)))
lemma one_le_intrinsicDimension (d : ℕ) (t : ℝ) (A : Set X) :
    1 ≤ intrinsicDimension d t A := by
  unfold intrinsicDimension
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (intrinsicDimensionENN_ne_top d t A) (le_max_left _ _)
lemma intrinsicDimension_le_dimension {d : ℕ} (hd : 1 ≤ d) (t : ℝ) (A : Set X) :
    intrinsicDimension d t A ≤ d := by
  unfold intrinsicDimension intrinsicDimensionENN
  have h : max (1:ℝ≥0∞) (min d (⨅ r : {r : ℝ≥0 // 0 < r}, coveringDimensionCost t r.1 A)) ≤ d :=
    max_le (by exact_mod_cast hd) (min_le_left _ _)
  simpa using ENNReal.toReal_mono (by simp) h
lemma coveringDimensionCost_antitone_time {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (r : ℝ≥0) (A : Set X) : coveringDimensionCost t r A ≤ coveringDimensionCost s r A := by
  unfold coveringDimensionCost
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hs hst))
lemma intrinsicDimension_antitone_time (d : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (A : Set X) : intrinsicDimension d t A ≤ intrinsicDimension d s A := by
  apply ENNReal.toReal_mono (intrinsicDimensionENN_ne_top d s A)
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  exact iInf_mono (fun r => coveringDimensionCost_antitone_time hs hst r.1 A)
lemma externalCoverEntropy_nat {r : ℝ≥0} {A : Set X} {n : ℕ}
    (hn : Metric.externalCoveringNumber r A = n) :
    externalCoverEntropy r A = ENNReal.ofReal (Real.log n) := by
  unfold externalCoverEntropy
  rw [hn, ENat.toENNReal_coe]
  by_cases h0 : n = 0
  · simp [h0]
  · have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [show (n:ℝ≥0∞) = ENNReal.ofReal (n:ℝ) by simp,
      ENNReal.log_ofReal_of_pos hp, EReal.real_coe_toENNReal]
lemma intrinsicDimension_le_cover_cost {d n : ℕ} (t : ℝ) (ht : 0 < t)
    (r : ℝ≥0) (hr : 0 < r) (A : Set X)
    (hn : Metric.externalCoveringNumber r A = n) (hn1 : 1 ≤ n) :
    intrinsicDimension d t A ≤ max 1 (Real.log n+(r:ℝ)^2/t) := by
  have hcost : coveringDimensionCost t r A = ENNReal.ofReal (Real.log n+(r:ℝ)^2/t) := by
    rw [coveringDimensionCost, externalCoverEntropy_nat hn, ENNReal.ofReal_add]
    · exact Real.log_nonneg (by exact_mod_cast hn1)
    · positivity
  have h : intrinsicDimensionENN d t A ≤ max 1 (coveringDimensionCost t r A) := by
    apply max_le_max le_rfl
    exact (min_le_right _ _).trans (iInf_le (fun s : {r : ℝ≥0 // 0 < r} => coveringDimensionCost t s.1 A) ⟨r,hr⟩)
  rw [hcost] at h
  have hfin : max (1:ℝ≥0∞) (ENNReal.ofReal (Real.log n+(r:ℝ)^2/t)) ≠ ⊤ := by simp
  have htoreal := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_max (by simp) (by simp)] at htoreal
  simpa only [intrinsicDimension, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (show 0 ≤ Real.log n+(r:ℝ)^2/t by
      exact add_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) (by positivity))] using htoreal
end SqrtDiffusion.Channel
