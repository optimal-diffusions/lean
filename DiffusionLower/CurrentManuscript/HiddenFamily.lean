import DiffusionLower.CurrentManuscript.HiddenSizes
import DiffusionLower.CurrentManuscript.Inputs
import DiffusionLower.CurrentManuscript.SharpRecognition
import DiffusionLower.Reduction.RevisedReferenceExecution

/-! The actual literal-grid family, with sharp recognition and the same
all-time pointwise input class for hidden and reference executions.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised Cloud.Revised

def dyadicPrivateSet {d N : ℕ} (h : DyadicHidden d N) : Set (Euc d) :=
  recognition 1 (fun i => (h.2 i : Euc d))

def dyadicHiddenInput {d N : ℕ} (hd : 1 ≤ d) {esc : ℝ} (he : 0 < esc)
    (h : DyadicHidden d N) : Input d d 1 esc :=
  currentCodebookInput hd (by positivity) h.2 he

theorem measurableSet_joint_dyadicPrivateSet (d N : ℕ) :
    MeasurableSet {p : DyadicHidden d N × Euc d | p.2 ∈ dyadicPrivateSet p.1} := by
  classical
  let f : ∀ j : Fin N, Cloud d (2 ^ (j : ℕ)) → Euc d → ℝ :=
    fun _ S x => if x ∈ recognition 1 (fun i => (S i : Euc d)) then 1 else 0
  have hf (j : Fin N) : Measurable (fun p : Cloud d (2 ^ (j : ℕ)) × Euc d => f j p.1 p.2) :=
    Measurable.ite (measurableSet_joint_word_recognition 1) measurable_const measurable_const
  have h := measurableSet_eq_fun (measurable_dyadic_joint f hf)
    (measurable_const : Measurable (fun _ : DyadicHidden d N × Euc d => (1 : ℝ)))
  have he : {p : DyadicHidden d N × Euc d | f p.1.1 p.1.2 p.2 = (1 : ℝ)} =
      {p | p.2 ∈ dyadicPrivateSet p.1} := by ext p; simp [f, dyadicPrivateSet]
  rwa [he] at h

theorem dyadic_private_mass_sharp {d N : ℕ} (hd : 1 ≤ d) (h : DyadicHidden d N) :
    ENNReal.ofReal ((1 - Real.exp (-recognitionMissRate * d)) / 2) ≤
      smoothed (mixturePrior h.2) 1 (dyadicPrivateSet h) := by
  let n := 2 ^ (h.1 : ℕ)
  have hn : 0 < n := by dsimp only [n]; positivity
  let a : Fin n → ℝ := fun _ => (1 / 2) * (n : ℝ)⁻¹
  have ha : ∀ i, 0 ≤ a i := fun _ => by dsimp only [a]; positivity
  have hsum : ∑ i, a i = 1 / 2 := by
    unfold a
    rw [← Finset.mul_sum, SquareRoot.sum_empiricalWeight hn, mul_one]
  have hsub : (∑ i, ENNReal.ofReal (a i) • Measure.dirac (h.2 i : Euc d)) ≤ mixturePrior h.2 := by
    simp only [a, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2), mul_smul]
    rw [← Finset.smul_sum]
    change ENNReal.ofReal (1/2) • empiricalPrior h.2 ≤ mixturePrior h.2
    have hhalf : ENNReal.ofReal (1/2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hhalf]
    unfold mixturePrior
    gcongr
    exact Measure.le_add_left le_rfl
  let := isProbabilityMeasure_mixturePrior hd hn h.2
  have hh := raw_private_mass_sharp h.2 a ha (mixturePrior h.2) hsub
  rw [hsum] at hh
  have he : dyadicPrivateSet h = rawRecognition (fun i => (h.2 i : Euc d)) := by
    ext x
    change (Cloud.Revised.undilate 1 x ∈ rawRecognition (fun i => (h.2 i : Euc d))) ↔ _
    simp only [Cloud.Revised.undilate, Real.sqrt_one, inv_one, one_smul]
  rw [he]
  simpa only [div_eq_mul_inv, one_mul] using hh

theorem dyadicHiddenLaw_private_hit {d : ℕ} (hd : 1 ≤ d) {κ : ℝ}
    (hκ : 0 ≤ κ) (x : Euc d) :
    (dyadicHiddenLaw d (currentSizeCount d κ)).real {h | x ∈ dyadicPrivateSet h} ≤
      2 * Real.exp (-(falseHitRate - κ) * d) := by
  let N := currentSizeCount d κ
  have hE : MeasurableSet {h : DyadicHidden d N | x ∈ dyadicPrivateSet h} :=
    (measurable_id.prodMk (measurable_const : Measurable (fun _ : DyadicHidden d N => x)))
      (measurableSet_joint_dyadicPrivateSet d N)
  rw [dyadicHiddenLaw_real_apply hd hE]
  calc
    _ ≤ ∑ _j : Fin N, (N : ℝ)⁻¹ * (2 * Real.exp (-(falseHitRate - κ) * d)) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg N))
      have hcap : (Fintype.card (Fin (2 ^ (j : ℕ))) : ℝ) ≤ Real.exp (κ * d) := by
        simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using current_size_cap hκ j
      exact fixed_output_recognition_exponential (show 0 < d by omega) 1 κ hcap x
    _ = _ := by
      rw [← Finset.sum_mul, SquareRoot.sum_empiricalWeight (currentSizeCount_pos d κ), one_mul]

end DiffusionLower.CurrentManuscript
