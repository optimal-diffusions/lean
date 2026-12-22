import DiffusionLower.CurrentManuscript.Classes
import DiffusionLower.CurrentManuscript.OracleRegularity
import DiffusionLower.Cloud.RevisedPointwiseDilation

/-! Actual unit-terminal inputs for the current codebook construction.
All-positive-time score promises are proved separately from the legacy
carrier's weaker built-in promise.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised

def boundedPointwiseInput {d : ℕ} (hd : 1 ≤ d) {esc : ℝ} (he : 0 ≤ esc)
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν] (s : Field d)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt d) (hMeas : Measurable s.onQueries)
    (hPoint : ∀ t, 0 < t → ∀ x, Real.sqrt t * ‖s t x - exactScore ν t x‖ ≤ esc) :
    Input d d 1 esc where
  prior := ν
  field := s
  prior_ok := {
    isProbability := inferInstance
    second_moment := by
      have hsq : ∀ᵐ y ∂ν, ‖y‖ ^ 2 ≤ (d : ℝ) := by
        filter_upwards [hν] with y hy
        have h := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hy
        rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at h
      calc
        _ ≤ ∫⁻ _ : Euc d, ENNReal.ofReal (d : ℝ) ∂ν :=
          lintegral_mono_ae (hsq.mono (fun _ h => ENNReal.ofReal_le_ofReal h))
        _ = _ := by simp
    intrinsic := SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd _ _ }
  field_ok := ⟨hMeas, Cloud.Revised.raw_scoreRisk_of_pointwise ν s he
    (fun t ht => hPoint t (by linarith))⟩

theorem boundedPointwiseInput_mem {d : ℕ} (hd : 1 ≤ d) {esc : ℝ} (he : 0 ≤ esc)
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν] (s : Field d)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt d) (hMeas : Measurable s.onQueries)
    (hPoint : ∀ t, 0 < t → ∀ x, Real.sqrt t * ‖s t x - exactScore ν t x‖ ≤ esc) :
    boundedPointwiseInput hd he ν s hν hMeas hPoint ∈ allTimePointwiseClass d d 1 esc :=
  hPoint

def currentCodebookInput {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (S : Cloud d n) {esc : ℝ} (he : 0 < esc) : Input d d 1 esc := by
  let := isProbabilityMeasure_mixturePrior hd hn S
  exact boundedPointwiseInput hd he.le (mixturePrior S) (pointwiseOracle S esc)
    (ae_norm_mixturePrior_le S)
    ((measurable_pointwiseOracle hd n esc).comp (measurable_const.prodMk measurable_id))
    (fun t ht => pointwiseOracle_score_error hd hn S ht he)

theorem currentCodebookInput_pointwise {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (S : Cloud d n) {esc : ℝ} (he : 0 < esc) :
    currentCodebookInput hd hn S he ∈ allTimePointwiseClass d d 1 esc :=
  fun _t ht => pointwiseOracle_score_error hd hn S ht he

def currentReferenceInput {d : ℕ} (hd : 1 ≤ d) {esc : ℝ} (he : 0 ≤ esc) : Input d d 1 esc := by
  let := Cloud.Revised.isProbabilityMeasure_reference (show 0 < d by omega)
  refine boundedPointwiseInput hd he (Cloud.Revised.reference d) (referenceField d)
    (Cloud.Revised.ae_norm_reference_le d) (measurable_referenceField hd) ?_
  intro t ht x
  rw [referenceField_eq hd ht, sub_self, norm_zero, mul_zero]
  exact he

theorem currentReferenceInput_pointwise {d : ℕ} (hd : 1 ≤ d) {esc : ℝ} (he : 0 ≤ esc) :
    currentReferenceInput hd he ∈ allTimePointwiseClass d d 1 esc := by
  intro t ht x
  change Real.sqrt t * ‖referenceField d t x - exactScore (Cloud.Revised.reference d) t x‖ ≤ esc
  rw [referenceField_eq hd ht, sub_self, norm_zero, mul_zero]
  exact he

private theorem support_modulus_le {d : ℕ} (hd : 1 ≤ d) {t B C : ℝ}
    (ht : 0 < t) (hC1 : 1 ≤ C) (hBC : B ≤ C) :
    t⁻¹ + B * d / t ^ 2 ≤ C * ((d : ℝ) / t + (d : ℝ) / t ^ 2) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hCd : 1 ≤ C * d := by nlinarith
  have h1 : t⁻¹ ≤ C * d / t := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right hCd ht.le
  have h2 : B * d / t ^ 2 ≤ C * d / t ^ 2 := by gcongr
  calc
    _ ≤ C * d / t + C * d / t ^ 2 := add_le_add h1 h2
    _ = _ := by ring

theorem currentCodebookInput_both {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (S : Cloud d n) {esc M C : ℝ} (he : 0 < esc) (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) (hC : 13 + 32 * M ≤ C) :
    currentCodebookInput hd hn S he ∈ allTimeBothScoresClass d d 1 esc C := by
  refine ⟨allTimePointwise_implies_scoreError _ he.le
    (currentCodebookInput_pointwise hd hn S he), ?_⟩
  intro t ht x y
  have hc1 : 1 ≤ C := by linarith
  have hc4 : (4 : ℝ) ≤ C := by linarith
  let := isProbabilityMeasure_mixturePrior hd hn S
  have htrue := norm_sub_exactPhysicalScore_le (mixturePrior S) (Real.sqrt_nonneg _) ht
    (ae_norm_mixturePrior_le S) x y
  rw [Real.sq_sqrt (Nat.cast_nonneg d)] at htrue
  have happrox := pointwiseOracle_lipschitz (esc := esc) hd hn S ht hM hχ x y
  change ‖exactScore (mixturePrior S) t x - exactScore (mixturePrior S) t y‖ ≤
      C * ((d : ℝ) / t + (d : ℝ) * 1 / t ^ 2) * ‖x - y‖ ∧
    ‖pointwiseOracle S esc t x - pointwiseOracle S esc t y‖ ≤
      C * ((d : ℝ) / t + (d : ℝ) * 1 / t ^ 2) * ‖x - y‖
  simp only [mul_one]
  constructor
  · exact htrue.trans (mul_le_mul_of_nonneg_right (support_modulus_le hd ht hc1 hc4) (norm_nonneg _))
  · exact happrox.trans (mul_le_mul_of_nonneg_right
      (support_modulus_le hd ht hc1 (by linarith : 12 + 32 * M ≤ C)) (norm_nonneg _))

theorem currentReferenceInput_both {d : ℕ} (hd : 1 ≤ d) {esc C : ℝ}
    (he : 0 ≤ esc) (hC : 4 ≤ C) :
    currentReferenceInput hd he ∈ allTimeBothScoresClass d d 1 esc C := by
  refine ⟨allTimePointwise_implies_scoreError _ he (currentReferenceInput_pointwise hd he), ?_⟩
  intro t ht x y
  let := Cloud.Revised.isProbabilityMeasure_reference (show 0 < d by omega)
  have hh := norm_sub_exactPhysicalScore_le (Cloud.Revised.reference d) (Real.sqrt_nonneg _) ht
    (Cloud.Revised.ae_norm_reference_le d) x y
  rw [Real.sq_sqrt (Nat.cast_nonneg d)] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_right
    (support_modulus_le hd ht (by linarith : 1 ≤ C) hC) (norm_nonneg _))
  change ‖exactScore (Cloud.Revised.reference d) t x - exactScore (Cloud.Revised.reference d) t y‖ ≤
      C * ((d : ℝ) / t + (d : ℝ) * 1 / t ^ 2) * ‖x - y‖ ∧
    ‖referenceField d t x - referenceField d t y‖ ≤
      C * ((d : ℝ) / t + (d : ℝ) * 1 / t ^ 2) * ‖x - y‖
  simpa only [mul_one, referenceField_eq hd ht] using And.intro hb hb

end DiffusionLower.CurrentManuscript
