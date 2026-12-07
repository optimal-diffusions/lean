import DiffusionLower.Model.PointMass
import DiffusionLower.Ambiguity.GaussianDecoder
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Actual Gaussian pair and its common score

Source: `main_lower.tex`, Appendix B.2. The Gaussian measures are literally
Gaussian-smoothed point priors in the existing lower-bound model.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower.TwoGaussians

variable {d : ℕ}

/-- The actual law `N(a, δ I)` defined by the model's smoothing operation. -/
noncomputable def gaussian (δ : ℝ) (a : Euc d) : Measure (Euc d) :=
  smoothed (Measure.dirac a) δ

/-- The common approximate score of the two point priors. -/
noncomputable def commonScore : Field d := fun t x => -(t⁻¹ • x)

/-- The literal first unit coordinate. -/
noncomputable def firstUnit (d : ℕ) (hd : 0 < d) : Euc d :=
  EuclideanSpace.single ⟨0, hd⟩ 1

/-- The shift `ε_sc sqrt(δ) e₁`. -/
noncomputable def shift (d : ℕ) (hd : 0 < d) (δ esc : ℝ) : Euc d :=
  (esc * Real.sqrt δ) • firstUnit d hd

instance gaussian_isProbability (δ : ℝ) (a : Euc d) : IsProbabilityMeasure (gaussian δ a) :=
  isProbabilityMeasure_smoothed _ _

@[simp] theorem norm_firstUnit (hd : 0 < d) : ‖firstUnit d hd‖ = 1 := by
  simp [firstUnit, PiLp.norm_single]

theorem norm_shift_sq (hd : 0 < d) (δ esc : ℝ) :
    ‖shift d hd δ esc‖ ^ 2 = (esc * Real.sqrt δ) ^ 2 := by
  rw [shift, norm_smul, norm_firstUnit, mul_one, Real.norm_eq_abs, sq_abs]

theorem norm_shift_sq' (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ) (esc : ℝ) :
    ‖shift d hd δ esc‖ ^ 2 = esc ^ 2 * δ := by
  rw [norm_shift_sq, mul_pow, Real.sq_sqrt hδ]

theorem measurable_commonScore : Measurable (commonScore (d := d)).onQueries := by
  unfold commonScore Field.onQueries
  fun_prop

/-- The common field has constant squared error at every query point. -/
theorem commonScore_error {t : ℝ} (ht : 0 < t) (a x : Euc d) :
    ‖commonScore t x - exactScore (Measure.dirac a) t x‖ ^ 2 =
      ‖a‖ ^ 2 / t ^ 2 := by
  rw [exactScore_dirac ht]
  have hsub : commonScore t x - t⁻¹ • (a - x) = -(t⁻¹ • a) := by
    simp only [commonScore, smul_sub]
    abel
  rw [hsub, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- The original normalized score error equals `‖a‖²/t`. -/
theorem commonScore_normalized_error {t : ℝ} (ht : 0 < t) (a : Euc d) :
    ENNReal.ofReal t *
      ∫⁻ x, ENNReal.ofReal (‖commonScore t x - exactScore (Measure.dirac a) t x‖ ^ 2)
        ∂(smoothed (Measure.dirac a) t) = ENNReal.ofReal (‖a‖ ^ 2 / t) := by
  let := isProbabilityMeasure_smoothed (Measure.dirac a) t
  simp_rw [commonScore_error ht]
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul ht.le]
  congr 1
  field_simp

/-- A point prior sees the common score within the advertised tolerance. -/
theorem isAdmissibleField_commonScore {δ esc : ℝ} (hδ : 0 < δ) (a : Euc d)
    (ha : ‖a‖ ^ 2 ≤ esc ^ 2 * δ) :
    IsAdmissibleField d δ esc (Measure.dirac a) commonScore where
  measurable := measurable_commonScore
  score_error := by
    intro t ht
    have ht0 : 0 < t := hδ.trans_le ht
    rw [commonScore_normalized_error ht0]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ ht0).2
    exact ha.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg esc))

theorem intrinsicDimension_dirac_eq_one {δ : ℝ} (hδ : 0 < δ) (a : Euc d) :
    SqrtDiffusion.Channel.intrinsicDimension d δ (Measure.dirac a).support = 1 :=
  le_antisymm (intrinsicDimension_dirac_le_one hδ a)
    (SqrtDiffusion.Channel.one_le_intrinsicDimension _ _ _)

/-- A genuine admissible input, retaining the original second-moment condition. -/
noncomputable def modelInput {D δ esc : ℝ} (hδ : 0 < δ) (hD : 1 ≤ D)
    (a : Euc d) (ha : ‖a‖ ^ 2 ≤ esc ^ 2 * δ) (hmom : ‖a‖ ^ 2 ≤ (d : ℝ)) :
    Input d D δ esc where
  prior := Measure.dirac a
  field := commonScore
  prior_ok := isAdmissiblePrior_dirac hδ hD a hmom
  field_ok := isAdmissibleField_commonScore hδ a ha

/-- Reflection exchanges the actual Gaussian pair. -/
theorem gaussian_map_neg (δ : ℝ) (a : Euc d) :
    (gaussian δ a).map (fun x => -x) = gaussian δ (-a) := by
  have hstd : (stdGaussian (Euc d)).map (fun x => -x) = stdGaussian (Euc d) := by
    simpa only [LinearIsometryEquiv.coe_neg] using
      stdGaussian_map (LinearIsometryEquiv.neg ℝ : Euc d ≃ₗᵢ[ℝ] Euc d)
  simp only [gaussian, smoothed_dirac]
  calc
    _ = (stdGaussian (Euc d)).map (fun x => -(a + Real.sqrt δ • x)) :=
      Measure.map_map (by fun_prop) (by fun_prop)
    _ = (stdGaussian (Euc d)).map (fun x => -a + Real.sqrt δ • (-x)) := by
      congr 1; funext x; simp [neg_add_rev, add_comm]
    _ = ((stdGaussian (Euc d)).map (fun x => -x)).map
        (fun x => -a + Real.sqrt δ • x) :=
      (Measure.map_map (show Measurable (fun x : Euc d => -a + Real.sqrt δ • x) by fun_prop)
        (show Measurable (fun x : Euc d => -x) by fun_prop)).symm
    _ = _ := by rw [hstd]

/-- KL is unchanged by measurable reflection, including infinite values. -/
theorem klDiv_map_neg (P Q : Measure (Euc d)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    klDiv (P.map (fun x => -x)) (Q.map (fun x => -x)) = klDiv P Q := by
  apply le_antisymm (klDiv_map_le P Q (by fun_prop))
  have h := klDiv_map_le (P.map (fun x => -x)) (Q.map (fun x => -x))
    (show Measurable (fun x : Euc d => -x) by fun_prop)
  have hneg : Measurable (fun x : Euc d => -x) := by fun_prop
  rw [Measure.map_map hneg hneg, Measure.map_map hneg hneg] at h
  simpa only [Function.comp_def, neg_neg, Measure.map_id'] using h

end DiffusionLower.TwoGaussians
