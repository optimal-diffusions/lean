import SqrtDiffusion.Simulation.SimplexGeometry
import SqrtDiffusion.Simulation.SimplexBeta

/-!
# Exact normalization of the ordered-time simplex

This proves the finite-coordinate density normalization from the manuscript's
parametrix convergence and time-density formulas. It does not assert that the
Gaussian-only time construction has this law; that pushforward is separate.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- The actual finite-dimensional lower integral has the exact gamma mass. -/
theorem lintegral_simplexWeight (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫⁻ t in orderedTimes n h, ENNReal.ofReal (simplexWeight n h t)) =
      ENNReal.ofReal (simplexNormalizer n h) := by
  induction n generalizing h with
  | zero => rw [lintegral_simplexWeight_zero, simplexNormalizer_zero, ENNReal.ofReal_one]
  | succ n ih =>
    rw [lintegral_simplexWeight_succ]
    calc
      _ = ∫⁻ u in Ioo (0 : ℝ) h, ENNReal.ofReal (simplexNormalizer n u) *
          ENNReal.ofReal ((Real.sqrt (h-u))⁻¹) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro u hu
        dsimp only
        rw [ih hu.1]
      _ = _ := lintegral_simplexNormalizer_step n hh

/-- Genuine Bochner integrability follows from the proved finite positive integral. -/
theorem integrableOn_simplexWeight (n : ℕ) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (simplexWeight n h) (orderedTimes n h) := by
  refine ⟨(simplexWeight_measurable n h).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (simplexWeight_nonneg n h))).2 ?_⟩
  rw [lintegral_simplexWeight n hh]
  exact ENNReal.ofReal_lt_top

/-- The source's real simplex integral, without a supplied integrability assumption. -/
theorem integral_simplexWeight (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ t in orderedTimes n h, simplexWeight n h t) = simplexNormalizer n h := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (simplexWeight_nonneg n h))
    (integrableOn_simplexWeight n hh).aestronglyMeasurable,
    lintegral_simplexWeight n hh, ENNReal.toReal_ofReal (simplexNormalizer_pos n hh).le]

@[simp] theorem integral_simplexWeight_zero {h : ℝ} (hh : 0 < h) :
    (∫ t in orderedTimes 0 h, simplexWeight 0 h t) = 1 := by
  rw [integral_simplexWeight 0 hh, simplexNormalizer_zero]

theorem integral_simplexWeight_one {h : ℝ} (hh : 0 < h) :
    (∫ t in orderedTimes 1 h, simplexWeight 1 h t) = 2 * Real.sqrt h := by
  rw [integral_simplexWeight 1 hh, simplexNormalizer_one]

/-- Total density, zero outside the actual ordered simplex. -/
def simplexDensity (n : ℕ) (h : ℝ) : (Fin n → ℝ) → ℝ≥0∞ :=
  (orderedTimes n h).indicator
    (fun t => ENNReal.ofReal (simplexWeight n h t) / ENNReal.ofReal (simplexNormalizer n h))

lemma simplexDensity_measurable (n : ℕ) (h : ℝ) : Measurable (simplexDensity n h) :=
  ((simplexWeight_measurable n h).ennreal_ofReal.div_const _).indicator
    (measurableSet_orderedTimes n h)

/-- The source density written as the gamma prefactor times the forward-gap powers. -/
lemma simplexDensity_eq_source {n : ℕ} {h : ℝ} (hh : 0 < h) {t : Fin n → ℝ}
    (ht : t ∈ orderedTimes n h) :
    simplexDensity n h t = ENNReal.ofReal
      (Real.Gamma (1+(n:ℝ)/2) / (h^((n:ℝ)/2) * Real.Gamma (1/2)^n) *
        ∏ j, (forwardGap n h t j)^(-(1/2:ℝ))) := by
  rw [simplexDensity, indicator_of_mem ht, ← ENNReal.ofReal_div_of_pos (simplexNormalizer_pos n hh),
    simplexWeight_eq_rpow ht]
  congr 1
  unfold simplexNormalizer
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma lintegral_simplexDensity (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫⁻ t, simplexDensity n h t) = 1 := by
  rw [simplexDensity, lintegral_indicator (measurableSet_orderedTimes n h)]
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (simplexWeight_measurable n h).ennreal_ofReal,
    lintegral_simplexWeight n hh, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_self (ne_of_gt (ENNReal.ofReal_pos.mpr (simplexNormalizer_pos n hh)))
    ENNReal.ofReal_ne_top

/-- The normalized time measure defined directly from finite-product volume. -/
def simplexMeasure (n : ℕ) (h : ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (simplexDensity n h)

theorem isProbabilityMeasure_simplexMeasure (n : ℕ) {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (simplexMeasure n h) := by
  constructor
  simpa [simplexMeasure, withDensity_apply _ MeasurableSet.univ] using lintegral_simplexDensity n hh

lemma simplexMeasure_ae_orderedTimes (n : ℕ) {h : ℝ} :
    ∀ᵐ t ∂simplexMeasure n h, t ∈ orderedTimes n h := by
  rw [ae_iff]
  change (volume.withDensity (simplexDensity n h)) (orderedTimes n h)ᶜ = 0
  rw [withDensity_apply _ (measurableSet_orderedTimes n h).compl]
  apply setLIntegral_eq_zero (measurableSet_orderedTimes n h).compl
  intro t ht
  exact indicator_of_notMem ht _

end SqrtDiffusion.Simulation
