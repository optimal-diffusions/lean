import SqrtDiffusion.Oracle.Queries

/-! # Actual affine Gaussian query densities with their Jacobian

The density is derived from the pinned actual standard Gaussian and Haar
scaling. Positive scalar variance admits dimension zero as well.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Oracle

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def gaussianScaleEquiv (σ : ℝ) (hσ : 0 < σ) : E ≃ᵐ E where
  toFun g := σ • g
  invFun z := σ⁻¹ • z
  left_inv g := by simp [smul_smul, hσ.ne']
  right_inv z := by simp [smul_smul, hσ.ne']
  measurable_toFun := by change Measurable (fun g : E => σ • g); fun_prop
  measurable_invFun := by change Measurable (fun z : E => σ⁻¹ • z); fun_prop

def gaussianAffineEquiv (σ : ℝ) (hσ : 0 < σ) (mean : E) : E ≃ᵐ E :=
  (gaussianScaleEquiv σ hσ).trans (MeasurableEquiv.addLeft mean)

def affineGaussianDensity (σ : ℝ) (mean z : E) : ℝ :=
  σ⁻¹ ^ Fintype.card ι * Channel.gaussianConstant ι *
    Real.exp (-‖σ⁻¹ • (z - mean)‖ ^ 2 / 2)

theorem affineGaussianDensity_pos (σ : ℝ) (hσ : 0 < σ) (mean z : E) :
    0 < affineGaussianDensity σ mean z := by
  unfold affineGaussianDensity
  exact mul_pos (mul_pos (pow_pos (inv_pos.mpr hσ) _) Channel.gaussianConstant_pos) (Real.exp_pos _)

theorem gaussian_affine_eq_withDensity (σ : ℝ) (hσ : 0 < σ) (mean : E) :
    (stdGaussian E).map (fun g => mean + σ • g) =
      (volume : Measure E).withDensity (fun z => ENNReal.ofReal (affineGaussianDensity σ mean z)) := by
  change (stdGaussian E).map (gaussianAffineEquiv σ hσ mean) = _
  have hvol : (volume : Measure E).map (gaussianAffineEquiv σ hσ mean) =
      ENNReal.ofReal (σ⁻¹ ^ Fintype.card ι) • volume := by
    change (volume : Measure E).map ((fun z : E => mean + z) ∘ fun g => σ • g) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hσ.ne']
    have hcoef : ENNReal.ofReal |(σ ^ Module.finrank ℝ E)⁻¹| =
        ENNReal.ofReal (σ⁻¹ ^ Fintype.card ι) := by
      rw [finrank_euclideanSpace, abs_of_pos (inv_pos.mpr (pow_pos hσ _)), inv_pow]
    rw [hcoef, Measure.map_smul _ (by fun_prop), Measure.IsAddLeftInvariant.map_add_left_eq_self]
  rw [Channel.stdGaussian_eq_withDensity,
    Channel.map_withDensity_equiv _ _ _ (by fun_prop), hvol,
    withDensity_smul_measure, ← withDensity_smul]
  · congr 1
    funext z
    change ENNReal.ofReal (σ⁻¹ ^ Fintype.card ι) *
      ENNReal.ofReal (Channel.gaussianConstant ι *
        Real.exp (-‖σ⁻¹ • (-mean + z)‖ ^ 2 / 2)) = _
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hσ.le) _)]
    congr 1
    unfold affineGaussianDensity
    have he : -mean + z = z - mean := by abel
    rw [he]
    ring
  · fun_prop

def queryGaussianDensity (a : ℝ) (x y z : E) : ℝ :=
  affineGaussianDensity (Real.sqrt a / queryScale a) ((queryScale a)⁻¹ • (x + a • y)) z

def queryDensityNormalizer (a : ℝ) : ℝ :=
  (Real.sqrt a / queryScale a)⁻¹ ^ Fintype.card ι * Channel.gaussianConstant ι

theorem queryDensityNormalizer_pos (a : ℝ) (ha : 0 < a) :
    0 < queryDensityNormalizer (ι := ι) a :=
  mul_pos (pow_pos (inv_pos.mpr (div_pos (Real.sqrt_pos.mpr ha) (queryScale_pos ha))) _)
    Channel.gaussianConstant_pos

theorem queryGaussianDensity_eq_scaled (a : ℝ) (ha : 0 < a) (x y z : E) :
    queryGaussianDensity a x y z = queryDensityNormalizer (ι := ι) a *
      Real.exp (-‖queryScale a • z - x - a • y‖ ^ 2 / (2 * a)) := by
  have hb := (queryScale_pos ha).ne'
  have he : (Real.sqrt a / queryScale a)⁻¹ •
      (z - (queryScale a)⁻¹ • (x + a • y)) =
      (Real.sqrt a)⁻¹ • (queryScale a • z - x - a • y) := by
    rw [inv_div, div_eq_mul_inv]
    simp only [smul_sub, smul_add, smul_smul]
    have hcoef : queryScale a * (Real.sqrt a)⁻¹ * (queryScale a)⁻¹ = (Real.sqrt a)⁻¹ := by
      field_simp
    module_nf
    rw [hcoef]
  unfold queryGaussianDensity affineGaussianDensity queryDensityNormalizer
  rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [inv_pow, Real.sq_sqrt ha.le]
  congr 2
  ring

theorem queryGaussianDensity_le_normalizer (a : ℝ) (ha : 0 < a) (x y z : E) :
    queryGaussianDensity a x y z ≤ queryDensityNormalizer (ι := ι) a := by
  rw [queryGaussianDensity_eq_scaled a ha]
  exact mul_le_of_le_one_right (queryDensityNormalizer_pos a ha).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

theorem query_gaussian_eq_withDensity (a : ℝ) (ha : 0 < a) (x y : E) :
    (stdGaussian E).map (fun g => estimateQuery a x y g) =
      (volume : Measure E).withDensity (fun z => ENNReal.ofReal (queryGaussianDensity a x y z)) := by
  have hσ : 0 < Real.sqrt a / queryScale a := div_pos (Real.sqrt_pos.mpr ha) (queryScale_pos ha)
  have h := gaussian_affine_eq_withDensity (Real.sqrt a / queryScale a) hσ
    ((queryScale a)⁻¹ • (x + a • y))
  convert h using 1
  · congr 1
    funext g
    unfold estimateQuery
    module
  · rfl

theorem queryGaussianDensity_pos (a : ℝ) (ha : 0 < a) (x y z : E) :
    0 < queryGaussianDensity a x y z :=
  affineGaussianDensity_pos _ (div_pos (Real.sqrt_pos.mpr ha) (queryScale_pos ha)) _ _

theorem measurable_queryGaussianDensity (a : ℝ) (x : E) :
    Measurable (fun p : E × E => queryGaussianDensity a x p.1 p.2) := by
  unfold queryGaussianDensity affineGaussianDensity
  fun_prop

end SqrtDiffusion.Oracle
