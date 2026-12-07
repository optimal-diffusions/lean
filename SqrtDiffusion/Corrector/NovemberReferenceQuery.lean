import SqrtDiffusion.Corrector.RemainingDriftAlgebra
import SqrtDiffusion.Oracle.EstimateLikelihood

/-! Exact algebra identifying one reference Gaussian marginal with the
Gaussian observation of the lagged causal predictor point. -/

noncomputable section
namespace SqrtDiffusion.Corrector.November

open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Oracle

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def gaussianReferenceMean (η τ : ℝ) (z cache displacement : E) : E :=
  Real.exp (-η*τ) • z + (Real.exp τ - Real.exp (-η*τ)) • cache +
    Real.exp (-η*τ) • displacement

def referenceTilt (η τ : ℝ) : ℝ := Real.exp (2*η*τ)-1

theorem referenceTilt_nonneg {η τ : ℝ} (hη : 0 ≤ η) (hτ : 0 ≤ τ) :
    0 ≤ referenceTilt η τ := by
  have h : 0 ≤ 2*η*τ := by positivity
  have hE : 1 ≤ Real.exp (2*η*τ) := by simpa using Real.exp_le_exp.mpr h
  exact sub_nonneg.mpr hE

theorem referenceTilt_scale (η τ : ℝ) :
    queryScale (referenceTilt η τ) = Real.exp (η*τ) := by
  have he : 1+referenceTilt η τ = (Real.exp (η*τ))^2 := by
    unfold referenceTilt
    rw [pow_two, ← Real.exp_add]
    rw [show η*τ+η*τ = 2*η*τ by ring]
    ring
  unfold queryScale
  rw [he, Real.sqrt_sq (Real.exp_nonneg _)]

theorem referenceGaussianStdDev (η τ : ℝ) (hη : 0 ≤ η) (hτ : 0 ≤ τ) :
    Real.sqrt (1-Real.exp (-2*η*τ)) =
      (Real.exp (η*τ))⁻¹*Real.sqrt (referenceTilt η τ) := by
  have hnorm : 0 ≤ 1-Real.exp (-2*η*τ) := by
    have h : -2*η*τ ≤ 0 := by nlinarith [mul_nonneg hη hτ]
    have he := Real.exp_le_exp.mpr h
    simpa using sub_nonneg.mpr he
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.exp_nonneg _))
    (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt hnorm,mul_pow,Real.sq_sqrt (referenceTilt_nonneg hη hτ),inv_pow]
  have he : (Real.exp (η*τ))^2 = Real.exp (2*η*τ) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hi : Real.exp (-2*η*τ) = (Real.exp (2*η*τ))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [he,hi,referenceTilt]
  field_simp

omit [Fintype ι] in
/-- Identity b*Z_G = Z_P(v) + a times the rescaled cache. -/
theorem reference_mean_scaled (η τ : ℝ) (z cache displacement : E) :
    let v := lag η τ
    let a := referenceTilt η τ
    Real.exp (η*τ) • gaussianReferenceMean η τ z cache displacement =
      (z + (Real.exp v-1) • cache + displacement) + a • (Real.exp v • cache) := by
  dsimp only
  have hinv : Real.exp (η*τ)*Real.exp (-η*τ) = 1 := by
    rw [← Real.exp_add,show η*τ+(-η)*τ=0 by ring,Real.exp_zero]
  have htime : Real.exp (η*τ)*Real.exp τ =
      Real.exp (2*η*τ)*Real.exp (lag η τ) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    unfold lag
    ring
  unfold gaussianReferenceMean referenceTilt
  simp only [smul_add,smul_smul,mul_sub,hinv,one_smul,htime]
  module

omit [Fintype ι] in
/-- The actual affine Gaussian from the reference weak law is the source
query observation, for each value of the standard Gaussian. -/
theorem referenceGaussian_eq_query (η τ : ℝ) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (z cache displacement noise : E) :
    let v := lag η τ
    let x := z + (Real.exp v-1) • cache + displacement
    gaussianReferenceMean η τ z cache displacement +
      Real.sqrt (1-Real.exp (-2*η*τ)) • noise =
      estimateQuery (referenceTilt η τ) x (Real.exp v • cache) noise := by
  dsimp only
  unfold estimateQuery
  rw [referenceTilt_scale, referenceGaussianStdDev η τ hη hτ,smul_add,
    ← reference_mean_scaled η τ z cache displacement,smul_smul,smul_smul,
    inv_mul_cancel₀ (Real.exp_pos _).ne',one_smul]

end SqrtDiffusion.Corrector.November
