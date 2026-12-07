import SqrtDiffusion.Algorithm.V3CorrectorPicardDeviation
import SqrtDiffusion.Algorithm.Execution.CorrectorGaussianReference

/-!
# Algebra of the guiding trajectory for the coarse stored curve (v3 `prop:remaining-drift`, Steps 2, 3, 5)

With `Z^P = Z^E + F` (cache `m`), `Z^G(s+τ) = Z^P(s+τ) - (1-e^{-ητ})(z-m)`, the identities of the proof:

* `(1+η) m̂^G_{s+τ} = (1+η)e^τ m + Ḟ(τ) + ηF(τ)` (Step 5);
* the anchor of the Gaussian observation (Step 2):
  `β_τ = e^{(1-η)τ} m + (b F(τ) - F((1-η)τ))/a`, `b = e^{ητ}`, `a = b²-1`;
* the nodal difference: `Ż^P(u_τ^-) - e^{-ητ} m̂^G_{s+τ} = Ḟ(u_τ^-) - q (Ḟ(τ) + ηF(τ))`,
  `q = e^{-ητ}/(1+η)`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set MeasureTheory

universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h η : ℝ)

theorem coarseStoredEval_eq_euler_add (z m : E) (stored : CoarseStored J ι) (u : ℝ) :
    coarseStoredEval hJ s h z m stored u =
      z + (Real.exp (u - s) - 1) • m + coarseCorrection hJ s h z m stored u := by
  simp only [coarseCorrection, directEulerCurve]
  abel

/-- `(1+η) m̂^G_{s+τ} = (1+η) e^τ m + Ḟ(τ) + ηF(τ)`. -/
theorem guidingMean_identity (hη : 0 < η) (z m : E) (stored : CoarseStored J ι) (τ : ℝ) :
    (1 + η) • correctorGuidingMean hJ s h η z m (.inr stored) (s + τ) =
      ((1 + η) * Real.exp τ) • m + coarseCorrectionDerivative hJ s h stored (s + τ) +
        η • coarseCorrection hJ s h z m stored (s + τ) := by
  have h1 : (1 + η) ≠ 0 := by positivity
  rw [correctorGuidingMean, smul_smul, mul_inv_cancel₀ h1, one_smul]
  have e1 : correctorGuideDerivative hJ s h η z m (.inr stored) (s + τ) =
      Real.exp τ • m + coarseCorrectionDerivative hJ s h stored (s + τ) -
        (η * Real.exp (-η * τ)) • (z - m) := by
    simp only [correctorGuideDerivative, correctorStoredDerivative, Sum.elim_inr,
      coarseStoredDerivative_eq_euler_add, add_sub_cancel_left]
  have e2 : correctorGuide hJ s h η z m (.inr stored) (s + τ) =
      z + (Real.exp τ - 1) • m + coarseCorrection hJ s h z m stored (s + τ) -
        (1 - Real.exp (-η * τ)) • (z - m) := by
    simp only [correctorGuide, correctorStoredEval, Sum.elim_inr, coarseStoredEval_eq_euler_add,
      add_sub_cancel_left]
  rw [e1, e2]
  module


theorem correctorReferencePrecision_eq (τ : ℝ) :
    correctorReferencePrecision η τ = Real.exp (η * τ) * Real.exp (η * τ) - 1 := by
  unfold correctorReferencePrecision
  rw [← Real.exp_add]; ring_nf

/-- The anchor of the Gaussian observation (Step 2): `β_τ = e^{λτ} m + (bF(τ) - F(λτ))/a`. -/
theorem referenceAnchor_identity (hη : 0 < η) {τ : ℝ} (hτ : 0 < τ) (z m : E)
    (stored : CoarseStored J ι) :
    correctorReferenceAnchor hJ s h η z m (.inr stored) τ =
      Real.exp ((1 - η) * τ) • m + (correctorReferencePrecision η τ)⁻¹ •
        (Real.exp (η * τ) • coarseCorrection hJ s h z m stored (s + τ) -
          coarseCorrection hJ s h z m stored (s + (1 - η) * τ)) := by
  have ha : correctorReferencePrecision η τ ≠ 0 :=
    (correctorReferencePrecision_pos hη hτ).ne'
  have e2 : correctorGuide hJ s h η z m (.inr stored) (s + τ) =
      z + (Real.exp τ - 1) • m + coarseCorrection hJ s h z m stored (s + τ) -
        (1 - Real.exp (-η * τ)) • (z - m) := by
    simp only [correctorGuide, correctorStoredEval, Sum.elim_inr, coarseStoredEval_eq_euler_add,
      add_sub_cancel_left]
  have e3 : correctorStoredEval hJ s h z m (.inr stored) (s + (1 - η) * τ) =
      z + (Real.exp ((1 - η) * τ) - 1) • m +
        coarseCorrection hJ s h z m stored (s + (1 - η) * τ) := by
    simp only [correctorStoredEval, Sum.elim_inr, coarseStoredEval_eq_euler_add,
      add_sub_cancel_left]
  have hb : Real.exp (η * τ) ≠ 0 := (Real.exp_pos _).ne'
  have eτ : Real.exp τ = Real.exp ((1 - η) * τ) * Real.exp (η * τ) := by
    rw [← Real.exp_add]; ring_nf
  have eneg : Real.exp (-η * τ) = (Real.exp (η * τ))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  unfold correctorReferenceAnchor
  rw [e2, e3, eτ, eneg, correctorReferencePrecision_eq]
  set b := Real.exp (η * τ) with hbdef
  set ℓ := Real.exp ((1 - η) * τ) with hℓ
  set Fτ := coarseCorrection hJ s h z m stored (s + τ)
  set Fl := coarseCorrection hJ s h z m stored (s + (1 - η) * τ)
  have hW : b • (z + (ℓ * b - 1) • m + Fτ - (1 - b⁻¹) • (z - m)) -
      (z + (ℓ - 1) • m + Fl) = (b * b - 1) • (ℓ • m) + (b • Fτ - Fl) := by
    match_scalars <;> field_simp <;> ring
  have hba : (b * b - 1) ≠ 0 := by
    rw [← correctorReferencePrecision_eq]; exact ha
  rw [hW, smul_add, smul_smul, inv_mul_cancel₀ hba, one_smul]

end SqrtDiffusion.Algorithm.Execution
