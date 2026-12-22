import SqrtDiffusion.CurrentMatching.PreprocessingPublicModel
import DiffusionLower.Revision20261203.PreprocessingDilationAlgorithm

/-! Known physical/native changes of coordinates on the literal public
triples are measurable inverses. The saved-data transformation adds no seed
or hidden information to the fresh label. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open DiffusionLower DiffusionLower.Revision20261203
variable {d : ℕ} {δ : ℝ}

def physicalQuery (hδ : 0 < δ) (q : PositiveQuery d) : PositiveQuery d :=
  ⟨(δ*q.val.1,Real.sqrt δ • q.val.2),mul_pos hδ q.property⟩

theorem measurable_physicalQuery (hδ : 0 < δ) : Measurable (physicalQuery (d:=d) hδ) :=
  (((measurable_fst.comp measurable_subtype_coe).const_mul δ).prodMk
    ((measurable_snd.comp measurable_subtype_coe).const_smul (Real.sqrt δ))).subtype_mk

theorem native_physicalQuery (hδ : 0 < δ) (q : PositiveQuery d) :
    dilationQuery hδ (physicalQuery hδ q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · change δ*q.val.1/δ = q.val.1
    field_simp [hδ.ne']
  · change (Real.sqrt δ)⁻¹ • (Real.sqrt δ • q.val.2) = q.val.2
    rw [smul_smul,inv_mul_cancel₀ (sqrt_pos.mpr hδ).ne',one_smul]

theorem physical_nativeQuery (hδ : 0 < δ) (q : PositiveQuery d) :
    physicalQuery hδ (dilationQuery hδ q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · change δ*(q.val.1/δ) = q.val.1
    field_simp [hδ.ne']
  · change Real.sqrt δ • ((Real.sqrt δ)⁻¹ • q.val.2) = q.val.2
    rw [smul_smul,mul_inv_cancel₀ (sqrt_pos.mpr hδ).ne',one_smul]

def tripleRescaling (hδ : 0 < δ) : (PositiveQuery d × Euc d) ≃ᵐ (PositiveQuery d × Euc d) where
  toFun := fun p => (physicalQuery hδ p.1,(Real.sqrt δ)⁻¹ • p.2)
  invFun := fun p => (dilationQuery hδ p.1,Real.sqrt δ • p.2)
  left_inv := by
    intro p
    simp only [native_physicalQuery,smul_smul,mul_inv_cancel₀ (sqrt_pos.mpr hδ).ne',one_smul]
  right_inv := by
    intro p
    simp only [physical_nativeQuery,smul_smul,inv_mul_cancel₀ (sqrt_pos.mpr hδ).ne',one_smul]
  measurable_toFun := (measurable_physicalQuery hδ |>.comp measurable_fst).prodMk
    ((measurable_snd : Measurable (fun p : PositiveQuery d × Euc d => p.2)).const_smul ((Real.sqrt δ)⁻¹))
  measurable_invFun := (dilationQuery_measurable hδ |>.comp measurable_fst).prodMk
    ((measurable_snd : Measurable (fun p : PositiveQuery d × Euc d => p.2)).const_smul (Real.sqrt δ))

def savedRescaling (N : ℕ) (hδ : 0 < δ) : Triples d N ≃ᵐ Triples d N where
  toFun := fun h i => tripleRescaling hδ (h i)
  invFun := fun h i => (tripleRescaling hδ).symm (h i)
  left_inv := by intro h; funext i; exact (tripleRescaling hδ).left_inv (h i)
  right_inv := by intro h; funext i; exact (tripleRescaling hδ).right_inv (h i)
  measurable_toFun := Measurable.of_eval fun i => (tripleRescaling hδ).measurable.comp (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i => (tripleRescaling hδ).symm.measurable.comp (measurable_pi_apply i)

end SqrtDiffusion.CurrentMatching.Preprocessing
