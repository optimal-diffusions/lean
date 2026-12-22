import DiffusionLower.CurrentManuscript.PreSmoothingPrograms
import DiffusionLower.Revision20261203.PreprocessingProductFamilyKernels

/-! Exact family-history identities for the literal variance-one query readdressing. -/

noncomputable section
open MeasureTheory
namespace DiffusionLower.CurrentManuscript
open Revision20261203

def productOneShift {d : ℕ} (q : ProductPositiveQuery d) : ProductPositiveQuery d :=
  (⟨1+q.1.val,by change 0<1+q.1.val; have h : 0<q.1.val := q.1.property; linarith⟩,q.2)

theorem productOneShift_measurable {d : ℕ} : Measurable (productOneShift (d:=d)) := by
  exact ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).subtype_mk).prodMk measurable_snd

variable {d N : ℕ} {B Ω Λ T : Type*}
  [MeasurableSpace B] [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]

omit [MeasurableSpace B] in
theorem preSmoothed_product_cost_out (A : OriginalPrep d N Ω T) (F : OriginalFresh d N T Λ)
    (oracle : B → ProductPositiveQuery d → Euc d) (p : ProductFamilyHistory d N B Ω × Λ) :
    productFamilyFreshCost (preSmoothedPrep A) (preSmoothedFresh F) oracle p=
      productFamilyFreshCost A F (fun b q => oracle b (productOneShift q)) p ∧
    productFamilyFreshOut (preSmoothedPrep A) (preSmoothedFresh F) oracle p=
      productFamilyFreshOut A F (fun b q => oracle b (productOneShift q)) p := by
  simp only [productFamilyFreshCost,productFamilyFreshOut,productFamilyFreshArgs,prepToProductQuery,
    freshToProductQuery,preSmoothedPrep,preSmoothedFresh,Algorithm.result_readdress,Algorithm.queryCount_readdress]
  exact ⟨rfl,rfl⟩

omit [MeasurableSpace B] in
theorem preSmoothed_product_off_cost (A : OriginalPrep d N Ω T)
    (oracle : B → ProductPositiveQuery d → Euc d) (p : ProductFamilyHistory d N B Ω) :
    productFamilyOffCost (preSmoothedPrep A) oracle p=
      productFamilyOffCost A (fun b q => oracle b (productOneShift q)) p := by
  simp only [productFamilyOffCost,prepToProductQuery,preSmoothedPrep,Algorithm.queryCount_readdress]
  rfl

end DiffusionLower.CurrentManuscript
