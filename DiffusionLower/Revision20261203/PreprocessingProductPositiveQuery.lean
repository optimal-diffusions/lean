import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingGuarantees

/-! Exact readdressing between the two literal models for a positive
variance and Euclidean query point. No boundary or virtual queries. -/
open MeasureTheory Set
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 500000

abbrev ProductPositiveQuery (d : ℕ) := Ioi (0:ℝ) × Euc d

def positiveQueryProduct (d : ℕ) : PositiveQuery d ≃ᵐ ProductPositiveQuery d where
  toFun q := (⟨q.val.1,q.property⟩,q.val.2)
  invFun q := ⟨(q.1.val,q.2),q.1.property⟩
  left_inv _q := Subtype.ext (Prod.eta _)
  right_inv _q := Prod.ext (Subtype.ext rfl) rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe)
  measurable_invFun := ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).subtype_mk

def productPositiveField {d : ℕ} (f : ProductPositiveQuery d → Euc d) : Field d :=
  Field.ofPositive (f ∘ positiveQueryProduct d)

theorem productPositiveField_positiveOracle {d : ℕ} (f : ProductPositiveQuery d → Euc d) :
    (fun q : PositiveQuery d => productPositiveField f q.val.1 q.val.2)=f ∘ positiveQueryProduct d :=
  funext (Field.ofPositive_apply (f ∘ positiveQueryProduct d))

theorem productPositiveField_measurable {d : ℕ} {f : ProductPositiveQuery d → Euc d}
    (hf : Measurable f) : Measurable (productPositiveField f).onQueries :=
  Field.measurable_ofPositive (hf.comp (positiveQueryProduct d).measurable)

variable {d N : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def prepToProductQuery (A : OriginalPrep d N Ω S) :
    Algorithm (PairData d N × Ω) (ProductPositiveQuery d) (Euc d) S :=
  A.readdress (positiveQueryProduct d) (positiveQueryProduct d).measurable

def freshToProductQuery (F : OriginalFresh d N S Λ) :
    Algorithm ((PairData d N × S) × Λ) (ProductPositiveQuery d) (Euc d) (Euc d) :=
  F.readdress (positiveQueryProduct d) (positiveQueryProduct d).measurable

theorem productQuery_counts_and_output (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (f : ProductPositiveQuery d → Euc d) (u : PairData d N × Ω) (l : Λ) :
    let o := f ∘ positiveQueryProduct d
    let S₀ := A.result o u
    let S₁ := (prepToProductQuery A).result f u
    S₁=S₀ ∧
    (prepToProductQuery A).queryCount f u=A.queryCount o u ∧
    (freshToProductQuery F).queryCount f ((u.1,S₁),l)=F.queryCount o ((u.1,S₀),l) ∧
    (freshToProductQuery F).result f ((u.1,S₁),l)=F.result o ((u.1,S₀),l) :=
  ⟨rfl,rfl,rfl,rfl⟩

end
end DiffusionLower.Revision20261203
