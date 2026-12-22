import SqrtDiffusion.CurrentMatching.ExactLinearOracleCompiler

/-! Arbitrary nonempty finite row alphabets compile at their exact
cardinality, with no extra scalar read for committing the result. -/
noncomputable section
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.ExactLinear
open DiffusionLower DiffusionLower.Revision20261203
variable {M : ℕ} {Q R I : Type*} [MeasurableSpace Q] [MeasurableSpace R] [Fintype I] [Nonempty I]

def rowEquiv (I : Type*) [Fintype I] [Nonempty I] : Fin (Fintype.card I-1+1) ≃ I :=
  (finCongr (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr inferInstance))).trans (Fintype.equivFin I).symm

def ofFinite (row : I → Q → Euc M) (recover : Q × (I → ℝ) → R)
    (hr : ∀ i, Measurable (row i)) (hf : Measurable recover) : ScalarOracle M Q R (Fintype.card I-1) := by
  refine ⟨fun i q => row (rowEquiv I i) q,
    fun p => recover (p.1,fun i => p.2 ((rowEquiv I).symm i)),fun i => hr _,?_⟩
  exact hf.comp (measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd))

theorem ofFinite_field (row : I → Q → Euc M) (recover : Q × (I → ℝ) → R)
    (hr : ∀ i, Measurable (row i)) (hf : Measurable recover) (u : Euc M) (q : Q) :
    (ofFinite row recover hr hf).field u q = recover (q,fun i => ⟪row i q,u⟫) := by
  simp only [ScalarOracle.field,ofFinite,Equiv.apply_symm_apply]

theorem ofFinite_schedule_length {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    (A : Algorithm Ω Q R O) (row : I → Q → Euc M) (recover : Q × (I → ℝ) → R)
    (hr : ∀ i, Measurable (row i)) (hf : Measurable recover) (N : ℕ) :
    (schedule A (ofFinite row recover hr hf) N).length = Fintype.card I*N := by
  rw [schedule_length,Nat.sub_add_cancel (Fintype.card_pos_iff.mpr inferInstance)]

end SqrtDiffusion.CurrentMatching.ExactLinear
