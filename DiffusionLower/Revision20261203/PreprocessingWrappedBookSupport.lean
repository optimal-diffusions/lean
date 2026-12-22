import DiffusionLower.Revision20261203.PreprocessingWrappedPrivateVisibility

/-! The actual retained local law is supported on the joint threshold
interval and the original literal continuum event. No finite-mesh
condition is substituted in proofs about the physical field. -/
open MeasureTheory ProbabilityTheory Set Real
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3300000
variable {m k : ℕ}

def wrappedPrivateBookGood (n : Fin k → ℕ) (ell v T θ lo hi : ℝ) (p : WrappedPrivateBook m n) : Prop :=
  p.2.1∈Icc lo hi ∧ p.2.2∈originalWrappedRetentionEvent ell v T θ m (n p.1)

theorem wrapped_private_book_support (n : Fin k → ℕ)
    {ell v T θ lo hi : ℝ} (hl : 0<ell) (hInt : lo<hi)
    (hH : ∀ i, (1/2:ℝ≥0∞) ≤ (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n i))
      (originalWrappedRetentionEvent ell v T θ m (n i)))
    (hE : ∀ i, MeasurableSet (originalWrappedRetentionEvent ell v T θ m (n i))) :
    ∀ᵐ p ∂(wrappedPrivateBookLaw n ell v T θ lo hi : Measure (WrappedPrivateBook m n)),
      wrappedPrivateBookGood n ell v T θ lo hi p := by
  let μ := wrappedUniformThresholdLaw lo hi
  let E := fun i => originalWrappedRetentionEvent ell v T θ m (n i)
  let ν := fun i => retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n i)) (E i)
  let _ : IsProbabilityMeasure μ := wrappedUniformThresholdLaw_probability hInt
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ (i : Fin k) : IsProbabilityMeasure (ν i) := retainedBookLaw_probability _ _
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1/2) (hH i))) (measure_ne_top _ _)
  let Good := {p : WrappedPrivateBook m n | wrappedPrivateBookGood n ell v T θ lo hi p}
  have hGood : MeasurableSet Good := by
    change @MeasurableSet _ (⨅ i : Fin k, MeasurableSpace.map (Sigma.mk i) inferInstance) Good
    apply MeasurableSpace.measurableSet_iInf.2
    intro i
    change MeasurableSet (Prod.fst ⁻¹' Icc lo hi ∩ Prod.snd ⁻¹' E i)
    exact (measurableSet_Icc.preimage measurable_fst).inter ((hE i).preimage measurable_snd)
  rw [ae_iff]
  change wrappedPrivateBookLaw n ell v T θ lo hi Goodᶜ=0
  unfold wrappedPrivateBookLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.map_apply (wrapped_measurable_sigma_section i) hGood.compl]
  have hL : μ (Icc lo hi)ᶜ=0 := by
    unfold μ wrappedUniformThresholdLaw retainedBookLaw
    rw [Measure.smul_apply,Measure.restrict_apply' measurableSet_Icc,compl_inter_self,measure_empty,smul_zero]
  have hR : ν i (E i)ᶜ=0 := by
    unfold ν retainedBookLaw
    rw [Measure.smul_apply,Measure.restrict_apply' (hE i),compl_inter_self,measure_empty,smul_zero]
  have hAux : (μ.prod (ν i)) (Prod.fst ⁻¹' (Icc lo hi)ᶜ ∪ Prod.snd ⁻¹' (E i)ᶜ)=0 := by
    apply le_antisymm _ zero_le
    refine (measure_union_le _ _).trans ?_
    have h1 : Prod.fst ⁻¹' (Icc lo hi)ᶜ = (Icc lo hi)ᶜ ×ˢ (univ : Set (Fin (n i) → Fin m → ℝ)) := by
      ext p; simp only [mem_preimage,mem_prod,mem_univ,and_true]
    have h2 : Prod.snd ⁻¹' (E i)ᶜ = (univ : Set ℝ) ×ˢ (E i)ᶜ := by
      ext p; simp only [mem_preimage,mem_prod,mem_univ,true_and]
    rw [h1,h2,Measure.prod_prod,Measure.prod_prod,hL,hR,zero_mul,mul_zero,add_zero]
  have hEq : (Sigma.mk (β:=fun j : Fin k => ℝ × (Fin (n j) → Fin m → ℝ)) i) ⁻¹' Goodᶜ =
      Prod.fst ⁻¹' (Icc lo hi)ᶜ ∪ Prod.snd ⁻¹' (E i)ᶜ := by
    ext p
    simp only [Good,mem_preimage,mem_compl_iff,mem_ofPred_eq,wrappedPrivateBookGood,
      mem_union,not_and_or,E]
  change (k:ℝ≥0∞)⁻¹ * (μ.prod (ν i)) ((Sigma.mk (β:=fun j : Fin k => ℝ × (Fin (n j) → Fin m → ℝ)) i) ⁻¹' Goodᶜ) = 0
  rw [hEq,hAux,mul_zero]

end
end DiffusionLower.Revision20261203
