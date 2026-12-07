import DiffusionLower.Main.RevisedPaddingReduction
import DiffusionLower.Dense.RevisedRegularClass
import DiffusionLower.SquareRoot.RevisedWitnessRestriction

/-! The actual both-score intrinsic class contains every padded hard input. -/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.RevisedPadding
noncomputable section

variable {m d : ℕ} {D δ esc : ℝ}

theorem ae_norm_dilate {ν : Measure (Euc m)} (hδ : 0 < δ)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt m) :
    ∀ᵐ y ∂Cloud.dilate (Real.sqrt δ) ν, ‖y‖ ≤ Real.sqrt (δ*(m:ℝ)) := by
  unfold Cloud.dilate
  apply (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).2
  filter_upwards [hν] with y hy
  rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_mul hδ.le]
  exact mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _)

theorem fits_literalSign (hm : 0 < m) (hδ : 0 < δ) (hδ' : δ ≤ 1) (b : Bool) :
    fitsBall (literalSignInput (esc:=esc) hm (show (1:ℝ) ≤ m by exact_mod_cast hm) hδ hδ' b) := by
  change ∀ᵐ y ∂Measure.dirac (literalSignPoint hm δ b), ‖y‖ ≤ Real.sqrt (δ*(m:ℝ))
  apply (ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)).2
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rw [norm_literalSignPoint_sq hm hδ.le, Real.sq_sqrt (by positivity)]
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

theorem local_both_mono {C C' : ℝ} (hδ : 0 < δ) (hC : C ≤ C') {I : Input m m δ esc}
    (hI : I ∈ revisedBothScoresClass m m δ esc C) :
    I ∈ revisedBothScoresClass m m δ esc C' := by
  have hB : C*(m:ℝ)/δ ≤ C'*(m:ℝ)/δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)) hδ.le
  refine ⟨⟨hI.1.1,fun t ht x y => ?_⟩,fun t ht x y => ?_⟩
  · exact (hI.1.2 t ht x y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  · exact (hI.2 t ht x y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

variable (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ' : δ ≤ 1)
  (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D)

theorem mem_pullback_both {C : ℝ} (hC : 1 ≤ C) {I : Input m m δ esc}
    (hI : fitsBall I) (hlocal : I ∈ revisedBothScoresClass m m δ esc C) :
    I ∈ pullbackClass hmd hm hδ hδ' hD hmD (intrinsicBothScoresClass d D δ esc C) :=
  ⟨hI,paddedInput_mem_both hmd hm hδ hδ' hD hmD I hI hC hlocal⟩

theorem mem_pullback_sign {C : ℝ} (hC : 1 ≤ C) (b : Bool) :
    literalSignInput (esc:=esc) hm (show (1:ℝ) ≤ m by exact_mod_cast hm) hδ hδ' b ∈
      pullbackClass hmd hm hδ hδ' hD hmD (intrinsicBothScoresClass d D δ esc C) :=
  mem_pullback_both hmd hm hδ hδ' hD hmD hC (fits_literalSign hm hδ hδ' b)
    (literalSignInput_mem_revisedBothScoresClass hm (by exact_mod_cast hm) hδ hδ' hC b)

theorem mem_pullback_denseRef {C : ℝ} (hC : 1 ≤ C) (hC' : Dense.Revised.denseSpatialConstant ≤ C) :
    Dense.Revised.referenceInput (esc:=esc) hm hδ hδ' ∈
      pullbackClass hmd hm hδ hδ' hD hmD (intrinsicBothScoresClass d D δ esc C) :=
  mem_pullback_both hmd hm hδ hδ' hD hmD hC
    (ae_norm_dilate hδ (Cloud.Revised.ae_norm_reference_le m))
    (local_both_mono hδ hC' (Dense.Revised.referenceInput_mem_revisedBothScoresClass hm hδ hδ'))

theorem mem_pullback_dense {M : ℕ} (hM : 1 ≤ M) (book : Dense.Revised.Book m M)
    {β K A₀ C : ℝ} (hC : 1 ≤ C) (hC' : Dense.Revised.denseSpatialConstant ≤ C)
    (hβ : 0 < β) (hβ' : β ≤ 1/2) (hK : 1 ≤ K) (hA₀ : 0 < A₀)
    (hScore : 2*Dense.Revised.budget m A₀ β K ≤ esc^2) :
    Dense.Revised.denseInput hm hM book hδ hδ' hβ hβ' hK hA₀ hScore ∈
      pullbackClass hmd hm hδ hδ' hD hmD (intrinsicBothScoresClass d D δ esc C) :=
  mem_pullback_both hmd hm hδ hδ' hD hmD hC
    (ae_norm_dilate hδ (Dense.Revised.ae_norm_prior_le book β))
    (local_both_mono hδ hC' (Dense.Revised.denseInput_mem_revisedBothScoresClass
      hm hM book hδ hδ' hβ hβ' hK hA₀ hScore))

theorem mem_pullback_sparseRef {C M : ℝ} (hC : 1 ≤ C) (hMC : 14+40*M ≤ C) (hM : 0 ≤ M)
    (he : 0 ≤ esc) : SquareRoot.Revised.referenceInput (show 1 ≤ m from hm) hδ hδ' he ∈
      pullbackClass hmd hm hδ hδ' hD hmD (intrinsicBothScoresClass d D δ esc C) := by
  have h := SquareRoot.Revised.referenceInput_strongClass (show 1 ≤ m from hm) hδ hδ' he
    (show 5 ≤ 14+40*M by linarith)
  exact mem_pullback_both hmd hm hδ hδ' hD hmD hC
    (ae_norm_dilate hδ (Cloud.Revised.ae_norm_reference_le m)) (local_both_mono hδ hMC h.2)

theorem mem_pullback_sparse {C M κ w : ℝ} (hC : 1 ≤ C) (hMC : 14+40*M ≤ C) (hM : 0 ≤ M)
    (hχ : ∀ y, |deriv Dense.cutoff y| ≤ M) (he : 0 < esc) (hw : 0 ≤ w)
    (book : SquareRoot.Revised.Hidden m κ w) :
    SquareRoot.Revised.hiddenInput (show 1 ≤ m from hm) hw hδ hδ' he book ∈
      pullbackClass hmd hm hδ hδ' hD hmD (intrinsicBothScoresClass d D δ esc C) := by
  have h := SquareRoot.Revised.hiddenInput_strongClass (show 1 ≤ m from hm) hw hδ hδ' he book hM hχ
  exact mem_pullback_both hmd hm hδ hδ' hD hmD hC
    (ae_norm_dilate hδ (SquareRoot.Revised.ae_norm_mixturePrior_le book.2))
    (local_both_mono hδ hMC h.2)

end
end DiffusionLower.RevisedPadding
