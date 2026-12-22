import DiffusionLower.Revision20261203.PreprocessingLabeledPayloadRegularity
import DiffusionLower.Revision20261203.PreprocessingLabeledLowPointwise
import DiffusionLower.Revision20261203.PreprocessingLabeledAmbientMoment

/-! The raw ambient regularity estimate that survives the manuscript's
physical dilation. The cost is linear in the actual combined dimension,
not in the number of possible label cells. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2100000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

omit [Fintype I] [Nonempty I] in
theorem physical_score_join_norm_le (a : Euc r) (b : Euc m) :
    ‖physical_score_join a b‖≤‖a‖+‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [physical_score_join_norm_sq]
  nlinarith only [mul_nonneg (norm_nonneg a) (norm_nonneg b)]

omit [Fintype I] [Nonempty I] in
theorem physical_split_norm_sub_bounds (y y' : Euc (r+m)) :
    ‖(physicalBlockSplit r m y).1-(physicalBlockSplit r m y').1‖≤‖y-y'‖ ∧
      ‖(physicalBlockSplit r m y).2-(physicalBlockSplit r m y').2‖≤‖y-y'‖ := by
  have h := physicalBlockSplit_norm_sq (y-y')
  rw [map_sub] at h
  change ‖y-y'‖^2=
    ‖(physicalBlockSplit r m y).1-(physicalBlockSplit r m y').1‖^2+
      ‖(physicalBlockSplit r m y).2-(physicalBlockSplit r m y').2‖^2 at h
  constructor <;> apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <;>
    rw [h] <;> nlinarith only [sq_nonneg ‖(physicalBlockSplit r m y).1-(physicalBlockSplit r m y').1‖,
      sq_nonneg ‖(physicalBlockSplit r m y).2-(physicalBlockSplit r m y').2‖]

theorem actual_labeled_raw_spatial_bound (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) {T β K t E C R L : ℝ}
    (hb : 0≤β) (hb' : β≤1/2) (hK : 0<K) (hT : 0<T) (ht : 0<t)
    (hR : 0≤R) (hL : 0≤L) (hC : 0≤C) (hc : ∀ i, ‖c i‖≤C)
    (hD : ∀ i j, ‖c i-c j‖≤R) (ψ ζ : ℝ → ℝ)
    (hψ0 : ∀ w≤1/2, ψ w=0) (hψ : ∀ w, ψ w∈Icc (0:ℝ) 1)
    (hψL : ∀ a b, |ψ a-ψ b|≤L*|a-b|) (hζ : ζ t∈Icc (0:ℝ) 1)
    (y y' : Euc (r+m)) :
    ‖actualLabeledDenseField books c T β K E ψ ζ t y-
      actualLabeledDenseField books c T β K E ψ ζ t y'‖≤
        ((t⁻¹+4*C^2/t^2)+(t⁻¹+(4+Dense.Revised.correctionDerivativeConstant)*m/t^2)+
          2*(L*(R/T))*(2*Real.sqrt m/t))*‖y-y'‖ := by
  let e := physicalBlockSplit r m
  let z := (e y).1
  let z' := (e y').1
  let x := (e y).2
  let x' := (e y').2
  let a := denseLabelReferenceScore c t
  let p := fun z x => (actualLabeledDenseApprox books c T β K E ψ ζ t z x).2
  let A := t⁻¹+4*C^2/t^2
  let B := t⁻¹+(4+Dense.Revised.correctionDerivativeConstant)*m/t^2
  let D := 2*(L*(R/T))*(2*Real.sqrt m/t)
  let _ := uniformPhysicalLabelPrior_probability c
  have hA : 0≤A := by unfold A; positivity
  have hB : 0≤B := by
    unfold B
    have hh := Dense.Revised.correctionDerivativeConstant_pos
    positivity
  have hDR : 0≤D := by unfold D; positivity
  have hSupp : ∀ᵐ w ∂uniformPhysicalLabelPrior c, ‖w‖≤C := by
    unfold uniformPhysicalLabelPrior
    rw [ae_finsetSum_measure_iff]
    intro i _
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact hc i
  have hA' : ‖a z-a z'‖≤A*‖z-z'‖ := by
    have h := norm_sub_exactPhysicalScore_le (uniformPhysicalLabelPrior c) hC ht hSupp z z'
    rwa [actual_label_reference_score c ht,actual_label_reference_score c ht] at h
  have hPay : ‖p z x-p z' x'‖≤B*‖x-x'‖+D*‖z-z'‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p z x') _).trans ?_
    exact add_le_add (actual_labeled_payload_spatial_x hm hM books c T hb hb' hK ht ψ ζ hψ0 hψ hζ z x x')
      (actual_labeled_payload_spatial_z hm hM books c hb hb' hT ht hR hD hL ψ ζ hψ0 hψL hζ z z' x')
  have hSplit := physical_split_norm_sub_bounds y y'
  change ‖physical_score_join (a z) (p z x)-physical_score_join (a z') (p z' x')‖≤_
  rw [physical_score_join_sub]
  calc
    _ ≤ ‖a z-a z'‖+‖p z x-p z' x'‖ := physical_score_join_norm_le _ _
    _ ≤ A*‖z-z'‖+(B*‖x-x'‖+D*‖z-z'‖) := add_le_add hA' hPay
    _ ≤ A*‖y-y'‖+(B*‖y-y'‖+D*‖y-y'‖) := add_le_add
      (mul_le_mul_of_nonneg_left hSplit.1 hA)
      (add_le_add (mul_le_mul_of_nonneg_left hSplit.2 hB) (mul_le_mul_of_nonneg_left hSplit.1 hDR))
    _ = _ := by change _=(A+B+D)*‖y-y'‖; ring

end
end DiffusionLower.Revision20261203
