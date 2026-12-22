import DiffusionLower.Revision20261203.PreprocessingLabeledAmbientPrior

/-! Exact differentiation of the physical labeled density ratio. The
label derivative is centered against the true label posterior mean. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {r m : ℕ}

private theorem dirac_memLp_euc (x : Euc r) : MemLp id 2 (Measure.dirac x) := by
  apply MemLp.of_bound (p:=2) measurable_id.aestronglyMeasurable ‖x‖
  simp

private theorem posteriorMean_pointMass (a : Euc r) {t : ℝ} (ht : 0 < t) (z : Euc r) :
    Dense.PhysicalChannel.posteriorMean (Measure.dirac a) t z=a := by
  rw [Dense.Revised.posteriorMean_eq_weighted_integral _ (dirac_memLp_euc a) ht z,
    smoothedDensity_dirac,integral_dirac,smul_smul,
    inv_mul_cancel₀ (gaussianKernel_pos ht _).ne',one_smul]

theorem denseLabelWeight_hasFDerivAt (c : I → Euc r) {t : ℝ} (ht : 0 < t) (j : I) (z : Euc r) :
    HasFDerivAt (fun y => denseLabelWeight c t y j)
      (innerSL ℝ ((denseLabelWeight c t z j/t) •
        (c j-∑ i, denseLabelWeight c t z i • c i))) z := by
  let _ := uniformPhysicalLabelPrior_probability c
  have h := (nativeDensityRatio_hasFDerivAt (uniformPhysicalLabelPrior c)
    (Measure.dirac (c j)) (uniformPhysicalLabelPrior_memLp c) (dirac_memLp_euc _) ht z).const_mul
      ((Fintype.card I:ℝ)⁻¹)
  convert h using 1
  · funext y
    exact denseLabelWeight_eq_nativeRatio c ht j y
  · ext v : 1
    rw [smul_apply,smul_eq_mul,nativeRatioGradient,posteriorMean_pointMass _ ht,
      uniformPhysicalLabel_posteriorMean c ht,denseLabelWeight_eq_nativeRatio c ht]
    simp only [innerSL_apply_apply,real_inner_smul_left]
    ring

theorem denseJointRatio_label_hasFDerivAt (c : I → Euc r) (f : I → Euc m → ℝ)
    {t : ℝ} (ht : 0 < t) (z : Euc r) (x : Euc m) :
    HasFDerivAt (fun y => denseJointRatio c f t y x)
      (innerSL ℝ (denseJointLabelRelativeGradient c f t z x)) z := by
  let a := ∑ i, denseLabelWeight c t z i • c i
  let L := fun i : I => innerSL ℝ ((denseLabelWeight c t z i/t) • (c i-a))
  have hl (i : I) : HasFDerivAt (fun y => denseLabelWeight c t y i*f i x)
      (f i x • L i) z :=
    (denseLabelWeight_hasFDerivAt c ht i z).mul_const (f i x)
  have H := HasFDerivAt.sum (u:=Finset.univ) (fun i _ => hl i)
  unfold denseJointRatio
  convert H using 1
  · funext y
    rw [Finset.sum_apply]
  · ext v : 1
    have hCenter : (∑ i, denseLabelWeight c t z i • (c i-a))=0 := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum_denseLabelWeight,one_smul]
      exact sub_self a
    have hCent : (∑ i, denseLabelWeight c t z i*⟪c i-a,v⟫)=0 := by
      have h := congrArg (fun v0 : Euc r => ⟪v0,v⟫) hCenter
      simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using h
    unfold denseJointLabelRelativeGradient L
    simp only [innerSL_apply_apply,real_inner_smul_left,sum_apply,sum_inner,smul_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    have H (i : I) : t⁻¹*(denseLabelWeight c t z i*((f i x-1)*⟪c i-a,v⟫)) =
        f i x*(denseLabelWeight c t z i/t*⟪c i-a,v⟫) -
          t⁻¹*(denseLabelWeight c t z i*⟪c i-a,v⟫) := by ring
    change (∑ i, t⁻¹*(denseLabelWeight c t z i*((f i x-1)*⟪c i-a,v⟫))) =
      ∑ i, f i x*(denseLabelWeight c t z i/t*⟪c i-a,v⟫)
    calc
      _ = ∑ i, (f i x*(denseLabelWeight c t z i/t*⟪c i-a,v⟫) -
          t⁻¹*(denseLabelWeight c t z i*⟪c i-a,v⟫)) :=
        Finset.sum_congr rfl (fun i _ => H i)
      _ = _ := by
        have h0 : (∑ i, t⁻¹*(denseLabelWeight c t z i*⟪c i-a,v⟫))=0 := by
          rw [← Finset.mul_sum,hCent,mul_zero]
        rw [Finset.sum_sub_distrib,h0,sub_zero]

omit [Nonempty I] in
theorem denseJointRatio_payload_hasFDerivAt (c : I → Euc r)
    (f : I → Euc m → ℝ) (u : I → Euc m → Euc m)
    (t : ℝ) (z : Euc r) (x : Euc m)
    (hf : ∀ i, HasFDerivAt (f i) (innerSL ℝ (u i x)) x) :
    HasFDerivAt (denseJointRatio c f t z) (innerSL ℝ (denseJointPayloadRelativeGradient c u t z x)) x := by
  have H := HasFDerivAt.sum (u:=Finset.univ) (fun i _ => (hf i).const_mul (denseLabelWeight c t z i))
  unfold denseJointRatio
  convert H using 1
  · funext y
    rw [Finset.sum_apply]
  · ext v : 1
    simp only [denseJointPayloadRelativeGradient,innerSL_apply_apply,sum_apply,sum_inner,smul_apply,
      smul_eq_mul,real_inner_smul_left]

end
end DiffusionLower.Revision20261203
