import DiffusionLower.Revision20261203.PreprocessingLabeledRealPrior
import Mathlib.MeasureTheory.Measure.Prod

/-! Exact integration of finite label responsibilities against the
actual smoothed public reference. A candidate book incurs its average
payload charge, not the sum of all books' charges. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {r m : ℕ}

theorem realLabel_responsibility_density (c : I → Euc r)
    {t : ℝ} (ht : 0 < t) (z : Euc r) (i : I) :
    smoothedDensity (uniformPhysicalLabelPrior c) t z*denseLabelWeight c t z i=
      (Fintype.card I:ℝ)⁻¹*gaussianKernel r t (z-c i) := by
  let _ := uniformPhysicalLabelPrior_probability c
  have hP := Dense.PhysicalChannel.smoothedDensity_pos (uniformPhysicalLabelPrior c) ht z
  rw [denseLabelWeight_eq_nativeRatio c ht,nativeDensityRatio,smoothedDensity_dirac]
  field_simp [hP.ne']

theorem exact_integrated_label_responsibilities (c : I → Euc r) (μ : Measure (Euc m))
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t)
    (K : I → Euc m → ℝ≥0∞) (hK : ∀ i, Measurable (K i)) :
    (∫⁻ p : Euc r × Euc m, ENNReal.ofReal (smoothedDensity (uniformPhysicalLabelPrior c) t p.1) *
        ENNReal.ofReal (smoothedDensity μ t p.2) *
        ∑ i, ENNReal.ofReal (denseLabelWeight c t p.1 i) * K i p.2
      ∂(volume : Measure (Euc r × Euc m))) =
      (Fintype.card I:ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ x, ENNReal.ofReal (smoothedDensity μ t x)*K i x := by
  let _ := uniformPhysicalLabelPrior_probability c
  let A := fun (i : I) (x : Euc r) => ENNReal.ofReal (gaussianKernel r t (x-c i))
  let B := fun (i : I) (x : Euc m) => ENNReal.ofReal (smoothedDensity μ t x)*K i x
  let W := (Fintype.card I:ℝ≥0∞)⁻¹
  have hAB (i : I) : Measurable (fun p : Euc r × Euc m => W*(A i p.1*B i p.2)) := by
    have hA : Measurable (A i) := by unfold A gaussianKernel; fun_prop
    have hB : Measurable (B i) := by
      unfold B
      exact (((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
        (show Measurable (fun x : Euc m => (t,x)) by fun_prop)).ennreal_ofReal).mul (hK i)
    exact measurable_const.mul ((hA.comp measurable_fst).mul (hB.comp measurable_snd))
  have hPoint (p : Euc r × Euc m) :
      ENNReal.ofReal (smoothedDensity (uniformPhysicalLabelPrior c) t p.1) *
          ENNReal.ofReal (smoothedDensity μ t p.2) *
          (∑ i, ENNReal.ofReal (denseLabelWeight c t p.1 i)*K i p.2) =
        ∑ i, W*(A i p.1*B i p.2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    let h := smoothedDensity (uniformPhysicalLabelPrior c) t p.1
    let g := smoothedDensity μ t p.2
    let w := denseLabelWeight c t p.1 i
    have hh : 0 < h := Dense.PhysicalChannel.smoothedDensity_pos _ ht p.1
    have hN : 0 ≤ ((Fintype.card I:ℝ)⁻¹) := by positivity
    have hg : ENNReal.ofReal (h*w)=W*A i p.1 := by
      have H := realLabel_responsibility_density c ht p.1 i
      change ENNReal.ofReal _=_
      rw [H,ENNReal.ofReal_mul hN]
      simp only [A,W,ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr
        (Fintype.card_pos_iff.mpr ‹Nonempty I›)),ENNReal.ofReal_natCast]
    calc
      _ = (ENNReal.ofReal h*ENNReal.ofReal w)*(ENNReal.ofReal g*K i p.2) := by ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul hh.le,hg]; unfold B; ac_rfl
  simp_rw [hPoint]
  rw [lintegral_finsetSum _ (fun i _ => hAB i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hA : Measurable (A i) := by unfold A gaussianKernel; fun_prop
  have hB : Measurable (B i) := by
    unfold B
    exact (((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
      (show Measurable (fun x : Euc m => (t,x)) by fun_prop)).ennreal_ofReal).mul (hK i)
  change (∫⁻ p : Euc r × Euc m, W*(A i p.1*B i p.2) ∂
    (volume : Measure (Euc r)).prod (volume : Measure (Euc m)))=W*(∫⁻ x, B i x)
  have hAB : Measurable (fun p : Euc r × Euc m => A i p.1*B i p.2) :=
    (hA.comp measurable_fst).mul (hB.comp measurable_snd)
  rw [lintegral_const_mul W hAB,
    lintegral_prod_mul hA.aemeasurable hB.aemeasurable]
  have hA1 : (∫⁻ x, A i x)=1 := lintegral_gaussian_kernel_eq_one ht (c i)
  rw [hA1,one_mul]

end
end DiffusionLower.Revision20261203
