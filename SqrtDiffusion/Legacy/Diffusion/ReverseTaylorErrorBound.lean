import SqrtDiffusion.Legacy.Diffusion.ReverseTaylorCell

/-! # Pointwise bounds for the explicit actual finite-cell error -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]

private theorem bilinear_norm_le {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ}
    {C : ℝ} (hA : ‖A‖≤C) (v w : EuclideanSpace ℝ ι) : ‖A v w‖≤C*‖v‖*‖w‖ := by
  calc
    _ ≤ ‖A v‖*‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖A‖*‖v‖)*‖w‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by gcongr

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

omit [MeasurableSpace H] in
theorem reverseTaylorCellError_abs_le_of_hessian_bound (f : EuclideanSpace ℝ ι → ℝ)
    {C : ℝ} (hC : 0≤C) (hb : ∀ z,‖fderiv ℝ (fderiv ℝ f) z‖≤C)
    (s t : Icc a b) (ω : H × VectorPath a b ι) :
    |reverseTaylorCellError prior hD hm heta hab x f s t ω|≤
      C*(‖reverseDriftIncrement prior hD hm heta hab x s t ω‖^2+
        Real.sqrt (2*eta)*‖reverseDriftIncrement prior hD hm heta hab x s t ω‖*‖brownianVectorIncrement s t ω‖)+
      |Channel.compactTestTaylorRemainder f (reverseHistoryValue prior hD hm heta hab x s ω)
        (reverseHistoryValue prior hD hm heta hab x t ω-reverseHistoryValue prior hD hm heta hab x s ω)| := by
  let A := reverseDriftIncrement prior hD hm heta hab x s t ω
  let B := brownianVectorIncrement s t ω
  let T := fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
  have hAA : |T A A|≤C*‖A‖^2 := by
    have h := bilinear_norm_le (hb (reverseHistoryValue prior hD hm heta hab x s ω)) A A
    simpa only [Real.norm_eq_abs,pow_two,mul_assoc] using h
  have hAB : |T A B+T B A|≤2*C*‖A‖*‖B‖ := by
    have h₁ := bilinear_norm_le (hb (reverseHistoryValue prior hD hm heta hab x s ω)) A B
    have h₂ := bilinear_norm_le (hb (reverseHistoryValue prior hD hm heta hab x s ω)) B A
    rw [Real.norm_eq_abs] at h₁ h₂
    exact (abs_add_le _ _).trans (by nlinarith [h₁,h₂])
  let R := Channel.compactTestTaylorRemainder f (reverseHistoryValue prior hD hm heta hab x s ω)
    (reverseHistoryValue prior hD hm heta hab x t ω-reverseHistoryValue prior hD hm heta hab x s ω)
  rw [reverseTaylorCellError_expansion prior hD hm heta hab x f s t ω]
  change |(1/2:ℝ)*T A A+(Real.sqrt (2*eta)/2)*(T A B+T B A)+R|≤C*(‖A‖^2+Real.sqrt (2*eta)*‖A‖*‖B‖)+|R|
  calc
    _ ≤ |(1/2:ℝ)*T A A|+|(Real.sqrt (2*eta)/2)*(T A B+T B A)|+|R| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = (1/2:ℝ)*|T A A|+(Real.sqrt (2*eta)/2)*|T A B+T B A|+|R| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))]
    _ ≤ (1/2:ℝ)*(C*‖A‖^2)+(Real.sqrt (2*eta)/2)*(2*C*‖A‖*‖B‖)+|R| := by gcongr
    _ ≤ _ := by
      nlinarith [mul_nonneg hC (sq_nonneg ‖A‖)]

omit [MeasurableSpace H] in
theorem reverseTaylorCellError_abs_bound {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ C : ℝ,0≤C ∧ ∀ (s t : Icc a b) (ω : H × VectorPath a b ι),
      |reverseTaylorCellError prior hD hm heta hab x f s t ω|≤
        C*(‖reverseDriftIncrement prior hD hm heta hab x s t ω‖^2+
          Real.sqrt (2*eta)*‖reverseDriftIncrement prior hD hm heta hab x s t ω‖*‖brownianVectorIncrement s t ω‖)+
        |Channel.compactTestTaylorRemainder f (reverseHistoryValue prior hD hm heta hab x s ω)
          (reverseHistoryValue prior hD hm heta hab x t ω-reverseHistoryValue prior hD hm heta hab x s ω)| := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  exact ⟨C₂,h₂,reverseTaylorCellError_abs_le_of_hessian_bound prior hD hm heta hab x f h₂ b₂⟩

end SqrtDiffusion.Diffusion
