import SqrtDiffusion.Legacy.Diffusion.ReverseMeshExpectation
import SqrtDiffusion.Legacy.Diffusion.ReverseTaylorErrorBound
import SqrtDiffusion.Legacy.Diffusion.ReverseTaylorRemainderLimit

/-! # The actual total finite-cell Taylor error vanishes -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

omit [MeasurableSpace H] in
theorem reverseDyadicTaylorError_abs_le_of_hessian_bound (f : EuclideanSpace ℝ ι → ℝ)
    {C : ℝ} (hC : 0≤C) (hb : ∀ z,‖fderiv ℝ (fderiv ℝ f) z‖≤C)
    (s t : Icc a b) (hst : s≤t) (n : ℕ) (ω : H × VectorPath a b ι) :
    |reverseDyadicTaylorError prior hD hm heta hab x f s t hst n ω|≤
      C*(reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω+
        Real.sqrt (2*eta)*reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n ω)+
      reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n ω := by
  calc
    _ ≤ ∑ k : Fin (2^n),|reverseTaylorCellError prior hD hm heta hab x f
        (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω| := by
      simpa only [reverseDyadicTaylorError,Real.norm_eq_abs] using norm_sum_le
        (Finset.univ : Finset (Fin (2^n))) (fun k => reverseTaylorCellError prior hD hm heta hab x f
          (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω)
    _ ≤ ∑ k : Fin (2^n),(C*(‖reverseDriftIncrement prior hD hm heta hab x
        (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω‖^2+
        Real.sqrt (2*eta)*‖reverseDriftIncrement prior hD hm heta hab x
          (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω‖*
          ‖brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω‖)+
        |Channel.compactTestTaylorRemainder f
          (reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc) ω)
          (reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.succ) ω-
            reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc) ω)|) :=
      Finset.sum_le_sum (fun _ _ => reverseTaylorCellError_abs_le_of_hessian_bound prior hD hm heta hab x f hC hb _ _ ω)
    _ = _ := by
      rw [reverseDyadicDriftEnergy_eq_sum prior hD hm heta hab x s t hst n]
      simp only [reverseDyadicMixedEnergy,reverseDyadicTaylorNorm,Finset.sum_add_distrib,
        Finset.mul_sum,mul_add,mul_assoc]

variable (μ : Measure H) [IsProbabilityMeasure μ]
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

theorem tendsto_integral_reverseDyadicTaylorError (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (s t : Icc a b) (hst : s≤t) :
    Tendsto (fun n => ∫ ω,reverseDyadicTaylorError prior hD hm heta hab x f s t hst n ω
      ∂μ.prod (vectorPathLaw hab ι)) atTop (𝓝 0) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hu (n : ℕ) : ‖∫ ω,reverseDyadicTaylorError prior hD hm heta hab x f s t hst n ω
      ∂μ.prod (vectorPathLaw hab ι)‖ ≤
      C₂*((∫ ω,reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω ∂μ.prod (vectorPathLaw hab ι))+
        Real.sqrt (2*eta)*(∫ ω,reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n ω ∂μ.prod (vectorPathLaw hab ι)))+
      (∫ ω,reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n ω ∂μ.prod (vectorPathLaw hab ι)) := by
    have hA := integrable_reverseDyadicDriftEnergy prior hD hm heta hab x μ hx hx2 s t hst n
    have hM := integrable_reverseDyadicMixedEnergy prior hD hm heta hab x μ hx hx2 s t hst n
    have hR := integrable_reverseDyadicTaylorNorm prior hD hm heta hab x μ hf hc hx hx2 s t hst n
    apply (norm_integral_le_integral_norm _).trans
    have hAM : Integrable (fun ω => reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω+
        Real.sqrt (2*eta)*reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n ω)
        (μ.prod (vectorPathLaw hab ι)) := hA.add (hM.const_mul _)
    have hCM := hAM.const_mul C₂
    have he := integral_mono
      (integrable_reverseDyadicTaylorError prior hD hm heta hab x μ hf hc hx hx2 s t hst n).norm
      (hCM.add hR)
      (fun ω => by simpa only [Real.norm_eq_abs,Pi.add_apply] using
        reverseDyadicTaylorError_abs_le_of_hessian_bound prior hD hm heta hab x f h₂ b₂ s t hst n ω)
    change (∫ ω,‖reverseDyadicTaylorError prior hD hm heta hab x f s t hst n ω‖ ∂μ.prod (vectorPathLaw hab ι))≤
      ∫ ω,C₂*(reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω+
        Real.sqrt (2*eta)*reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n ω)+
        reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n ω ∂μ.prod (vectorPathLaw hab ι) at he
    rw [integral_add hCM hR,integral_const_mul,integral_add hA (hM.const_mul _),integral_const_mul] at he
    exact he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hu
  have hA := tendsto_integral_reverseDyadicDriftEnergy prior hD hm heta hab x μ hx hx2 s t hst
  have hM := tendsto_integral_reverseDyadicMixedEnergy prior hD hm heta hab x μ hx hx2 s t hst
  have hR := tendsto_integral_reverseDyadicTaylorNorm prior hD hm heta hab x μ hf hc hx hx2 s t hst
  simpa only [mul_zero,zero_add,add_zero] using ((hA.add (hM.const_mul (Real.sqrt (2*eta)))).const_mul C₂).add hR

end SqrtDiffusion.Diffusion
