import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferRisk
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferUncut
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferKernel
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLHeatChain
import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore

/-! CCDR v2 Proposition F.2 on the paper's literal uncut physical row.
The conditional kernel is the true heat Bayes joint's disintegration; its
two score risks are under the actual hot and cold physical marginals. -/
noncomputable section
set_option maxHeartbeats 3000000
open MeasureTheory ProbabilityTheory InformationTheory SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Simulation
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem uncutPhysicalFORSKernel_eq_pointwise (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (u v : ℝ) (y : V) :
    uncutPhysicalFORSKernel score hs (u,v) y = physicalFORSPointwiseLaw 1 u v score y := by
  exact uncutPhysicalFORSRow_eq_tilted score hs (u,v) y

private theorem physicalFORSRawRisk_exact (π : Measure V) [IsProbabilityMeasure π]
    (score : ℝ → V → V) (u : ℝ) :
    physicalFORSRawRisk u (exactVarianceScore π) score (Oracle.physicalOutputLaw π u) =
      PaperPhysicalInput.forsRawLoss π score u := by
  simp only [physicalFORSRawRisk,physicalFORSRawError,PaperPhysicalInput.forsRawLoss,
    exactVarianceScore_at_time]

set_option maxHeartbeats 4700000 in
/-- Proposition F.2 (Eq. 40) with explicit absolute constants. The actual
raw-score field is only measurable, and the theorem holds even if the
upper budget is infinite. The exact score is the one of the physical
heat marginal, with no additional replacement of the real algorithm. -/
theorem heatRowKL_score_transfer (π : Measure V) [IsProbabilityMeasure π]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (u v : ℝ) (huv : u<v) :
    let s₀ := exactVarianceScore π
    let Δ := Oracle.noiseVariance u-Oracle.noiseVariance v
    let H := Δ*Oracle.noiseVariance u/Oracle.noiseVariance v
    heatRowKL π score hs (u,v) ≤
      ENNReal.ofReal (physicalFORSKLBaseConstant 1)*
        heatRowKL π s₀ (measurable_exactVarianceScore π) (u,v) +
      ENNReal.ofReal (physicalFORSKLMeanConstant 1+physicalFORSKLRiskConstant 1)*
        (ENNReal.ofReal H * PaperPhysicalInput.forsRawLoss π score u) +
      ENNReal.ofReal (physicalFORSKLRiskConstant 1)*
        (ENNReal.ofReal Δ * PaperPhysicalInput.forsRawLoss π score v) := by
  intro s₀ Δ H
  let J := heatBridgeJoint π u v
  let μ := Oracle.physicalOutputLaw π u
  let ν := Oracle.physicalOutputLaw π v
  let hs₀ := measurable_exactVarianceScore π
  let K := J.condKernel
  let R₀ := uncutPhysicalFORSKernel s₀ hs₀ (u,v)
  let R₁ := uncutPhysicalFORSKernel score hs (u,v)
  let Eₕ := physicalFORSRawError u s₀ score
  let Eₗ := physicalFORSRawError v s₀ score
  let h := fun y => ENNReal.ofReal (H*‖Eₕ y‖^2)
  let c := fun y => ENNReal.ofReal Δ * physicalFORSRawRisk v s₀ score (K y)
  let a := ENNReal.ofReal (physicalFORSKLBaseConstant 1)
  let b := ENNReal.ofReal (physicalFORSKLMeanConstant 1+physicalFORSKLRiskConstant 1)
  let e := ENNReal.ofReal (physicalFORSKLRiskConstant 1)
  have hf : J.fst = μ := heatBridgeJoint_fst π huv.le
  have hcool : J.snd = ν := heatBridgeJoint_snd π u v
  let _ : IsProbabilityMeasure μ := hf ▸ (inferInstance : IsProbabilityMeasure J.fst)
  have hJ : μ ⊗ₘ K = J := by
    rw [←hf]
    exact Measure.disintegrate _ _
  have hg : K ∘ₘ μ = ν := by
    have hj := congrArg Measure.snd hJ
    rw [Measure.snd_compProd,hcool] at hj
    exact hj
  have hΔ : 0≤Δ := by
    change 0≤Real.exp (-2*u)-Real.exp (-2*v)
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [huv]))
  have hH : 0≤H := div_nonneg (mul_nonneg hΔ (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have heₕ : Measurable Eₕ := physicalFORSRawError_measurable u s₀ score hs₀ hs
  have heₗ : Measurable Eₗ := physicalFORSRawError_measurable v s₀ score hs₀ hs
  have mh : Measurable h := (measurable_const.mul (heₕ.norm.pow_const 2)).ennreal_ofReal
  have ml : Measurable (fun x => ENNReal.ofReal (‖Eₗ x‖^2)) := (heₗ.norm.pow_const 2).ennreal_ofReal
  have mc₀ : Measurable (fun y => physicalFORSRawRisk v s₀ score (K y)) :=
    (ml.comp measurable_snd).lintegral_kernel_prod_right' (κ:=K)
  have mc : Measurable c := measurable_const.mul mc₀
  have m₀ : Measurable (fun y => klDiv (K y) (R₀ y)) := CCDR.fors_measurable_kl_conditional K R₀
  have hH' : (∫⁻ y, h y ∂μ) = ENNReal.ofReal H * PaperPhysicalInput.forsRawLoss π score u := by
    simp only [h,ENNReal.ofReal_mul hH]
    rw [lintegral_const_mul _ (heₕ.norm.pow_const 2).ennreal_ofReal,
      ←physicalFORSRawRisk_exact π score u]
    rfl
  have hcold : (∫⁻ y, physicalFORSRawRisk v s₀ score (K y) ∂μ) =
      PaperPhysicalInput.forsRawLoss π score v := by
    rw [←physicalFORSRawRisk_exact π score v]
    change (∫⁻ y, ∫⁻ x, ENNReal.ofReal (‖Eₗ x‖^2) ∂K y ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖Eₗ x‖^2) ∂ν
    have mf : Measurable (fun p : V × V => ENNReal.ofReal (‖Eₗ p.2‖^2)) := ml.comp measurable_snd
    rw [←Measure.lintegral_compProd (μ:=μ) (κ:=K) mf]
    have hmap : (μ ⊗ₘ K).map Prod.snd = ν := by
      change (μ ⊗ₘ K).snd = ν
      rw [Measure.snd_compProd,hg]
    rw [←hmap,lintegral_map ml measurable_snd]
  have hC' : (∫⁻ y, c y ∂μ) = ENNReal.ofReal Δ * PaperPhysicalInput.forsRawLoss π score v := by
    change (∫⁻ y, ENNReal.ofReal Δ * physicalFORSRawRisk v s₀ score (K y) ∂μ) = _
    rw [lintegral_const_mul _ mc₀,hcold]
  have hpt (y : V) : klDiv (K y) (R₁ y) ≤ a*klDiv (K y) (R₀ y)+b*h y+e*c y := by
    change klDiv (K y) (uncutPhysicalFORSKernel score hs (u,v) y) ≤
      a*klDiv (K y) (uncutPhysicalFORSKernel s₀ hs₀ (u,v) y)+b*h y+e*c y
    rw [uncutPhysicalFORSKernel_eq_pointwise,uncutPhysicalFORSKernel_eq_pointwise]
    exact physicalFORSPointwiseLaw_kl_transfer 1 u v (by norm_num) huv s₀ score hs₀ hs (K y) y
  change klDiv J (μ ⊗ₘ R₁) ≤ a*klDiv J (μ ⊗ₘ R₀) + _ + _
  rw [←hJ,CCDR.fors_kl_compProd_eq_lintegral_kl μ K R₁,CCDR.fors_kl_compProd_eq_lintegral_kl μ K R₀]
  calc
    _ ≤ ∫⁻ y, a*klDiv (K y) (R₀ y)+b*h y+e*c y ∂μ := lintegral_mono hpt
    _ = _ := by
      have ma : Measurable (fun y => a*klDiv (K y) (R₀ y)) := measurable_const.mul m₀
      have mb : Measurable (fun y => b*h y) := measurable_const.mul mh
      have mab : Measurable (fun y => a*klDiv (K y) (R₀ y)+b*h y) := ma.add mb
      rw [lintegral_add_left mab, lintegral_add_left ma,lintegral_const_mul _ m₀,
        lintegral_const_mul _ mh,lintegral_const_mul _ mc,hH',hC']

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
