import DiffusionLower.Revision20261203.PreprocessingWrappedNativeTarget
import DiffusionLower.Revision20261203.PreprocessingWrappedPosteriorMoment

/-! Exact product-observable Gaussian-Bayes identity for the physical
wrapped mixture. The label gate stays inside its true bridge integral,
and payload evidence and posterior stay in their own nonzero slots. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3300000
variable {r m : ℕ}

theorem wrapped_lintegral_true_posterior (P : Measure (Euc m)) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0<t) (x : Euc m) (G : Euc m → ℝ≥0∞) (hG : Measurable G) :
    let w := fun y => ENNReal.ofReal (gaussianKernel m t (x-y))
    ENNReal.ofReal (smoothedDensity P t x)*
        (∫⁻ y, G y ∂Dense.PhysicalChannel.posterior P t x) =
      ∫⁻ y, w y*G y ∂P := by
  intro w
  let C := ENNReal.ofReal (smoothedDensity P t x)
  have hC := Dense.PhysicalChannel.smoothedDensity_pos P ht x
  have hW : Measurable w := by unfold w gaussianKernel; fun_prop
  rw [Dense.PhysicalChannel.posterior_eq_withDensity P ht x]
  simp_rw [ENNReal.ofReal_div_of_pos hC]
  have hD : Measurable (fun y => w y/C) := hW.div_const _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hG,←lintegral_const_mul _ (hD.mul hG)]
  apply lintegral_congr
  intro y
  change C*(w y/C*G y)=w y*G y
  rw [div_eq_mul_inv]
  calc
    _ = (C*C⁻¹)*(w y*G y) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top,one_mul]

theorem wrapped_true_gated_product_observable
    (c z : Euc r) (x : Euc m) {t : ℝ} (ht : 0<t)
    (A : Euc r → ℝ) (hA : Measurable A)
    (cloud base : Measure (Euc m)) [IsProbabilityMeasure cloud] [IsProbabilityMeasure base]
    (F : Euc r → ℝ≥0∞) (G : Euc m → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G) :
    let e := physicalBlockSplit r m
    let w := e.symm (z,x)
    let P := (wrappedGatedLabelPayload c A cloud base).map e.symm
    let L := wrappedLabelBridgeLaw c z t
    let g := fun u => ENNReal.ofReal (gaussianKernel m t (x-u))
    (∫⁻ y, ENNReal.ofReal (gaussianKernel (r+m) t (w-y))*(F (e y).1*G (e y).2) ∂P) =
      ENNReal.ofReal (gaussianKernel r (1+t) (z-c))*
        ((∫⁻ y, ENNReal.ofReal (A y/2)*F y ∂L)*(∫⁻ u, g u*G u ∂cloud) +
          (∫⁻ y, ENNReal.ofReal (1-A y/2)*F y ∂L)*(∫⁻ u, g u*G u ∂base)) := by
  intro e w P L g
  let k := fun y : Euc r => ENNReal.ofReal (gaussianKernel r t (z-y))
  have hk : Measurable k := by unfold k gaussianKernel; fun_prop
  have hg : Measurable g := by unfold g gaussianKernel; fun_prop
  have hK : Measurable (fun u : Euc (r+m) => ENNReal.ofReal (gaussianKernel (r+m) t (w-u))) := by
    unfold gaussianKernel
    fun_prop
  have hFG : Measurable (fun y : Euc (r+m) => F (e y).1*G (e y).2) :=
    (hF.comp (measurable_fst.comp e.continuous.measurable)).mul
      (hG.comp (measurable_snd.comp e.continuous.measurable))
  unfold P
  have hW : Measurable (fun y : Euc (r+m) =>
    ENNReal.ofReal (gaussianKernel (r+m) t (w-y))*(F (e y).1*G (e y).2)) := hK.mul hFG
  rw [lintegral_map hW e.symm.continuous.measurable]
  have he (y : Euc r × Euc m) :
      ENNReal.ofReal (gaussianKernel (r+m) t (w-e.symm y))*(F (e (e.symm y)).1*G (e (e.symm y)).2)=
        (k y.1*F y.1)*(g y.2*G y.2) := by
    rw [gaussianKernel_physicalBlockSplit ht,map_sub,e.apply_symm_apply]
    rw [show (physicalBlockSplit r m) (e.symm y)=y from e.apply_symm_apply y,
      ENNReal.ofReal_mul (gaussianKernel_pos ht _).le]
    change (k y.1*g y.2)*(F y.1*G y.2)=_
    ac_rfl
  simp_rw [he]
  unfold wrappedGatedLabelPayload
  rw [lintegral_add_measure]
  have H (a : Euc r → ℝ≥0∞) (ha : Measurable a) (B : Measure (Euc m))
      [IsProbabilityMeasure B] :
      (∫⁻ y : Euc r × Euc m, (k y.1*F y.1)*(g y.2*G y.2) ∂
        (((physicalShiftGaussian 1 c).withDensity a).prod B)) =
        ENNReal.ofReal (gaussianKernel r (1+t) (z-c))*
          ((∫⁻ y, a y*F y ∂L)*(∫⁻ y, g y*G y ∂B)) := by
    have hKF : Measurable (fun q => k q*F q) := hk.mul hF
    have hGG : Measurable (fun q => g q*G q) := hg.mul hG
    rw [lintegral_prod_mul hKF.aemeasurable hGG.aemeasurable]
    have e1 : (∫⁻ y, k y*F y ∂(physicalShiftGaussian 1 c).withDensity a) =
        wrappedPosHeat ((physicalShiftGaussian 1 c).withDensity (fun y => a y*F y)) t z := by
      unfold wrappedPosHeat
      have haa : Measurable (fun y => a y*F y) := ha.mul hF
      rw [lintegral_withDensity_eq_lintegral_mul _ ha hKF,
        lintegral_withDensity_eq_lintegral_mul _ haa hk]
      apply lintegral_congr
      intro p
      change a p*(k p*F p)=(a p*F p)*k p
      ac_rfl
    have hAF : Measurable (fun y => a y*F y) := ha.mul hF
    rw [e1,actual_wrapped_weighted_label_bridge c z ht _ hAF,mul_assoc]
  rw [H _ (hA.div_const 2).ennreal_ofReal cloud,H _ ((hA.div_const 2).const_sub 1).ennreal_ofReal base,mul_add]

end
end DiffusionLower.Revision20261203
