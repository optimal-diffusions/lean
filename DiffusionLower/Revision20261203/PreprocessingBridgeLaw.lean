import DiffusionLower.Revision20261203.PreprocessingGaussianSemigroup
import DiffusionLower.Revision20261203.PreprocessingLabeledHighVariance

/-! The intermediate point of the actual two-time Gaussian experiment:
first draw the exact terminal posterior of the clean source, then draw
the independent Gaussian bridge. Its variance comparison uses the
pre-existing truncated-Gaussian covariance bound. -/

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1400000

variable {m : ℕ}

private theorem bridge_tonelli
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (a : X → ℝ≥0∞) (b : Y → X → ℝ≥0∞)
    (c : Y → ℝ≥0∞) (q : Y → X → ℝ≥0∞)
    (ha : Measurable a) (hb : Measurable (fun p : X × Y => b p.2 p.1))
    (hq : Measurable (fun p : Y × X => q p.1 p.2))
    (h : ∀ z y, a z*b y z = c y*q y z) :
    (∫⁻ z, a z*(∫⁻ y, b y z ∂ν) ∂μ)=(∫⁻ y, c y*(∫⁻ z, q y z ∂μ) ∂ν) := by
  have hB (z : X) : Measurable (fun y => b y z) := hb.comp measurable_prodMk_left
  have hQ (y : Y) : Measurable (q y) := hq.comp measurable_prodMk_left
  have hM : AEMeasurable (fun p : X × Y => a p.1*b p.2 p.1) (μ.prod ν) :=
    ((ha.comp measurable_fst).fun_mul hb).aemeasurable
  calc
    _ = ∫⁻ z, ∫⁻ y, a z*b y z ∂ν ∂μ :=
      lintegral_congr (fun z => (lintegral_const_mul _ (hB z)).symm)
    _ = ∫⁻ y, ∫⁻ z, a z*b y z ∂μ ∂ν := lintegral_lintegral_swap hM
    _ = _ := lintegral_congr (fun y => by
      rw [← lintegral_const_mul _ (hQ y)]
      exact lintegral_congr (fun z => h z y))

def intermediateBridgeReplay (μ : Measure (Euc m)) (T s : ℝ) (x : Euc m) : Measure (Euc m) :=
  ((Dense.PhysicalChannel.posterior μ (T+s) x).prod (stdGaussian (Euc m))).map
    (fun p => p.1+wrappedBridgeCenter T s (x-p.1)+Real.sqrt (wrappedBridgeVariance T s) • p.2)

theorem intermediateBridgeReplay_eq_posterior (μ : Measure (Euc m)) [IsProbabilityMeasure μ]
    {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (x : Euc m) :
    intermediateBridgeReplay μ T s x = Dense.PhysicalChannel.posterior (smoothed μ T) s x := by
  let n := smoothedDensity μ (T+s) x
  let w := wrappedBridgeVariance T s
  let C := fun z : Euc m => z+wrappedBridgeCenter T s (x-z)
  let p := fun y : Euc m => gaussianKernel m s (x-y)
  let q := fun y z : Euc m => gaussianKernel m T (y-z)
  let u := fun z : Euc m => gaussianKernel m (T+s) (x-z)
  let b := fun y z : Euc m => gaussianKernel m w (y-C z)
  let A := fun z : Euc m => ENNReal.ofReal (u z/n)
  let G := stdGaussian (Euc m)
  have ht : 0 < T+s := by positivity
  have hn : 0 < n := Dense.PhysicalChannel.smoothedDensity_pos μ ht x
  have hw : 0 < w := wrappedBridgeVariance_pos hT hs
  have hp : Measurable (fun y => ENNReal.ofReal (p y/n)) := by unfold p gaussianKernel; fun_prop
  have hA : Measurable A := by unfold A u gaussianKernel; fun_prop
  have hB : Measurable (fun z : Euc m × Euc m => ENNReal.ofReal (b z.2 z.1)) := by
    unfold b C wrappedBridgeCenter gaussianKernel; fun_prop
  let _ := isProbabilityMeasure_smoothed μ T
  ext E hE
  have hr : Measurable (fun z : Euc m × Euc m => C z.1+Real.sqrt w • z.2) := by
    unfold C wrappedBridgeCenter; fun_prop
  have hSlice (z : Euc m) :
      G ((Prod.mk z) ⁻¹' ((fun v : Euc m × Euc m => C v.1+Real.sqrt w • v.2) ⁻¹' E)) =
        ∫⁻ y in E, ENNReal.ofReal (b y z) := by
    change G ((fun g => C z+Real.sqrt w • g) ⁻¹' E)=_
    rw [← Measure.map_apply (show Measurable (fun g => C z+Real.sqrt w • g) by fun_prop) hE,
      ← smoothed_dirac,Ambiguity.smoothed_dirac_eq_withDensity hw,withDensity_apply _ hE]
  have hInt : Measurable (fun z : Euc m => ∫⁻ y in E, ENNReal.ofReal (b y z)) := by
    exact hB.lintegral_prod_right'
  rw [intermediateBridgeReplay,Measure.map_apply hr hE,Measure.prod_apply (hE.preimage hr),
    Dense.PhysicalChannel.posterior_eq_withDensity μ ht]
  change (∫⁻ z, G ((Prod.mk z) ⁻¹' ((fun v : Euc m × Euc m =>
    C v.1+Real.sqrt w • v.2) ⁻¹' E)) ∂μ.withDensity A) = _
  simp_rw [hSlice]
  rw [lintegral_withDensity_eq_lintegral_mul _ hA hInt,
    Dense.PhysicalChannel.posterior_eq_withDensity _ hs,
    actual_density_after_two_smoothings μ hT hs x,withDensity_apply _ hE,
    Dense.PhysicalChannel.smoothed_eq_withDensity μ hT,
    restrict_withDensity hE]
  have hJ : Measurable (fun y => ENNReal.ofReal (smoothedDensity μ T y)) :=
    ((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
    (show Measurable (fun y : Euc m => (T,y)) by fun_prop)).ennreal_ofReal
  change _ = ∫⁻ y, ENNReal.ofReal (p y/n) ∂((volume.restrict E).withDensity
    (fun y => ENNReal.ofReal (smoothedDensity μ T y)))
  rw [lintegral_withDensity_eq_lintegral_mul _ hJ hp]
  have hE1 (y z : Euc m) :
      ENNReal.ofReal (q y z)*ENNReal.ofReal (p y/n)=A z*ENNReal.ofReal (b y z) := by
    rw [← ENNReal.ofReal_mul (gaussianKernel_pos hT _).le,
      ← ENNReal.ofReal_mul (div_nonneg (gaussianKernel_pos ht _).le hn.le)]
    congr 1
    have hId : q y z*p y=u z*b y z := bridge_kernel_product hT hs x y z
    rw [mul_div, hId,div_mul_eq_mul_div]
  have hQ : Measurable (fun p : Euc m × Euc m => ENNReal.ofReal (q p.1 p.2)) := by
    unfold q gaussianKernel; fun_prop
  calc
    _ = ∫⁻ y in E, ENNReal.ofReal (p y/n)*(∫⁻ z, ENNReal.ofReal (q y z) ∂μ) :=
      bridge_tonelli μ (volume.restrict E) A (fun y z => ENNReal.ofReal (b y z))
        (fun y => ENNReal.ofReal (p y/n)) (fun y z => ENNReal.ofReal (q y z))
        hA hB hQ (fun z y => (hE1 y z).symm.trans (mul_comm _ _))
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [Pi.mul_apply,Dense.PhysicalChannel.ofReal_smoothedDensity μ hT]
      exact mul_comm _ _

theorem actual_smoothed_reference_posterior_covariance (hm : 1 ≤ m)
    {T t : ℝ} (hT : 0 < T) (ht : T < t) (x v : Euc m) :
    variance (fun y => ⟪v,y⟫)
      (Dense.PhysicalChannel.posterior (smoothed (Cloud.Revised.reference m) T) (t-T) x) ≤
      (t-T)*‖v‖^2 := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  rw [← intermediateBridgeReplay_eq_posterior _ hT (sub_pos.mpr ht)]
  have ht0 := hT.trans ht
  convert labeledIntermediateGaussianBridge_directional_covariance hm hT.le ht x v using 2
  unfold intermediateBridgeReplay labeledIntermediateGaussianBridge
  rw [show T+(t-T)=t by ring,Cloud.Revised.physicalPosterior_eq_posterior ht0]
  congr 1
  funext p
  have hFrac : (1:ℝ)-T/t=(t-T)/t := by field_simp
  simp only [wrappedBridgeCenter,wrappedBridgeVariance,show T+(t-T)=t by ring,smul_sub]
  rw [← one_smul ℝ p.1, ← hFrac]
  module

end
end DiffusionLower.Revision20261203
