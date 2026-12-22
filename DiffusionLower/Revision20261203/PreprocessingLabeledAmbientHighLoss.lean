import DiffusionLower.Revision20261203.PreprocessingAmbientLabeledGradient
import DiffusionLower.Revision20261203.PreprocessingLabeledJointIntegration

/-! The late-variance joint score-loss bound of (3.16), in the actual
ambient labeled model with its original Gaussian kernel. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1200000

variable {I : Type*} [Fintype I] [Nonempty I] {r m : ℕ}

def nativeJointPublicScoreDensityLoss (A B : Measure (Euc (r+m))) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (smoothedDensity A t z *
    (‖fderiv ℝ (nativeDensityRatio A B t) z‖^2/nativeDensityRatio A B t z))

theorem measurable_nativeRatioGradient (μ ν : Measure (Euc m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    Measurable (nativeRatioGradient μ ν t) := by
  let f : Euc m → ℝ := fun x => nativeDensityRatio μ ν t x/t
  let h : Euc m → Query m := fun x => (t,x)
  let A : Query m → Euc m := fun q => Dense.PhysicalChannel.posteriorMean μ q.1 q.2
  let B : Query m → Euc m := fun q => Dense.PhysicalChannel.posteriorMean ν q.1 q.2
  have hf : Measurable f := (nativeDensityRatio_measurable μ ν t).div_const t
  have hh : Measurable h := measurable_const.prodMk measurable_id
  have ha : Measurable A := Dense.PhysicalChannel.measurable_posteriorMean μ
  have hb : Measurable B := Dense.PhysicalChannel.measurable_posteriorMean ν
  have hd : Measurable (B-A) := hb.sub ha
  change Measurable (fun x => f x • ((B-A) ∘ h) x)
  exact hf.smul (hd.comp hh)

theorem actual_labeled_joint_highTime_bound (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (μ : Measure (Euc m)) [IsProbabilityMeasure μ]
    (hM : MemLp id 2 μ) (hN : ∀ i, MemLp id 2 (ν i)) {R t : ℝ}
    (hR : 0 ≤ R) (ht : 0 < t)
    (hc : ∀ z i, ‖c i-∑ j, denseLabelWeight c t z j • c j‖ ≤ R)
    (hf : ∀ x i, 1/2 ≤ nativeDensityRatio μ (ν i) t x) :
    nativeJointPublicScoreDensityLoss (ambientLabeledReference c μ) (ambientLabeledPrior c ν) t ≤
      (Fintype.card I:ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ x, ENNReal.ofReal (smoothedDensity μ t x)*
        ENNReal.ofReal (2*((R/t)^2*(nativeDensityRatio μ (ν i) t x-1)^2+
          ‖nativeRatioGradient μ (ν i) t x‖^2)) := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  let _ := uniformPhysicalLabelPrior_probability c
  let A := ambientLabeledReference c μ
  let B := ambientLabeledPrior c ν
  let _ := ambientLabeledReference_probability c μ
  let _ := ambientLabeledPrior_probability c ν hν
  let f := fun i => nativeDensityRatio μ (ν i) t
  let u := fun i => nativeRatioGradient μ (ν i) t
  let e := physicalBlockSplit r m
  let w := denseLabelWeight c t
  let K₀ := fun i x => 2*((R/t)^2*(f i x-1)^2+‖u i x‖^2)
  let K := fun i x => ENNReal.ofReal (K₀ i x)
  let F := fun p : Euc r × Euc m =>
    ENNReal.ofReal (smoothedDensity (uniformPhysicalLabelPrior c) t p.1) *
      ENNReal.ofReal (smoothedDensity μ t p.2) *
      ∑ i, ENNReal.ofReal (w p.1 i)*K i p.2
  have hK (i : I) : Measurable (K i) := by
    unfold K K₀
    exact ((measurable_const.mul
      ((measurable_const.mul ((nativeDensityRatio_measurable μ (ν i) t).sub_const 1 |>.pow_const 2)).add
        ((measurable_nativeRatioGradient μ (ν i) t).norm.pow_const 2)))).ennreal_ofReal
  have hF : Measurable F := by
    unfold F
    have h1 : Measurable (fun z : Euc r => ENNReal.ofReal (smoothedDensity (uniformPhysicalLabelPrior c) t z)) :=
      ((Dense.PhysicalChannel.measurable_smoothedDensity _).comp
        (show Measurable (fun z : Euc r => (t,z)) by fun_prop)).ennreal_ofReal
    have h2 : Measurable (fun x : Euc m => ENNReal.ofReal (smoothedDensity μ t x)) :=
      ((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
        (show Measurable (fun x : Euc m => (t,x)) by fun_prop)).ennreal_ofReal
    refine ((h1.comp measurable_fst).mul (h2.comp measurable_snd)).mul (Finset.measurable_sum _ ?_)
    intro i _
    have hw : Measurable (fun z : Euc r => w z i) := by
      unfold w denseLabelWeight
      exact (show Measurable (fun z : Euc r => Real.exp (-‖z-c i‖^2/(2*t))) by fun_prop).div
        (Finset.measurable_sum _ (fun i _ => by fun_prop))
    exact (hw.ennreal_ofReal.comp measurable_fst).mul ((hK i).comp measurable_snd)
  have hPoint (z : Euc (r+m)) :
      ENNReal.ofReal (smoothedDensity A t z*
        (‖fderiv ℝ (nativeDensityRatio A B t) z‖^2/nativeDensityRatio A B t z)) ≤ F (e z) := by
    let p := e z
    have hd := (actual_ambient_labeled_ratio_hasFDerivAt c ν hν μ hM hN ht z).fderiv
    have he : ‖fderiv ℝ (nativeDensityRatio A B t) z‖^2 =
        ‖denseJointLabelRelativeGradient c f t p.1 p.2‖^2+
        ‖denseJointPayloadRelativeGradient c u t p.1 p.2‖^2 := by
      rw [hd]
      change ‖toDual ℝ (Euc (r+m)) (labeledAmbientRelativeGradient c f u t z)‖^2=_
      rw [(toDual ℝ (Euc (r+m))).norm_map,labeledAmbientRelativeGradient_norm_sq]
    have hR' := ambient_labeled_nativeRatio c ν hν μ ht z
    have hDB := denseJoint_highTime_score_density_bound c f u hR ht p.1 p.2 (hc p.1) (hf p.2)
    have hDB' :
        (‖denseJointLabelRelativeGradient c f t p.1 p.2‖^2+
          ‖denseJointPayloadRelativeGradient c u t p.1 p.2‖^2)/denseJointRatio c f t p.1 p.2 ≤
        ∑ i, w p.1 i*K₀ i p.2 := by
      apply hDB.trans_eq
      unfold K₀ w
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hD : smoothedDensity A t z =
        smoothedDensity (uniformPhysicalLabelPrior c) t p.1*smoothedDensity μ t p.2 :=
      physical_split_smoothed_refProd_density _ _ ht z
    have hG := Dense.PhysicalChannel.smoothedDensity_pos (uniformPhysicalLabelPrior c) ht p.1
    have hY := Dense.PhysicalChannel.smoothedDensity_pos μ ht p.2
    change ENNReal.ofReal (smoothedDensity A t z*
        (‖fderiv ℝ (nativeDensityRatio A B t) z‖^2/nativeDensityRatio A B t z)) ≤ F p
    rw [he,hR',hD]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hDB' (mul_pos hG hY).le)).trans_eq ?_
    unfold F K
    rw [ENNReal.ofReal_mul (mul_pos hG hY).le,ENNReal.ofReal_mul hG.le,
      ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (denseLabelWeight_nonneg c t p.1 i) (by unfold K₀; positivity))]
    simp_rw [ENNReal.ofReal_mul (denseLabelWeight_nonneg c t p.1 _)]
    rfl
  calc
    _ ≤ ∫⁻ z, F (e z) := lintegral_mono hPoint
    _ = ∫⁻ p, F p := by
      rw [← lintegral_map hF e.continuous.measurable,(physicalBlockSplit_volume r m).map_eq]
    _ = _ := exact_integrated_label_responsibilities c μ ht K hK

end
end DiffusionLower.Revision20261203
