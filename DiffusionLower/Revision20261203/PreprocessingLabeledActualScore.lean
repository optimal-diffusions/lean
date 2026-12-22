import DiffusionLower.Revision20261203.PreprocessingLabeledAmbientHighLoss
import DiffusionLower.Revision20261203.PreprocessingDenseRetainedHighTime

/-! Conversion from the weighted density-ratio computation to the actual
forward score loss. In particular, the expectation is under the actual
smoothed private prior, not under the public reference. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1500000

variable {d : ℕ}

theorem nativeScore_measurable (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0<t) : Measurable (exactScore μ t) := by
  let P : Query d → Euc d := fun q => Dense.PhysicalChannel.posteriorMean μ q.1 q.2
  let c : Euc d → Query d := fun x => (t,x)
  have hP : Measurable P := Dense.PhysicalChannel.measurable_posteriorMean μ
  have hc : Measurable c := measurable_const.prodMk measurable_id
  have H : exactScore μ t=t⁻¹ • (P ∘ c-id) := by
    funext x
    exact Dense.PhysicalChannel.exactScore_eq μ hμ ht x
  rw [H]
  exact ((hP.comp hc).sub measurable_id).const_smul (t⁻¹:ℝ)

theorem nativeExactScore_difference (A B : Measure (Euc d))
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hA : MemLp id 2 A)
    (hB : MemLp id 2 B) {t : ℝ} (ht : 0<t) (x : Euc d) :
    nativeRatioGradient A B t x = nativeDensityRatio A B t x • (exactScore B t x-exactScore A t x) := by
  rw [Dense.PhysicalChannel.exactScore_eq A hA ht,Dense.PhysicalChannel.exactScore_eq B hB ht,
    ← smul_sub,smul_smul,show ((Dense.PhysicalChannel.posteriorMean B t x-x)-
      (Dense.PhysicalChannel.posteriorMean A t x-x)) =
      Dense.PhysicalChannel.posteriorMean B t x-Dense.PhysicalChannel.posteriorMean A t x by abel]
  simp only [nativeRatioGradient,div_eq_mul_inv]

theorem nativeJointPublicScoreDensityLoss_eq_true_loss (A B : Measure (Euc d))
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hA : MemLp id 2 A)
    (hB : MemLp id 2 B) {t : ℝ} (ht : 0<t) :
    (∫⁻ x, ENNReal.ofReal (‖exactScore B t x-exactScore A t x‖^2) ∂smoothed B t)=
      ∫⁻ x, ENNReal.ofReal (smoothedDensity A t x*
        (‖fderiv ℝ (nativeDensityRatio A B t) x‖^2/nativeDensityRatio A B t x)) := by
  have hDen : Measurable (fun x : Euc d => ENNReal.ofReal (smoothedDensity B t x)) :=
    ((Dense.PhysicalChannel.measurable_smoothedDensity B).comp
      (show Measurable (fun x : Euc d => (t,x)) by fun_prop)).ennreal_ofReal
  have hF : Measurable (fun x : Euc d => ENNReal.ofReal (‖exactScore B t x-exactScore A t x‖^2)) :=
    (((nativeScore_measurable B hB ht).sub (nativeScore_measurable A hA ht)).norm.pow_const 2).ennreal_ofReal
  rw [Dense.PhysicalChannel.smoothed_eq_withDensity B ht,
    lintegral_withDensity_eq_lintegral_mul volume hDen hF]
  apply lintegral_congr
  intro x
  have ha := Dense.PhysicalChannel.smoothedDensity_pos A ht x
  have hb := Dense.PhysicalChannel.smoothedDensity_pos B ht x
  have hf : 0<nativeDensityRatio A B t x := div_pos hb ha
  change ENNReal.ofReal (smoothedDensity B t x) *
    ENNReal.ofReal (‖exactScore B t x-exactScore A t x‖^2)=_
  rw [← ENNReal.ofReal_mul hb.le,(nativeDensityRatio_hasFDerivAt A B hA hB ht x).fderiv]
  change ENNReal.ofReal _=ENNReal.ofReal (smoothedDensity A t x*
    (‖toDual ℝ (Euc d) (nativeRatioGradient A B t x)‖^2/nativeDensityRatio A B t x))
  rw [(toDual ℝ (Euc d)).norm_map,nativeExactScore_difference A B hA hB ht,
    norm_smul,Real.norm_eq_abs,abs_of_pos hf,mul_pow]
  congr 1
  unfold nativeDensityRatio
  field_simp [ha.ne',hb.ne']

variable {I : Type*} [Fintype I] [Nonempty I] {r m : ℕ}

theorem actual_labeled_joint_highTime_true_score_bound (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (μ : Measure (Euc m)) [IsProbabilityMeasure μ]
    (hM : MemLp id 2 μ) (hN : ∀ i, MemLp id 2 (ν i))
    (hA : MemLp id 2 (ambientLabeledReference c μ)) (hB : MemLp id 2 (ambientLabeledPrior c ν))
    {R t : ℝ} (hR : 0≤R) (ht : 0<t)
    (hc : ∀ z i, ‖c i-∑ j, denseLabelWeight c t z j • c j‖ ≤ R)
    (hf : ∀ x i, 1/2 ≤ nativeDensityRatio μ (ν i) t x) :
    (∫⁻ x, ENNReal.ofReal (‖exactScore (ambientLabeledPrior c ν) t x -
        exactScore (ambientLabeledReference c μ) t x‖^2)
      ∂smoothed (ambientLabeledPrior c ν) t) ≤
      (Fintype.card I:ℝ≥0∞)⁻¹ * ∑ i, 2 *
        (ENNReal.ofReal ((R/t)^2)*nativeRatioEnergy μ (ν i) t+nativeDiffuseDirichlet μ (ν i) t) := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  let _ := ambientLabeledReference_probability c μ
  let _ := ambientLabeledPrior_probability c ν hν
  rw [nativeJointPublicScoreDensityLoss_eq_true_loss _ _ hA hB ht]
  have h := actual_labeled_joint_highTime_bound c ν hν μ hM hN hR ht hc hf
  unfold nativeJointPublicScoreDensityLoss at h
  refine h.trans_eq (congrArg (fun x : ℝ≥0∞ => (Fintype.card I:ℝ≥0∞)⁻¹*x) ?_)
  apply Finset.sum_congr rfl
  intro i _
  let a := ENNReal.ofReal ((R/t)^2)
  let g := fun x => ENNReal.ofReal (smoothedDensity μ t x)
  let F := fun x => ENNReal.ofReal ((nativeDensityRatio μ (ν i) t x-1)^2)
  let G := fun x => ENNReal.ofReal (‖nativeRatioGradient μ (ν i) t x‖^2)
  have hg : Measurable g := ((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
    (show Measurable (fun x : Euc m => (t,x)) by fun_prop)).ennreal_ofReal
  have hF : Measurable F := (((nativeDensityRatio_measurable μ (ν i) t).sub_const 1).pow_const 2).ennreal_ofReal
  have hG : Measurable G := ((measurable_nativeRatioGradient μ (ν i) t).norm.pow_const 2).ennreal_ofReal
  have hAG : Measurable (fun x => a*(g x*F x)) := measurable_const.mul (hg.mul hF)
  have hBoth : Measurable (fun x => a*(g x*F x)+g x*G x) := hAG.add (hg.mul hG)
  have hgF : Measurable (fun x => g x*F x) := hg.mul hF
  calc
    _ = ∫⁻ x, 2*(a*(g x*F x)+(g x*G x)) := by
      apply lintegral_congr
      intro x
      change g x*ENNReal.ofReal (2*((R/t)^2*(nativeDensityRatio μ (ν i) t x-1)^2+
        ‖nativeRatioGradient μ (ν i) t x‖^2))=_
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
        ENNReal.ofReal_mul (sq_nonneg _)]
      rw [show ENNReal.ofReal 2=2 by norm_num]
      change g x*(2*(a*F x+G x))=_
      simp only [mul_add]
      ac_rfl
    _ = _ := by
      rw [lintegral_const_mul _ hBoth,lintegral_add_left hAG,lintegral_const_mul _ hgF]
      have hD : (∫⁻ x, g x*G x) = nativeDiffuseDirichlet μ (ν i) t := by
        apply lintegral_congr
        intro x
        unfold G
        rw [(nativeDensityRatio_hasFDerivAt μ (ν i) hM (hN i) ht x).fderiv]
        change g x*ENNReal.ofReal (‖nativeRatioGradient μ (ν i) t x‖^2)=
          g x*ENNReal.ofReal (‖toDual ℝ (Euc m) (nativeRatioGradient μ (ν i) t x)‖^2)
        rw [(toDual ℝ (Euc m)).norm_map]
      rw [hD]
      rfl

end
end DiffusionLower.Revision20261203
