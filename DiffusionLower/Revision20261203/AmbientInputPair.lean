import DiffusionLower.Revision20261203.AmbientTrueRegularity
import DiffusionLower.Revision20261203.AmbientTerminalSeparation
import DiffusionLower.Revision20261203.AmbientLossCalibration

/-! Two true admissible ambient inputs with one common complete oracle.
The proof reuses the compact formalization's physical padding and model
energy identities, but supplies the December 3 logistic witnesses. -/

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal ContDiff

namespace DiffusionLower.Revision20261203

noncomputable section

open _root_.DiffusionLower.Dense (embeddedPrior embeddedField)
open RevisedPadding (spatial_pad isSmoothField_embeddedField)

structure AmbientInputPair (d : ℕ) (δ esc β h : ℝ) where
  P : Input d d δ esc
  Q : Input d d δ esc
  same : P.field = Q.field
  bothP : P ∈ revisedBothScoresClass d d δ esc 3072
  bothQ : Q ∈ revisedBothScoresClass d d δ esc 3072
  event : Set (Euc d)
  event_measurable : MeasurableSet event
  event_p_nonneg : 0 ≤ P.target.real event
  event_q_small : Q.target.real event ≤ 3*β
  event_gap : h*β/3 ≤ Q.target.real event-P.target.real event

def ambient_manuscript_input_pair {d : ℕ} {δ esc β h : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ0 : 0 < β) (hβ : β ≤ exp (-64)) (hβ1 : β ≤ 1/4)
    (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hErr : 5*h^2*(β/log (sqrt (d/(2*β))/(4*sqrt δ*log (1/β)))) ≤ esc^2) :
    AmbientInputPair d δ esc β h := by
  let s := sqrt δ/32
  let r := 4*sqrt δ*log (1/β)
  let R := sqrt (d/(2*β))
  let b := β/log (R/r)
  let i := Fin.castLE hd 0
  let e : Euc d := EuclideanSpace.single i 1
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hs : 0 < s := by unfold s; positivity
  have hβ2 : β ≤ 1/3 := hβ1.trans (by norm_num)
  obtain ⟨_,_,hr0,hrR,_,_,_,hb,hMass,hMom⟩ :=
    ambient_parameters_calibrated hdR hδ hδ1 hβ0 hβ
  let P := ambientTruePrior s r R b β 0
  let Q := ambientTruePrior s r R b β h
  let _ : IsProbabilityMeasure P :=
    ambient_true_prior_probability hs hr0 hrR.le hb.le hMass hβ0.le hβ2 le_rfl zero_le_one
  let _ : IsProbabilityMeasure Q :=
    ambient_true_prior_probability hs hr0 hrR.le hb.le hMass hβ0.le hβ2 hh hh1
  let _ := compactModelPrior_probability P 1
  let _ := compactModelPrior_probability Q 1
  have hPosP (t : ℝ) (ht : 0 < t) (x : ℝ) : 0 < compactHeatDensity P 1 t x :=
    ambient_true_heat_pos hs ht hr0 hrR.le hb.le hMass hβ0.le hβ2 le_rfl zero_le_one x
  have hPosQ (t : ℝ) (ht : 0 < t) (x : ℝ) : 0 < compactHeatDensity Q 1 t x :=
    ambient_true_heat_pos hs ht hr0 hrR.le hb.le hMass hβ0.le hβ2 hh hh1 x
  have hDiffP {t : ℝ} (ht : 0 < t) : Differentiable ℝ (compactHeatDensity P 1 t) :=
    (actual_heat_positive_time_slice (actual_gaussian_heat_joint_smooth P 1) ht).differentiable (by simp)
  have hDiffQ {t : ℝ} (ht : 0 < t) : Differentiable ℝ (compactHeatDensity Q 1 t) :=
    (actual_heat_positive_time_slice (actual_gaussian_heat_joint_smooth Q 1) ht).differentiable (by simp)
  have hSmoothP := actual_model_field_smooth P 1 hPosP
  have hMeasP := compact_model_field_measurable hSmoothP
  let S := embeddedField hd 1 (compactModelField P 1)
  let priorP := embeddedPrior hd 1 (compactModelPrior P 1)
  let priorQ := embeddedPrior hd 1 (compactModelPrior Q 1)
  obtain ⟨hP2,hPB⟩ := ambient_true_prior_second_moment hs hr0 hrR.le hb.le hMass hβ0.le hβ2 le_rfl zero_le_one
  obtain ⟨hQ2,hQB⟩ := ambient_true_prior_second_moment hs hr0 hrR.le hb.le hMass hβ0.le hβ2 hh hh1
  have hMP := actual_model_memLp P 1 hP2
  have hMQ := actual_model_memLp Q 1 hQ2
  have hBound : b*R^2+4*s^2 ≤ (d:ℝ) := by
    have he : 4*s^2=δ/256 := by unfold s; rw [div_pow,sq_sqrt hδ.le]; ring
    rw [he]
    linarith
  have hAdm (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (hI : Integrable (fun y => y^2) μ) (hM : (∫ y, y^2 ∂μ) ≤ (d:ℝ)) :
      IsAdmissiblePrior d d δ (embeddedPrior hd 1 (compactModelPrior μ 1)) := by
    rw [compact_model_padding_eq hd μ 1]
    let e : Euc d := EuclideanSpace.single i 1
    let f := compactLineMap e 1
    let ν := μ.map f
    have hf : Measurable f := by unfold f compactLineMap; fun_prop
    let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    refine ⟨inferInstance, ?_, SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd δ _⟩
    rw [lintegral_map (by fun_prop) hf]
    have he (y : ℝ) : ‖f y‖^2=y^2 := by
      unfold f compactLineMap
      simp [sqrt_one,e,norm_smul,sq_abs,Real.norm_eq_abs]
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _ => sq_nonneg _)),
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hM
  have hπ : IsAdmissiblePrior d d δ priorP := hAdm P hP2 (hPB.trans hBound)
  have hπ' : IsAdmissiblePrior d d δ priorQ := hAdm Q hQ2 (hQB.trans hBound)
  have hSmeas := Dense.measurable_embeddedField hd 1 (compactModelField P 1) hMeasP
  have hSsmooth : IsSmoothField d S := isSmoothField_embeddedField hd zero_lt_one hSmoothP
  have hExact {μ : Measure ℝ} [IsProbabilityMeasure μ]
      (h2 : Integrable (fun x => x^2) μ) {t : ℝ} (ht : 0 < t)
      (hD : Differentiable ℝ (compactHeatDensity μ 1 t))
      (hP : ∀ x, 0 < compactHeatDensity μ 1 t x) (x : Euc d) :
      exactScore (embeddedPrior hd 1 (compactModelPrior μ 1)) t x =
        embeddedField hd 1 (compactModelField μ 1) t x := by
    let _ := compactModelPrior_probability μ 1
    rw [Dense.exactScore_embeddedPrior hd zero_lt_one ht _ (actual_model_memLp μ 1 h2),
      embeddedField, ite_eq_left ht]
    have hEq : Dense.localVariance (1:ℝ) t = t := by simp [Dense.localVariance]
    rw [hEq, compact_model_score ht hD hP, compactModelField, ite_eq_left ht]
  have hPS {t : ℝ} (ht : 0 < t) (x : Euc d) : exactScore priorP t x = S t x :=
    hExact hP2 ht (hDiffP ht) (hPosP t ht) x
  have hQS {t : ℝ} (ht : 0 < t) (x : Euc d) :
      exactScore priorQ t x = embeddedField hd 1 (compactModelField Q 1) t x :=
    hExact hQ2 ht (hDiffQ ht) (hPosQ t ht) x
  have hPfield : IsAdmissibleField d δ esc priorP S := by
    refine ⟨hSmeas, fun t ht => ?_⟩
    simp_rw [hPS (hδ.trans_le ht),sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),
      ENNReal.ofReal_zero,lintegral_zero,mul_zero]
    exact bot_le
  have hQfield : IsAdmissibleField d δ esc priorQ S := by
    refine ⟨hSmeas, fun t ht => ?_⟩
    have ht0 := hδ.trans_le ht
    rw [Dense.embeddedField_energy_identity hd zero_lt_one ht0 _ hMQ _ hMeasP]
    simp only [Dense.localVariance,one_pow,div_one]
    have hContP := (actual_heat_positive_time_slice
      (actual_heat_score_joint_smooth P 1 hPosP) ht0).continuous
    have hContQ := (actual_heat_positive_time_slice
      (actual_heat_score_joint_smooth Q 1 hPosQ) ht0).continuous
    have hPde : compactHeatDensity P 1 t =
        ambientMixture (ambientLogisticGaussian s t) r R b β 0 :=
      funext (ambient_true_heat_density hs ht0 hr0 hrR.le hb.le hMass hβ0.le hβ2 le_rfl zero_le_one)
    have hQde : compactHeatDensity Q 1 t =
        ambientMixture (ambientLogisticGaussian s t) r R b β h :=
      funext (ambient_true_heat_density hs ht0 hr0 hrR.le hb.le hMass hβ0.le hβ2 hh hh1)
    have H := ambient_logistic_mixture_integrated_score hs ht0 hr0 hrR.le hb.le hβ0.le hβ2 hh hh1
    rw [← hPde, ← hQde] at H
    rw [compact_model_energy_identity P Q ht0 (hDiffQ ht0) (hPosQ t ht0)
      ((hContQ.sub hContP).pow 2).measurable H.1]
    exact ENNReal.ofReal_le_ofReal (H.2.trans hErr)
  have hC : 3/s^2=(3072:ℝ)/δ := by
    unfold s
    rw [div_pow,sq_sqrt hδ.le]
    field_simp [hδ.ne']
    norm_num
  have hLip {μ : Measure ℝ} (hL : ∀ t ≥ δ, LipschitzWith (toNNReal (3/s^2))
      (fun x => deriv (fun y => log (compactHeatDensity μ 1 t y)) x)) :
      SpatialLipschitzOn δ (3072*d/δ) (embeddedField hd 1 (compactModelField μ 1)) := by
    have hC' : δ⁻¹ ≤ (3072:ℝ)/δ := by
      rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) hδ.le
    have H := spatial_pad hd hδ hC' (compactModelField μ 1)
      (compact_model_field_spatial μ hδ (by positivity) (fun t ht => hC ▸ hL t ht))
    intro t ht x y
    refine (H t ht x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact div_le_div_of_nonneg_right (by nlinarith) hδ.le
  have hSP := hLip (fun t ht => ambient_true_heat_lipschitz hs (hδ.trans_le ht)
    hr0 hrR.le hb.le hMass hβ0.le hβ2 le_rfl zero_le_one)
  have hSQ := hLip (fun t ht => ambient_true_heat_lipschitz hs (hδ.trans_le ht)
    hr0 hrR.le hb.le hMass hβ0.le hβ2 hh hh1)
  let I : Input d d δ esc := ⟨priorP,S,hπ,hPfield⟩
  let J : Input d d δ esc := ⟨priorQ,S,hπ',hQfield⟩
  have hBothP : I ∈ revisedBothScoresClass d d δ esc 3072 := by
    refine ⟨⟨hSsmooth,hSP⟩,?_⟩
    intro t ht x y
    change ‖exactScore priorP t x-exactScore priorP t y‖ ≤ _
    rw [hPS (hδ.trans_le ht), hPS (hδ.trans_le ht)]
    exact hSP t ht x y
  have hBothQ : J ∈ revisedBothScoresClass d d δ esc 3072 := by
    refine ⟨⟨hSsmooth,hSP⟩,?_⟩
    intro t ht x y
    change ‖exactScore priorQ t x-exactScore priorQ t y‖ ≤ _
    rw [hQS (hδ.trans_le ht), hQS (hδ.trans_le ht)]
    exact hSQ t ht x y
  let F := fun x : Euc d => x i
  let E := F ⁻¹' Ici (r/2)
  have hFE : MeasurableSet E := (show Measurable F by fun_prop) measurableSet_Ici
  have hPT := ambient_model_target_projection hd P hδ (hDiffP hδ).continuous.measurable
  have hQT := ambient_model_target_projection hd Q hδ (hDiffQ hδ).continuous.measurable
  have hf : Measurable F := by fun_prop
  have hEvP : I.target.real E = (ambientMixtureLaw (ambientLogisticGaussian s δ) r R b β 0).real (Ici (r/2)) := by
    unfold E
    rw [measureReal_def, ← Measure.map_apply hf measurableSet_Ici]
    change ((smoothed priorP δ).map F (Ici (r/2))).toReal = _
    rw [hPT]
    change (volume.withDensity (fun x => ENNReal.ofReal (compactHeatDensity P 1 δ x))
      (Ici (r/2))).toReal = _
    have hD (x : ℝ) : compactHeatDensity P 1 δ x =
        ambientMixture (ambientLogisticGaussian s δ) r R b β 0 x :=
      ambient_true_heat_density hs hδ hr0 hrR.le hb.le hMass hβ0.le hβ2 le_rfl zero_le_one x
    simp only [ambientMixtureLaw, measureReal_def, hD]
  have hEvQ : J.target.real E = (ambientMixtureLaw (ambientLogisticGaussian s δ) r R b β h).real (Ici (r/2)) := by
    unfold E
    rw [measureReal_def, ← Measure.map_apply hf measurableSet_Ici]
    change ((smoothed priorQ δ).map F (Ici (r/2))).toReal = _
    rw [hQT]
    change (volume.withDensity (fun x => ENNReal.ofReal (compactHeatDensity Q 1 δ x))
      (Ici (r/2))).toReal = _
    have hD (x : ℝ) : compactHeatDensity Q 1 δ x =
        ambientMixture (ambientLogisticGaussian s δ) r R b β h x :=
      ambient_true_heat_density hs hδ hr0 hrR.le hb.le hMass hβ0.le hβ2 hh hh1 x
    simp only [ambientMixtureLaw, measureReal_def, hD]
  obtain ⟨hN,hU,hG⟩ := ambient_terminal_event_separation hδ hβ0 hβ hβ1 hh hh1 hb.le hrR hMass
  exact ⟨I,J,rfl,hBothP,hBothQ,E,hFE,hEvP.symm ▸ hN,hEvQ.symm ▸ hU,
    hEvP.symm ▸ hEvQ.symm ▸ hG⟩

end
end DiffusionLower.Revision20261203
