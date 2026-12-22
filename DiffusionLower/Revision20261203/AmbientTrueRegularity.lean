import DiffusionLower.Revision20261203.AmbientGaussianJointSmooth
import DiffusionLower.Revision20261203.AmbientLogisticConvolution
import DiffusionLower.Revision20261203.AmbientTrueLaws
import DiffusionLower.Revision20261203.CompactModelPadding

/-! Actual ambient score smoothness and spatial Lipschitz promises,
with no bounded-support assumption on the logistic prior. -/

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ContDiff Topology

namespace DiffusionLower.Revision20261203

noncomputable section

theorem actual_heat_score_joint_smooth (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ)
    (hPos : ∀ t > 0, ∀ x, 0 < compactHeatDensity μ δ t x) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ =>
      deriv (fun x => log (compactHeatDensity μ δ q.1 x)) q.2) scalarPositiveTime := by
  let U := scalarPositiveTime
  let f := fun q : ℝ × ℝ => log (compactHeatDensity μ δ q.1 q.2)
  have hU : IsOpen U := isOpen_scalarPositiveTime
  have hf : ContDiffOn ℝ ∞ f U :=
    (actual_gaussian_heat_joint_smooth μ δ).log (fun q hq => (hPos _ hq _).ne')
  let v : ℝ × ℝ := (0,1)
  have hF : ContDiffOn ℝ ∞ (fun q => fderivWithin ℝ f U q v) U :=
    (hf.fderivWithin hU.uniqueDiffOn (by simp)).clm_apply contDiffOn_const
  apply hF.congr
  intro q hq
  have hDF : DifferentiableAt ℝ f q := ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  rw [fderivWithin_eq_fderiv (hU.uniqueDiffOn q hq) hDF]
  have hline : HasDerivAt (fun x => (q.1,x)) v q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (hDF.hasFDerivAt.comp_hasDerivAt_of_eq q.2 hline (by cases q; rfl)).deriv

theorem actual_heat_positive_time_slice {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f scalarPositiveTime) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun x => f (t,x)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)

theorem actual_model_field_smooth (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ)
    (hPos : ∀ t > 0, ∀ x, 0 < compactHeatDensity μ δ t x) :
    IsSmoothField 1 (compactModelField μ δ) := by
  let f := fun q : ℝ × ℝ => deriv (fun y => log (compactHeatDensity μ δ q.1 y)) q.2
  let g := fun q : ℝ × Euc 1 => (q.1, compactScalarCoord q.2)
  have hf : ContDiffOn ℝ ∞ f scalarPositiveTime := actual_heat_score_joint_smooth μ δ hPos
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk
    (compactScalarCoord.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hC : ContDiffOn ℝ ∞ (fun q => compactScalarCoord.symm (f (g q))) (positiveTime 1) :=
    (compactScalarCoord.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hf.comp hg.contDiffOn (fun _ hq => hq)))
  apply hC.congr
  intro q hq
  have ht : 0 < q.1 := hq
  simp [compactModelField, ht, f, g]

theorem actual_model_memLp (μ : Measure ℝ) (δ : ℝ)
    (h2 : Integrable (fun y => y^2) μ) :
    MemLp id 2 (compactModelPrior μ δ) := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
  unfold compactModelPrior
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun x => ‖id (compactScalarCoord.symm (sqrt δ*x))‖^2) μ
  have he : (fun x => ‖id (compactScalarCoord.symm (sqrt δ*x))‖^2) =
      fun x => (sqrt δ)^2*x^2 := by
    funext x
    rw [id_eq, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [he]
  exact h2.const_mul _

theorem ambient_true_heat_pos {s t r R b β h : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hrR : r ≤ R)
    (hb : 0 ≤ b) (hMass : b*log (R/r)=β) (hβ0 : 0 ≤ β) (hβ : β ≤ 1/3)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (x : ℝ) :
    0 < compactHeatDensity (ambientTruePrior s r R b β h) 1 t x := by
  rw [ambient_true_heat_density hs ht hr hrR hb hMass hβ0 hβ hh hh1]
  have ha : 0 < 1-(1+h)*β := by nlinarith [mul_nonneg (sub_nonneg.mpr hh1) hβ0]
  unfold ambientMixture
  exact add_pos_of_pos_of_nonneg (mul_pos ha (ambient_logistic_gaussian_pos hs ht x))
    (mul_nonneg (by positivity) (logUniformTail_nonneg hr hrR hb
      (fun z => (ambient_logistic_gaussian_pos hs ht z).le)))

theorem ambient_logistic_gaussian_convolution_eq {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ambientLogisticGaussian s t x = ambientLogisticConvolution s (gaussianReal 0 t.toNNReal) x := by
  rw [ambient_logistic_gaussian_eq_integral ht, ambient_logistic_integral hs,
    ambientLogisticConvolution, integral_gaussianReal_eq_integral_smul (toNNReal_pos.mpr ht).ne']
  let f := fun z => gaussianPDFReal 0 t.toNNReal z*ambientLogistic s (x-z)
  have hf : Measurable f := by unfold f gaussianPDFReal ambientLogistic; fun_prop
  have hm := Measure.measurePreserving_sub_left (volume : Measure ℝ) x
  have H := integral_map (μ := volume) (φ := fun z : ℝ => x-z) hm.measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [hm.map_eq] at H
  change (∫ y, ambientLogistic s y*gaussianPDFReal y t.toNNReal x) = ∫ z, f z
  rw [H]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change ambientLogistic s y*gaussianPDFReal y t.toNNReal x =
      gaussianPDFReal 0 t.toNNReal (x-y)*ambientLogistic s (x-(x-y))
    rw [gaussianPDFReal_sub, zero_add, show x-(x-y)=y by ring, mul_comm])

theorem ambient_true_heat_lipschitz {s t r R b β h : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hrR : r ≤ R)
    (hb : 0 ≤ b) (hMass : b*log (R/r)=β) (hβ0 : 0 ≤ β) (hβ : β ≤ 1/3)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    LipschitzWith (toNNReal (3/s^2)) (fun x => deriv (fun y =>
      log (compactHeatDensity (ambientTruePrior s r R b β h) 1 t y)) x) := by
  let V := ambientLatent r R b β h
  let G := gaussianReal 0 t.toNNReal
  let T := (V.prod G).map (fun p : ℝ × ℝ => p.1+p.2)
  let _ : IsProbabilityMeasure V := ambient_latent_probability hr hrR hb hMass hβ0 hβ hh hh1
  let _ : IsProbabilityMeasure T :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have he : compactHeatDensity (ambientTruePrior s r R b β h) 1 t =
      ambientLogisticConvolution s T := by
    funext x
    have hKC : Continuous (fun y => ambientLogisticGaussian s t (x-y)) :=
      (continuous_iff_continuousAt.2 (fun z =>
        (ambient_logistic_gaussian_hasDerivAt hs ht z).continuousAt)).comp
          (continuous_const.sub continuous_id)
    have hA : 0 ≤ 1-(1+h)*β := by nlinarith [mul_nonneg (sub_nonneg.mpr hh1) hβ0]
    rw [ambient_true_heat_density hs ht hr hrR hb hMass hβ0 hβ hh hh1]
    unfold ambientLogisticConvolution T
    have hKmeas : Measurable (fun y : ℝ => ambientLogistic s (x-y)) :=
      ((ambient_logistic_continuous hs).comp (continuous_const.sub continuous_id)).measurable
    rw [integral_map (φ := fun p : ℝ × ℝ => p.1+p.2) (f := fun y => ambientLogistic s (x-y))
      (by fun_prop) hKmeas.aestronglyMeasurable]
    have hF : Integrable (fun p : ℝ × ℝ => ambientLogistic s (x-(p.1+p.2))) (V.prod G) := by
      apply (integrable_const (1/s)).mono
        ((ambient_logistic_continuous hs).comp
          (continuous_const.sub (continuous_fst.add continuous_snd))).aestronglyMeasurable
      apply Eventually.of_forall
      intro p
      change ‖ambientLogistic s (x-(p.1+p.2))‖ ≤ ‖(1/s:ℝ)‖
      rw [Real.norm_of_nonneg (show 0 ≤ 1/s by positivity),
        Real.norm_of_nonneg (ambient_logistic_pos hs _).le]
      exact (ambient_logistic_kernel_uniform hs _).2.1
    rw [integral_prod _ hF]
    have hInt (y : ℝ) : (∫ z, ambientLogistic s (x-(y+z)) ∂G) =
        ambientLogisticGaussian s t (x-y) := by
      rw [ambient_logistic_gaussian_convolution_eq hs ht]
      unfold ambientLogisticConvolution G
      simp only [sub_sub]
    simp_rw [hInt]
    unfold V ambientLatent
    rw [(compact_prior_integral hr hrR hb hA (by positivity) hKC).2]
    simp [ambientMixture,logUniformTail]
  rw [he]
  exact ambient_logistic_convolution_score_lipschitz hs T

end
end DiffusionLower.Revision20261203
