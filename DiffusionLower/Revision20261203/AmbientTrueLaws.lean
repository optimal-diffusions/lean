import DiffusionLower.Revision20261203.AmbientLogisticEnergy
import DiffusionLower.Revision20261203.AmbientLogisticSecondMoment
import DiffusionLower.Revision20261203.CompactHeatLaws

/-! The true ambient priors are the sum of a compact log-uniform
latent mixture and independent logistic background. Their real Gaussian
heating equals the analytic mixture at every positive time. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable def ambientLatent (r R b β h : ℝ) : Measure ℝ :=
  compactPrior r R b (1-(1+h)*β) (1+h)

noncomputable def ambientTruePrior (s r R b β h : ℝ) : Measure ℝ :=
  ((ambientLatent r R b β h).prod (ambientLogisticLaw s)).map
    (fun p : ℝ × ℝ => p.1+p.2)

theorem ambient_latent_probability {r R b β h : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hb : 0 ≤ b) (hMass : b*log (R/r)=β) (hβ0 : 0 ≤ β) (hβ : β ≤ 1/3)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) : IsProbabilityMeasure (ambientLatent r R b β h) := by
  have hA : 0 ≤ 1-(1+h)*β := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh1) hβ0]
  apply compact_prior_probability hr hrR hb hA (by positivity)
  rw [hMass]
  ring

theorem ambient_true_prior_probability {s r R b β h : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b) (hMass : b*log (R/r)=β)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1/3) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    IsProbabilityMeasure (ambientTruePrior s r R b β h) := by
  let _ := ambient_logistic_probability hs
  let _ := ambient_latent_probability hr hrR hb hMass hβ0 hβ hh hh1
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem ambient_logistic_gaussian_eq_integral {s t : ℝ} (ht : 0 < t) (x : ℝ) :
    ambientLogisticGaussian s t x =
      ∫ y, gaussianPDFReal y (t.toNNReal) x ∂ambientLogisticLaw s := by
  unfold ambientLogisticGaussian ambientGaussianZ ambientGaussianMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    simp only [ambientGaussianWeight,one_mul,gaussianPDFReal,coe_toNNReal _ ht.le])

theorem ambient_true_heat_density {s t r R b β h : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hrR : r ≤ R)
    (hb : 0 ≤ b) (hMass : b*log (R/r)=β) (hβ0 : 0 ≤ β) (hβ : β ≤ 1/3)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (x : ℝ) :
    compactHeatDensity (ambientTruePrior s r R b β h) 1 t x =
      ambientMixture (ambientLogisticGaussian s t) r R b β h x := by
  let A := 1-(1+h)*β
  let B := 1+h
  have hA : 0 ≤ A := by unfold A; nlinarith [mul_nonneg (sub_nonneg.mpr hh1) hβ0]
  have hB : 0 ≤ B := by unfold B; positivity
  let V := ambientLatent r R b β h
  let P := ambientLogisticLaw s
  let _ : IsProbabilityMeasure V := ambient_latent_probability hr hrR hb hMass hβ0 hβ hh hh1
  let _ : IsProbabilityMeasure P := ambient_logistic_probability hs
  let F := fun p : ℝ × ℝ => gaussianPDFReal (p.1+p.2) (t.toNNReal) x
  let C := (sqrt (2*Real.pi*t))⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  have hF : Integrable F (V.prod P) := by
    apply (integrable_const C).mono (by unfold F gaussianPDFReal; fun_prop)
    apply Eventually.of_forall
    intro p
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ C),
      Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    rw [gaussianPDFReal, Real.coe_toNNReal _ ht.le]
    apply mul_le_of_le_one_right hC
    exact exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hK (y : ℝ) : (∫ z, F (y,z) ∂P) = ambientLogisticGaussian s t (x-y) := by
    rw [ambient_logistic_gaussian_eq_integral ht]
    unfold F P
    simp only [gaussianPDFReal_sub, add_comm]
  have hKC : Continuous (fun y => ambientLogisticGaussian s t (x-y)) :=
    (continuous_iff_continuousAt.2 (fun z =>
      (ambient_logistic_gaussian_hasDerivAt hs ht z).continuousAt)).comp
        (continuous_const.sub continuous_id)
  unfold compactHeatDensity ambientTruePrior
  rw [integral_map (by fun_prop) (by unfold gaussianPDFReal; fun_prop)]
  simp only [sqrt_one, one_mul]
  change (∫ p, F p ∂V.prod P) = _
  rw [integral_prod _ hF]
  simp_rw [hK]
  change (∫ y, ambientLogisticGaussian s t (x-y) ∂compactPrior r R b A B) = _
  rw [(compact_prior_integral hr hrR hb hA hB hKC).2]
  simp [A,B,ambientMixture,logUniformTail]

theorem ambient_true_prior_second_moment {s r R b β h : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrR : r ≤ R)
    (hb : 0 ≤ b) (hMass : b*log (R/r)=β) (hβ0 : 0 ≤ β) (hβ : β ≤ 1/3)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    Integrable (fun y => y^2) (ambientTruePrior s r R b β h) ∧
      (∫ y, y^2 ∂ambientTruePrior s r R b β h) ≤ b*R^2 + 4*s^2 := by
  let A := 1-(1+h)*β
  let B := 1+h
  let V := ambientLatent r R b β h
  let P := ambientLogisticLaw s
  let _ : IsProbabilityMeasure V := ambient_latent_probability hr hrR hb hMass hβ0 hβ hh hh1
  let _ : IsProbabilityMeasure P := ambient_logistic_probability hs
  have hA : 0 ≤ A := by unfold A; nlinarith [mul_nonneg (sub_nonneg.mpr hh1) hβ0]
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨hV2,hV2val⟩ := compact_prior_second_moment hr hrR hb hA hB (δ := 1) zero_le_one
  simp only [sqrt_one, one_mul] at hV2 hV2val
  have hV1 : Integrable id V :=
    (compact_prior_integral hr hrR hb hA hB continuous_id).1
  obtain ⟨hP1,hP2⟩ := ambient_logistic_L1_L2 hs
  have hI1 : Integrable (fun p : ℝ × ℝ => p.1^2) (V.prod P) := hV2.comp_fst P
  have hI2 : Integrable (fun p : ℝ × ℝ => p.2^2) (V.prod P) := hP2.comp_snd V
  have hI3 : Integrable (fun p : ℝ × ℝ => 2*(p.1*p.2)) (V.prod P) :=
    (hV1.mul_prod hP1).const_mul _
  have he : (fun p : ℝ × ℝ => (p.1+p.2)^2) =
      fun p => (p.1^2+p.2^2)+2*(p.1*p.2) := funext (fun p => by ring)
  have hSum : Integrable (fun p : ℝ × ℝ => (p.1+p.2)^2) (V.prod P) := by
    rw [he]; exact (hI1.add hI2).add hI3
  constructor
  · exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 hSum
  · unfold ambientTruePrior
    rw [integral_map (by fun_prop) (by fun_prop), he]
    change (∫ p : ℝ × ℝ, p.1^2+p.2^2+2*(p.1*p.2) ∂V.prod P) ≤ _
    have hI12 : Integrable (fun p : ℝ × ℝ => p.1^2+p.2^2) (V.prod P) := hI1.add hI2
    rw [integral_add hI12 hI3, integral_add hI1 hI2, integral_const_mul]
    rw [integral_prod _ hI1, integral_prod _ hI2,
      integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hV2' : (∫ y, y^2 ∂V) = B*b*(R^2-r^2)/2 := hV2val
    rw [ambient_logistic_mean_zero hs, mul_zero, mul_zero, add_zero, hV2']
    have hVb : B*b*(R^2-r^2)/2 ≤ b*R^2 := by
      have H : B ≤ 2 := by unfold B; linarith
      have hNb := mul_le_mul_of_nonneg_right H (mul_nonneg hb (sq_nonneg R))
      nlinarith [mul_nonneg (mul_nonneg hB hb) (sq_nonneg r)]
    exact add_le_add hVb (ambient_logistic_second_moment hs)

end DiffusionLower.Revision20261203
