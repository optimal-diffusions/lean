import DiffusionLower.Revision20261203.CompactGaussianMass
import DiffusionLower.Revision20261203.CompactGaussianScale
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The two heat laws come from a single pair of time-independent compact
latent probability measures. The coordinate embedding is y ↦ √δ y. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Interval

namespace DiffusionLower.Revision20261203

noncomputable def compactTailPrior (r R b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc r R)).withDensity (fun y => ENNReal.ofReal (b/y))

noncomputable def compactPrior (r R b A B : ℝ) : Measure ℝ :=
  ENNReal.ofReal A • Measure.dirac 0 + ENNReal.ofReal B • compactTailPrior r R b

private theorem prior_weight_measurable (b : ℝ) :
    Measurable (fun y : ℝ => ENNReal.ofReal (b/y)) :=
  (measurable_const.div measurable_id).ennreal_ofReal

theorem compact_tail_prior_integral {r R b : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (compactTailPrior r R b) ∧
      (∫ y, f y ∂compactTailPrior r R b) = b * ∫ y in r..R, f y/y := by
  let ν : Measure ℝ := volume.restrict (Ioc r R)
  have hF : IntervalIntegrable (fun y => f y/y) volume r R :=
    ContinuousOn.intervalIntegrable_of_Icc hrR
      (hf.continuousOn.div continuousOn_id (fun y hy => (hr.trans_le hy.1).ne'))
  have he : (fun y => (ENNReal.ofReal (b/y)).toReal • f y) =ᵐ[ν]
      (fun y => b*(f y/y)) := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    apply Eventually.of_forall
    intro y hy
    change (ENNReal.ofReal (b/y)).toReal • f y = b * (f y/y)
    rw [ENNReal.toReal_ofReal (div_nonneg hb (hr.trans hy.1).le), smul_eq_mul]
    ring
  have hi : Integrable (fun y => (ENNReal.ofReal (b/y)).toReal • f y) ν :=
    (hF.1.const_mul b).congr he.symm
  have hm := prior_weight_measurable b
  have htop : ∀ᵐ y ∂ν, ENNReal.ofReal (b/y) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  refine ⟨(integrable_withDensity_iff_integrable_smul' hm htop).2 hi, ?_⟩
  unfold compactTailPrior
  rw [integral_withDensity_eq_integral_toReal_smul hm htop, integral_congr_ae he,
    integral_const_mul, intervalIntegral.integral_of_le hrR]

theorem compact_prior_integral {r R b A B : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (compactPrior r R b A B) ∧
      (∫ y, f y ∂compactPrior r R b A B) =
        A*f 0 + B*(b*∫ y in r..R, f y/y) := by
  obtain ⟨hi, hInt⟩ := compact_tail_prior_integral hr hrR hb hf
  have hD : Integrable f (Measure.dirac 0) := integrable_dirac enorm_lt_top
  have hI1 := hD.smul_measure (ENNReal.ofReal_ne_top (r := A))
  have hI2 := hi.smul_measure (ENNReal.ofReal_ne_top (r := B))
  refine ⟨hI1.add_measure hI2, ?_⟩
  unfold compactPrior
  rw [integral_add_measure hI1 hI2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hB, integral_dirac, hInt]
  rfl

theorem compact_prior_probability {r R b A B : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMass : A+B*(b*Real.log (R/r)) = 1) :
    IsProbabilityMeasure (compactPrior r R b A B) := by
  refine ⟨?_⟩
  have h := (compact_prior_integral hr hrR hb hA hB
    (continuous_const (y := (1:ℝ)))).2
  simp only [integral_const, smul_eq_mul, mul_one, one_div] at h
  rw [integral_inv_of_pos hr (hr.trans_le hrR), hMass] at h
  rw [measureReal_def, ← ENNReal.toReal_one] at h
  have hFinite : (compactPrior r R b A B) univ ≠ ⊤ := by
    intro he
    rw [he, ENNReal.toReal_top, ENNReal.toReal_one] at h
    norm_num at h
  exact (ENNReal.toReal_eq_toReal_iff' hFinite ENNReal.one_ne_top).1 h

theorem compact_prior_ae_mem {r R b A B : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∀ᵐ y ∂compactPrior r R b A B, y ∈ Icc (0:ℝ) R := by
  unfold compactPrior
  apply ae_add_measure_iff.2
  constructor
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact ⟨le_rfl, hr.le.trans hrR⟩
  · apply Measure.ae_smul_measure
    unfold compactTailPrior
    apply (ae_withDensity_iff (prior_weight_measurable b)).2
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact Eventually.of_forall (fun y hy _ => ⟨hr.le.trans hy.1.le, hy.2⟩)

/-- Exact second moment of the original embedded prior, so the small mass
of the compact tail is retained rather than replacing it by a support bound. -/
theorem compact_prior_second_moment {r R b A B δ : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) :
    let f := fun y => (Real.sqrt δ*y)^2
    Integrable f (compactPrior r R b A B) ∧
      (∫ y, f y ∂compactPrior r R b A B) = δ*B*b*(R^2-r^2)/2 := by
  let f := fun y => (Real.sqrt δ*y)^2
  have hf : Continuous f := (continuous_const.mul continuous_id).pow 2
  obtain ⟨hi, hI⟩ := compact_prior_integral hr hrR hb hA hB hf
  refine ⟨hi, ?_⟩
  have he : (∫ y in r..R, f y/y) = ∫ y in r..R, δ*y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hrR] at hy
    have hy0 := (hr.trans_le hy.1).ne'
    change (Real.sqrt δ*y)^2/y = _
    rw [mul_pow, Real.sq_sqrt hδ]
    field_simp
  rw [hI, he, intervalIntegral.integral_const_mul, integral_id]
  unfold f
  ring

/-- True scalar Gaussian smoothing after the physical embedding; t is the
noise variance, not the standard deviation. -/
noncomputable def compactHeatDensity (μ : Measure ℝ) (δ t x : ℝ) : ℝ :=
  ∫ y, gaussianPDFReal (Real.sqrt δ*y) (Real.toNNReal t) x ∂μ

private theorem compact_normal_true_scale {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (x y : ℝ) :
    gaussianPDFReal (Real.sqrt δ*y) (Real.toNNReal t) x =
      compactNormal (x/Real.sqrt t - Real.sqrt (δ/t)*y)/Real.sqrt t := by
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hk := gaussianPDFReal_inv_mul (μ := (Real.sqrt (δ/t)*y)) (v := (1:ℝ≥0)) hs.ne' x
  have hμ : s*(Real.sqrt (δ/t)*y) = Real.sqrt δ*y := by
    rw [Real.sqrt_div hδ.le]
    change s*(Real.sqrt δ/s*y) = _
    field_simp [hs.ne']
  have hv : NNReal.mk (s^2) (sq_nonneg s) = Real.toNNReal t := by
    apply NNReal.eq
    change s^2 = (Real.toNNReal t : ℝ)
    rw [Real.coe_toNNReal _ ht.le, Real.sq_sqrt ht.le]
  simp only [hμ, mul_one, hv, abs_of_pos hs] at hk
  rw [show s⁻¹*x=x/s by ring] at hk
  change _ = compactNormal (x/s - Real.sqrt (δ/t)*y)/s
  have hStd : compactNormal (x/s - Real.sqrt (δ/t)*y) =
      gaussianPDFReal (Real.sqrt (δ/t)*y) 1 (x/s) := by
    simpa only [compactNormal, zero_add] using
      (gaussianPDFReal_sub (μ := 0) (v := 1) (x/s) (Real.sqrt (δ/t)*y))
  rw [hStd, hk]
  exact (mul_div_cancel_left₀ _ hs.ne').symm

theorem compact_heat_density_eq {r R b β h δ t : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hh : 0 ≤ h) (hδ : 0 < δ) (ht : 0 < t) (x : ℝ) :
    let c := Real.sqrt (δ/t)
    let s := Real.sqrt t
    let P := compactPrior r R b (1-β) 1
    let Q := compactPrior r R b ((1-β)/(1+h*β)) ((1+h)/(1+h*β))
    compactHeatDensity P δ t x = compactDilateDensity (compactBase (c*r) (c*R) b β) s x ∧
    compactHeatDensity Q δ t x = compactDilateDensity (compactChanged (c*r) (c*R) b β h) s x := by
  let c := Real.sqrt (δ/t)
  let s := Real.sqrt t
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hδ ht)
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hv : 0 < 1+h*β := by positivity
  let f := fun y => compactNormal (x/s - c*y)/s
  have hf : Continuous f :=
    (compactNormal_continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).div_const s
  have hu : (∫ y in r..R, f y/y) =
      (∫ u in c*r..c*R, compactNormal (x/s-u)/u)/s := by
    let g := fun u => compactNormal (x/s-u)/u
    have he : (∫ y in r..R, f y/y) = ∫ y in r..R, (c/s)*g (c*y) := by
      apply intervalIntegral.integral_congr
      intro y _
      unfold f g
      by_cases hy : y = 0
      · simp [hy]
      · field_simp [hc.ne', hs.ne', hy]
    rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g hc.ne',
      smul_eq_mul]
    change c/s * (c⁻¹ * ∫ u in c*r..c*R, g u) = (∫ u in c*r..c*R, g u)/s
    field_simp [hc.ne', hs.ne']
  have hReal (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
      compactHeatDensity (compactPrior r R b A B) δ t x =
        A * (compactNormal (x/s)/s) + B*(compactTail (c*r) (c*R) b (x/s)/s) := by
    unfold compactHeatDensity
    simp_rw [compact_normal_true_scale hδ ht]
    change (∫ y, f y ∂compactPrior r R b A B) = _
    rw [(compact_prior_integral hr hrR hb hA hB hf).2, hu]
    unfold f compactTail logUniformTail
    simp only [mul_zero, sub_zero]
    ring
  refine ⟨?_, ?_⟩
  · rw [hReal _ _ (sub_nonneg.mpr hβ1.le) zero_le_one]
    unfold compactDilateDensity compactBase
    ring
  · rw [hReal _ _ (div_nonneg (sub_nonneg.mpr hβ1.le) hv.le) (by positivity)]
    unfold compactDilateDensity compactChanged
    ring

end DiffusionLower.Revision20261203
