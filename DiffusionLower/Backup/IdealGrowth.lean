import DiffusionLower.Backup.IdealPath

/-!
# Qualitative growth of the actual smoothed mean and log density

The probability-only growth contract was independently reviewed by
`backup_reuse` and released by the coordinator on 2026-10-17; see source
dependencies Section 12. Additive constants here depend on the prior and
variance and are used only to establish integrability, never accuracy budgets.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup
variable {d : ℕ}

def physicalLikelihood (π : Measure (Euc d)) (t : ℝ) (x : Euc d) : ℝ :=
  ∫ z, Real.exp (-‖x-z‖^2/(2*t)) ∂π

theorem integrable_physicalLikelihood_weight (π : Measure (Euc d))
    [IsProbabilityMeasure π] {t : ℝ} (ht : 0 < t) (x : Euc d) :
    Integrable (fun z => Real.exp (-‖x-z‖^2/(2*t))) π := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem physicalLikelihood_pos (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) (x : Euc d) : 0 < physicalLikelihood π t x :=
  integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le)
    (integrable_physicalLikelihood_weight π ht x) |>.mpr (by simp [Function.support])

theorem physicalLikelihood_le_one (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) (x : Euc d) : physicalLikelihood π t x ≤ 1 := by
  have h := integral_mono (integrable_physicalLikelihood_weight π ht x)
    (integrable_const (1:ℝ)) (fun z =>
      Real.exp_le_one_iff.mpr (show -‖x-z‖^2/(2*t) ≤ 0 from
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  simpa only [physicalLikelihood,integral_const,probReal_univ,one_smul] using h

theorem smoothedDensity_eq_likelihood (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t : ℝ) (x : Euc d) :
    smoothedDensity π t x = (2*Real.pi*t)^(-(d:ℝ)/2)*physicalLikelihood π t x := by
  unfold smoothedDensity gaussianKernel physicalLikelihood
  rw [integral_const_mul]

/-- A positive prior ball supplies an actual global lower likelihood envelope. -/
theorem physicalLikelihood_lower (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t R : ℝ} (ht : 0 < t) (_hR : 0 ≤ R) (x : Euc d) :
    π.real (Metric.ball 0 R)*Real.exp (-‖x‖^2/t-R^2/t) ≤ physicalLikelihood π t x := by
  have hi := integrable_physicalLikelihood_weight π ht x
  have hb (z : Euc d) (hz : z ∈ Metric.ball 0 R) :
      Real.exp (-‖x‖^2/t-R^2/t) ≤ Real.exp (-‖x-z‖^2/(2*t)) := by
    have hzn : ‖z‖ ≤ R := by
      exact le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
    have hn := norm_sub_le x z
    have hs : ‖x-z‖^2 ≤ 2*‖x‖^2+2*R^2 := by
      have hn' : ‖x-z‖ ≤ ‖x‖+R := hn.trans (by linarith)
      nlinarith [sq_nonneg (‖x‖-R),norm_nonneg (x-z),norm_nonneg x]
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0 < 2*t)).mpr
    field_simp
    nlinarith
  have hm := setIntegral_mono_on (integrable_const _)
    hi.integrableOn measurableSet_ball hb
  have hl := setIntegral_le_integral hi (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)
    (s := Metric.ball 0 R)
  have hm' : π.real (Metric.ball 0 R)*Real.exp (-‖x‖^2/t-R^2/t) ≤
      ∫ z in Metric.ball 0 R, Real.exp (-‖x-z‖^2/(2*t)) ∂π := by
    simpa only [setIntegral_const,smul_eq_mul] using hm
  exact hm'.trans hl

/-- The uniform quadratic coefficient is explicit; only the additive constant depends on π. -/
theorem exists_physicalLikelihood_lower (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Euc d,
      Real.exp (-‖x‖^2/t-K) ≤ physicalLikelihood π t x := by
  obtain ⟨n,hn⟩ := exists_pos_ball (μ := π) (0 : Euc d) (IsProbabilityMeasure.ne_zero π)
  let p : ℝ := π.real (Metric.ball 0 (n:ℝ))
  have hp : 0 < p := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  have hp1 : p ≤ 1 := measureReal_le_one
  let K : ℝ := (n:ℝ)^2/t-Real.log p
  have hK : 0 ≤ K := by
    have hl : Real.log p ≤ 0 := Real.log_nonpos hp.le hp1
    exact sub_nonneg.mpr (hl.trans (div_nonneg (sq_nonneg _) ht.le))
  refine ⟨K,hK,fun x => ?_⟩
  have he : Real.exp (-‖x‖^2/t-K) = p*Real.exp (-‖x‖^2/t-(n:ℝ)^2/t) := by
    dsimp [K]
    rw [show -‖x‖^2/t-((n:ℝ)^2/t-Real.log p) =
      Real.log p+(-‖x‖^2/t-(n:ℝ)^2/t) by ring,Real.exp_add,Real.exp_log hp]
  rw [he]
  exact physicalLikelihood_lower π ht (Nat.cast_nonneg n) x

/-- The actual posterior exponential residual is bounded by the reciprocal likelihood. -/
theorem posterior_residual_exp_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (‖z-x‖^2/(4*t)))
      ∂Dense.PhysicalChannel.posterior π t x) ≤
      ENNReal.ofReal (physicalLikelihood π t x)⁻¹ := by
  have hL := physicalLikelihood_pos π ht x
  have hA : 0 < (2*Real.pi*t)^(-(d:ℝ)/2) := Real.rpow_pos_of_pos (by positivity) _
  have hd : Measurable (fun z : Euc d => ENNReal.ofReal
      (gaussianKernel d t (x-z)/smoothedDensity π t x)) := by
    unfold gaussianKernel
    fun_prop
  have he (z : Euc d) : (gaussianKernel d t (x-z)/smoothedDensity π t x)*
      Real.exp (‖z-x‖^2/(4*t)) =
      Real.exp (-‖x-z‖^2/(4*t))/physicalLikelihood π t x := by
    rw [smoothedDensity_eq_likelihood]
    unfold gaussianKernel
    rw [norm_sub_rev z x]
    have hex : Real.exp (-‖x-z‖^2/(2*t))*Real.exp (‖x-z‖^2/(4*t)) =
        Real.exp (-‖x-z‖^2/(4*t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    field_simp
    simpa only [neg_div,mul_comm t 4] using hex
  rw [Dense.PhysicalChannel.posterior_eq_withDensity π ht,
    lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop)]
  calc
    _ ≤ ∫⁻ _ : Euc d, ENNReal.ofReal (physicalLikelihood π t x)⁻¹ ∂π := by
      apply lintegral_mono
      intro z
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (div_pos (gaussianKernel_pos ht _)
        (Dense.PhysicalChannel.smoothedDensity_pos π ht x)).le,he]
      apply ENNReal.ofReal_le_ofReal
      have hexp : Real.exp (-‖x-z‖^2/(4*t)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      simpa only [one_div] using div_le_div_of_nonneg_right hexp hL.le
    _ = _ := by simp

theorem physicalMean_offset_sq_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t K : ℝ} (ht : 0 < t)
    (hK : ∀ x : Euc d, Real.exp (-‖x‖^2/t-K) ≤ physicalLikelihood π t x) (x : Euc d) :
    ‖Dense.PhysicalChannel.posteriorMean π t x-x‖^2 ≤ 4*‖x‖^2+4*t*K := by
  have hj := (physicalPosterior_mean_exp_le π ht (by positivity : 0 < 4*t) x x).trans
    (posterior_residual_exp_le π ht x)
  have hr : Real.exp (‖Dense.PhysicalChannel.posteriorMean π t x-x‖^2/(4*t)) ≤
      (physicalLikelihood π t x)⁻¹ :=
    (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (physicalLikelihood_pos π ht x).le)).mp hj
  have hinv := inv_anti₀ (Real.exp_pos _) (hK x)
  have hex : (Real.exp (-‖x‖^2/t-K))⁻¹ = Real.exp (‖x‖^2/t+K) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hex] at hinv
  have hs := Real.exp_le_exp.mp (hr.trans hinv)
  have hs' := (div_le_iff₀ (by positivity : 0 < 4*t)).mp hs
  have heq : (‖x‖^2/t+K)*(4*t) = 4*‖x‖^2+4*t*K := by field_simp
  rwa [heq] at hs'

/-- The slope is absolute; the finite additive constant is only for integrability. -/
theorem exists_physicalMean_linear_growth (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc d,
      ‖Dense.PhysicalChannel.posteriorMean π t x‖ ≤ 3*‖x‖+C := by
  obtain ⟨K,hK,hL⟩ := exists_physicalLikelihood_lower π ht
  refine ⟨Real.sqrt (4*t*K),Real.sqrt_nonneg _,fun x => ?_⟩
  have hs := physicalMean_offset_sq_le π ht hL x
  have hsq := Real.sq_sqrt (show 0 ≤ 4*t*K by positivity)
  have hn : ‖Dense.PhysicalChannel.posteriorMean π t x-x‖ ≤
      2*‖x‖+Real.sqrt (4*t*K) := by
    nlinarith [norm_nonneg (Dense.PhysicalChannel.posteriorMean π t x-x),
      norm_nonneg x,Real.sqrt_nonneg (4*t*K)]
  have ht' := norm_add_le (Dense.PhysicalChannel.posteriorMean π t x-x) x
  simp only [sub_add_cancel] at ht'
  linarith

theorem exists_log_smoothedDensity_growth (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc d,
      |Real.log (smoothedDensity π t x)| ≤ ‖x‖^2/t+C := by
  obtain ⟨K,hK,hL⟩ := exists_physicalLikelihood_lower π ht
  let A : ℝ := (2*Real.pi*t)^(-(d:ℝ)/2)
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨|Real.log A|+K,by positivity,fun x => ?_⟩
  have hlog : Real.log (physicalLikelihood π t x) ≤ 0 :=
    Real.log_nonpos (physicalLikelihood_pos π ht x).le (physicalLikelihood_le_one π ht x)
  have hlower := Real.log_le_log (Real.exp_pos _) (hL x)
  rw [Real.log_exp] at hlower
  simp only [neg_div] at hlower
  rw [smoothedDensity_eq_likelihood,Real.log_mul hA.ne'
    (physicalLikelihood_pos π ht x).ne']
  have ha := abs_add_le (Real.log A) (Real.log (physicalLikelihood π t x))
  rw [abs_of_nonpos hlog] at ha
  change |Real.log A+Real.log (physicalLikelihood π t x)| ≤ _
  linarith

/-- One qualitative constant satisfies both reviewed growth conclusions. -/
theorem exists_ideal_growth (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc d,
      ‖Dense.PhysicalChannel.posteriorMean π t x‖ ≤ 3*‖x‖+C ∧
      |Real.log (smoothedDensity π t x)| ≤ ‖x‖^2/t+C := by
  obtain ⟨C₁,hC₁,h₁⟩ := exists_physicalMean_linear_growth π ht
  obtain ⟨C₂,hC₂,h₂⟩ := exists_log_smoothedDensity_growth π ht
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,fun x => ⟨?_,?_⟩⟩
  · linarith [h₁ x]
  · linarith [h₂ x]

end DiffusionLower.Backup
