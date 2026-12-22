import SqrtDiffusion.Channel.GaussianCell
/-! Real-power moment consequences of one exponential-moment bound. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
lemma rpow_le_exponential_shift_bound {x C K q : ℝ} (hx : 0 ≤ x)
    (hC : 0 < C) (hK : 0 ≤ K) (hq : 1 ≤ q) :
    x ^ q ≤ (C*(K+q)) ^ q * (1+Real.exp (x/C-K)) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hA : 0 < C*(K+q) := mul_pos hC (by linarith)
  by_cases hxa : x ≤ C*(K+q)
  · exact (Real.rpow_le_rpow hx hxa hq0.le).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hA.le _) (by linarith [Real.exp_pos (x/C-K)]))
  · have hxa : C*(K+q) < x := lt_of_not_ge hxa
    have hx0 : 0 < x := hA.trans hxa
    have hl := Real.log_le_sub_one_of_pos (div_pos hx0 hA)
    rw [Real.log_div hx0.ne' hA.ne'] at hl
    have hm := mul_le_mul_of_nonneg_right hl hq0.le
    have hr : (x / (C*(K+q))-1)*q ≤ x/C-K := by
      rw [le_sub_iff_add_le]
      apply (le_div_iff₀ hC).mpr
      have hratio : (x / (C*(K+q)))*(C*(K+q)) = x := div_mul_cancel₀ _ hA.ne'
      have hdiv : 1 ≤ x / (C*(K+q)) := (le_div_iff₀ hA).mpr (by simpa using hxa.le)
      have hp := mul_nonneg hK (sub_nonneg.mpr hdiv)
      nlinarith
    have hb : x^q ≤ (C*(K+q))^q * Real.exp (x/C-K) := by
      rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hA, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hm.trans hr]
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (x/C-K)]) (Real.rpow_nonneg hA.le _))
lemma integrable_rpow_and_bound_of_exponential {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {C K q : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hq : 1 ≤ q)
    (he : Integrable (fun x => Real.exp (f x/C)) μ)
    (hb : (∫ x, Real.exp (f x/C) ∂μ) ≤ Real.exp K) :
    Integrable (fun x => (f x)^q) μ ∧
      (∫ x, (f x)^q ∂μ) ≤ 2*(C*(K+q))^q := by
  have hq0 : 0 ≤ q := by linarith
  have he' : Integrable (fun x => Real.exp (f x/C-K)) μ := by
    simp_rw [Real.exp_sub]
    exact he.div_const _
  have hd := ((integrable_const (1:ℝ)).add he').const_mul ((C*(K+q))^q)
  have hp : ∀ x, (f x)^q ≤ (C*(K+q))^q * (1+Real.exp (f x/C-K)) :=
    fun x => rpow_le_exponential_shift_bound (hn x) hC hK hq
  have hi : Integrable (fun x => (f x)^q) μ := hd.mono' (by fun_prop) (by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hn x) _)]
    exact hp x)
  refine ⟨hi, (integral_mono hi hd hp).trans ?_⟩
  simp only [Pi.add_apply] at hd ⊢
  rw [integral_const_mul, integral_add (integrable_const 1) he']
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have heq : (∫ x, Real.exp (f x/C-K) ∂μ) = (∫ x, Real.exp (f x/C) ∂μ)/Real.exp K := by
    simp_rw [Real.exp_sub]; rw [integral_div]
  rw [heq]
  have hh : (∫ x, Real.exp (f x/C) ∂μ)/Real.exp K ≤ 1 :=
    (div_le_one (Real.exp_pos _)).mpr hb
  nlinarith [Real.rpow_nonneg (show 0 ≤ C*(K+q) by positivity) q]
lemma rpow_moment_root_le_of_exponential {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {C K q : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hq : 1 ≤ q)
    (he : Integrable (fun x => Real.exp (f x/C)) μ)
    (hb : (∫ x, Real.exp (f x/C) ∂μ) ≤ Real.exp K) :
    (∫ x, (f x)^q ∂μ)^(q⁻¹) ≤ 2*C*(K+q) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hA : 0 ≤ C*(K+q) := by positivity
  have h := Real.rpow_le_rpow
    (integral_nonneg (fun x => Real.rpow_nonneg (hn x) q))
    (integrable_rpow_and_bound_of_exponential μ f hf hn hC hK hq he hb).2
    (inv_nonneg.mpr hq0.le)
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (Real.rpow_nonneg hA _),
    ← Real.rpow_mul hA, mul_inv_cancel₀ hq0.ne', Real.rpow_one] at h
  have htwo : (2:ℝ)^(q⁻¹) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (inv_le_one_of_one_le₀ hq))
  exact h.trans ((mul_le_mul_of_nonneg_right htwo hA).trans_eq (by ring))
lemma eLpNorm_le_of_exponential {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {C K q : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hq : 1 ≤ q)
    (he : Integrable (fun x => Real.exp (f x/C)) μ)
    (hb : (∫ x, Real.exp (f x/C) ∂μ) ≤ Real.exp K) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (2*C*(K+q)) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hi := (integrable_rpow_and_bound_of_exponential μ f hf hn hC hK hq he hb).1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hq0.le, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hn _),
    ENNReal.ofReal_rpow_of_nonneg (hn _) hq0.le]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hn x) q)),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (hn x) q)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [one_div] using rpow_moment_root_le_of_exponential μ f hf hn hC hK hq he hb)
lemma memLp_of_exponential {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {C K q : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hq : 1 ≤ q)
    (he : Integrable (fun x => Real.exp (f x/C)) μ)
    (hb : (∫ x, Real.exp (f x/C) ∂μ) ≤ Real.exp K) :
    MemLp f (ENNReal.ofReal q) μ :=
  lt_of_le_of_lt (eLpNorm_le_of_exponential μ f hf hn hC hK hq he hb) ENNReal.ofReal_lt_top
end SqrtDiffusion.Channel
