import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Relative entropy from bounded measurable exponential tests

All underlying spaces are arbitrary measurable spaces. Relative entropy is ENNReal-valued,
so the statements include singular measures and infinite relative entropy.
-/
noncomputable section
namespace SqrtDiffusion.Probability
open MeasureTheory InformationTheory Set Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integrable_of_bounded_measurable (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)

omit [MeasurableSpace Ω] in
private theorem norm_exp_bound (f : Ω → ℝ) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (x : Ω) :
    ‖Real.exp (f x)‖ ≤ Real.exp B := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB x))

private theorem mul_sub_exp_le_klFun (r t : ℝ) (hr : 0 ≤ r) :
    r * t - (Real.exp t - 1) ≤ klFun r := by
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h, klFun_zero]
    nlinarith [Real.exp_pos t]
  · have hy := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - Real.log r)) hr
    rw [Real.exp_sub, Real.exp_log h] at hy
    have he : r * (Real.exp t / r) = Real.exp t := by field_simp
    rw [he] at hy
    dsimp [klFun]
    nlinarith

/-- Every globally bounded measurable exponential test lies below relative entropy. -/
theorem bounded_exp_test_le_klDiv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    ENNReal.ofReal ((∫ x, f x ∂P) - ∫ x, (Real.exp (f x) - 1) ∂Q) ≤ klDiv P Q := by
  by_cases hk : klDiv P Q = ∞
  · simp [hk]
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hk
  have hfP := integrable_of_bounded_measurable P f hf B hB
  have hexp := integrable_of_bounded_measurable Q (fun x => Real.exp (f x))
    hf.exp (Real.exp B) (norm_exp_bound f B hB)
  have he : Integrable (fun x => Real.exp (f x) - 1) Q := hexp.sub (integrable_const 1)
  have hrf : Integrable (fun x => (P.rnDeriv Q x).toReal * f x) Q :=
    (integrable_toReal_rnDeriv_mul_iff hac).mpr hfP
  have hkint : Integrable (fun x => klFun (P.rnDeriv Q x).toReal) Q :=
    (integrable_klFun_rnDeriv_iff hac).mpr hint
  calc
    ENNReal.ofReal ((∫ x, f x ∂P) - ∫ x, (Real.exp (f x) - 1) ∂Q)
      = ENNReal.ofReal (∫ x, (P.rnDeriv Q x).toReal * f x - (Real.exp (f x) - 1) ∂Q) := by
          rw [integral_sub hrf he, integral_toReal_rnDeriv_mul hac]
    _ ≤ ENNReal.ofReal (∫ x, klFun (P.rnDeriv Q x).toReal ∂Q) := by
      apply ENNReal.ofReal_le_ofReal
      exact integral_mono (hrf.sub he) hkint (fun x =>
        mul_sub_exp_le_klFun _ _ ENNReal.toReal_nonneg)
    _ = klDiv P Q := by
      rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hac, hint⟩]


private theorem ac_of_bounded_exp_tests (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h : ∀ (f : Ω → ℝ), Measurable f → ∀ B : ℝ, (∀ x, ‖f x‖ ≤ B) →
      ENNReal.ofReal ((∫ x, f x ∂P) - ∫ x, (Real.exp (f x) - 1) ∂Q) ≤ C) : P ≪ Q := by
  classical
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hQs
  have haes : ∀ᵐ x ∂Q, x ∉ s := by simpa [ae_iff] using hQs
  have ht (t : ℝ) : P.real s * t ≤ C.toReal := by
    have hb (x : Ω) : ‖s.indicator (fun _ => t) x‖ ≤ |t| := by
      by_cases hx : x ∈ s <;> simp [Set.indicator, hx, Real.norm_eq_abs]
    have htest := h (s.indicator (fun _ => t)) (measurable_const.indicator hs) |t| hb
    have hzero : (∫ x, (Real.exp (s.indicator (fun _ => t) x) - 1) ∂Q) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [haes] with x hx
      simp [Set.indicator, hx]
    rw [integral_indicator_const t hs, smul_eq_mul, hzero, sub_zero] at htest
    exact (ENNReal.ofReal_le_iff_le_toReal hC).mp htest
  have hp : P.real s = 0 := by
    by_contra hp
    have ht' := ht ((C.toReal + 1) / P.real s)
    have he : P.real s * ((C.toReal + 1) / P.real s) = C.toReal + 1 := by field_simp
    rw [he] at ht'
    linarith
  rcases (ENNReal.toReal_eq_zero_iff (P s)).mp hp with hp | hp
  · exact hp
  · exact False.elim (measure_ne_top P s hp)

private def entropyTruncation (n : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then -(n : ℝ) else if |Real.log r| ≤ (n : ℝ) then Real.log r else 0

private theorem measurable_entropyTruncation (n : ℕ) : Measurable (entropyTruncation n) := by
  classical
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  exact Measurable.ite (measurableSet_le (measurable_norm.comp Real.measurable_log) measurable_const)
    Real.measurable_log measurable_const

private theorem norm_entropyTruncation_le (n : ℕ) (r : ℝ) :
    ‖entropyTruncation n r‖ ≤ (n : ℝ) := by
  unfold entropyTruncation
  split_ifs with h0 hn
  · simp
  · exact hn
  · simp

private theorem entropyTruncation_nonneg (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ r * entropyTruncation n r - (Real.exp (entropyTruncation n r) - 1) := by
  unfold entropyTruncation
  split_ifs with h0 hn
  · simp only [h0, zero_mul]
    have he : Real.exp (-(n : ℝ)) ≤ 1 := by
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
    linarith
  · rw [Real.exp_log (lt_of_le_of_ne hr (Ne.symm h0))]
    have hk := klFun_nonneg hr
    dsimp [klFun] at hk
    linarith
  · simp

private theorem tendsto_entropyTruncation (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n => r * entropyTruncation n r - (Real.exp (entropyTruncation n r) - 1))
      atTop (𝓝 (klFun r)) := by
  by_cases h0 : r = 0
  · have he : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub he
    convert hh using 1 <;> simp [entropyTruncation, h0, klFun_zero, sub_eq_add_neg, add_comm]
  · apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop |Real.log r|)] with n hn
    simp [entropyTruncation, h0, hn, Real.exp_log (lt_of_le_of_ne hr (Ne.symm h0)), klFun]
    ring


/-- Bounded measurable exponential tests characterize even singular or infinite relative entropy. -/
theorem klDiv_le_of_bounded_exp_tests (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (C : ℝ≥0∞)
    (h : ∀ (f : Ω → ℝ), Measurable f → ∀ B : ℝ, (∀ x, ‖f x‖ ≤ B) →
      ENNReal.ofReal ((∫ x, f x ∂P) - ∫ x, (Real.exp (f x) - 1) ∂Q) ≤ C) :
    klDiv P Q ≤ C := by
  by_cases hC : C = ∞
  · simp [hC]
  have hac := ac_of_bounded_exp_tests P Q C hC h
  let r : Ω → ℝ := fun x => (P.rnDeriv Q x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv P Q).ennreal_toReal
  let f : ℕ → Ω → ℝ := fun n x => entropyTruncation n (r x)
  have hf (n : ℕ) : Measurable (f n) := (measurable_entropyTruncation n).comp hr
  have hb (n : ℕ) (x : Ω) : ‖f n x‖ ≤ (n : ℝ) := norm_entropyTruncation_le n (r x)
  let g : ℕ → Ω → ℝ := fun n x => r x * f n x - (Real.exp (f n x) - 1)
  have hg (n : ℕ) : Measurable (g n) := (hr.mul (hf n)).sub ((hf n).exp.sub measurable_const)
  have hgn (n : ℕ) (x : Ω) : 0 ≤ g n x := entropyTruncation_nonneg n (r x) ENNReal.toReal_nonneg
  have hgi (n : ℕ) : Integrable (g n) Q := by
    have hfP := integrable_of_bounded_measurable P (f n) (hf n) n (hb n)
    have hrf : Integrable (fun x => r x * f n x) Q :=
      (integrable_toReal_rnDeriv_mul_iff hac).mpr hfP
    have he : Integrable (fun x => Real.exp (f n x) - 1) Q :=
      (integrable_of_bounded_measurable Q (fun x => Real.exp (f n x)) (hf n).exp
        (Real.exp n) (norm_exp_bound (f n) n (hb n))).sub (integrable_const 1)
    exact hrf.sub he
  have hgb (n : ℕ) : (∫⁻ x, ENNReal.ofReal (g n x) ∂Q) ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi n) (ae_of_all _ (hgn n))]
    have hfP := integrable_of_bounded_measurable P (f n) (hf n) n (hb n)
    have hrf : Integrable (fun x => r x * f n x) Q :=
      (integrable_toReal_rnDeriv_mul_iff hac).mpr hfP
    have he : Integrable (fun x => Real.exp (f n x) - 1) Q :=
      (integrable_of_bounded_measurable Q (fun x => Real.exp (f n x)) (hf n).exp
        (Real.exp n) (norm_exp_bound (f n) n (hb n))).sub (integrable_const 1)
    change ENNReal.ofReal (∫ x, r x * f n x - (Real.exp (f n x) - 1) ∂Q) ≤ C
    rw [integral_sub hrf he, integral_toReal_rnDeriv_mul hac]
    exact h (f n) (hf n) n (hb n)
  have ht (x : Ω) : Tendsto (fun n => ENNReal.ofReal (g n x)) atTop
      (𝓝 (ENNReal.ofReal (klFun (r x)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_entropyTruncation (r x) ENNReal.toReal_nonneg)
  calc
    klDiv P Q = ∫⁻ x, ENNReal.ofReal (klFun (r x)) ∂Q := klDiv_eq_lintegral_klFun_of_ac hac
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂Q :=
      lintegral_congr (fun x => (ht x).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂Q) atTop :=
      lintegral_liminf_le (fun n => (hg n).ennreal_ofReal)
    _ ≤ C := liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall hgb))


/-- Relative entropy is lower semicontinuous under convergence of bounded measurable tests.
No topology or countability assumption is imposed on the measurable sample space. -/
theorem klDiv_le_liminf_of_bounded_tests (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (Pn Qn : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, IsProbabilityMeasure (Qn n)]
    (hP : ∀ (f : Ω → ℝ), Measurable f → ∀ B : ℝ, (∀ x, ‖f x‖ ≤ B) →
      Tendsto (fun n => ∫ x, f x ∂Pn n) atTop (𝓝 (∫ x, f x ∂P)))
    (hQ : ∀ (f : Ω → ℝ), Measurable f → ∀ B : ℝ, (∀ x, ‖f x‖ ≤ B) →
      Tendsto (fun n => ∫ x, f x ∂Qn n) atTop (𝓝 (∫ x, f x ∂Q))) :
    klDiv P Q ≤ liminf (fun n => klDiv (Pn n) (Qn n)) atTop := by
  apply klDiv_le_of_bounded_exp_tests
  intro f hf B hb
  have he : Measurable (fun x => Real.exp (f x) - 1) := hf.exp.sub measurable_const
  have heb (x : Ω) : ‖Real.exp (f x) - 1‖ ≤ Real.exp B + 1 := by
    calc
      ‖Real.exp (f x) - 1‖ ≤ ‖Real.exp (f x)‖ + ‖(1 : ℝ)‖ := norm_sub_le _ _
      _ ≤ Real.exp B + 1 := add_le_add (norm_exp_bound f B hb x) (by simp)
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hP f hf B hb).sub (hQ (fun x => Real.exp (f x) - 1) he (Real.exp B + 1) heb))
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall (fun n =>
    bounded_exp_test_le_klDiv (Pn n) (Qn n) f hf B hb))

/-- A bounded measurable test converges under any measurable maps that eventually fix
almost every point. The eventual index may depend on the point. -/
theorem tendsto_integral_map_of_eventually_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℕ → Ω → Ω) (hS : ∀ n, Measurable (S n))
    (heq : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, S n x = x)
    (f : Ω → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    Tendsto (fun n => ∫ x, f x ∂P.map (S n)) atTop (𝓝 (∫ x, f x ∂P)) := by
  have ht : Tendsto (fun n => ∫ x, f (S n x) ∂P) atTop (𝓝 (∫ x, f x ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : Ω => B)
    · intro n
      exact (hf.comp (hS n)).aestronglyMeasurable
    · exact integrable_const B
    · intro n
      exact ae_of_all _ (fun x => hb (S n x))
    · filter_upwards [heq] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      exact (congrArg f hn).symm
  convert ht using 1
  funext n
  exact integral_map (hS n).aemeasurable hf.aestronglyMeasurable

/-- Entropy lower bound for fixed laws observed through eventually identical measurable maps.
The P- and Q-almost-everywhere eventual identities are separate assumptions. -/
theorem klDiv_le_liminf_map_of_eventually_eq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S : ℕ → Ω → Ω) (hS : ∀ n, Measurable (S n))
    (hP : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, S n x = x)
    (hQ : ∀ᵐ x ∂Q, ∀ᶠ n : ℕ in atTop, S n x = x) :
    klDiv P Q ≤ liminf (fun n => klDiv (P.map (S n)) (Q.map (S n))) atTop := by
  exact klDiv_le_liminf_of_bounded_tests P Q (fun n => P.map (S n)) (fun n => Q.map (S n))
    (tendsto_integral_map_of_eventually_eq P S hS hP)
    (tendsto_integral_map_of_eventually_eq Q S hS hQ)


/-- Bounded-test data processing on arbitrary measurable spaces. -/
theorem klDiv_map_le_of_measurable {Ξ : Type*} [MeasurableSpace Ξ]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S : Ω → Ξ) (hS : Measurable S) : klDiv (P.map S) (Q.map S) ≤ klDiv P Q := by
  apply klDiv_le_of_bounded_exp_tests
  intro f hf B hb
  have he : Measurable (fun x => Real.exp (f x) - 1) := hf.exp.sub measurable_const
  rw [integral_map hS.aemeasurable hf.aestronglyMeasurable,
    integral_map hS.aemeasurable he.aestronglyMeasurable]
  exact bounded_exp_test_le_klDiv P Q (f ∘ S) (hf.comp hS) B (fun x => hb (S x))

/-- The full ENNReal-valued entropy converges when fixed laws are pushed through
measurable maps eventually fixing almost every point under each law separately. -/
theorem tendsto_klDiv_map_of_eventually_eq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S : ℕ → Ω → Ω) (hS : ∀ n, Measurable (S n))
    (hP : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, S n x = x)
    (hQ : ∀ᵐ x ∂Q, ∀ᶠ n : ℕ in atTop, S n x = x) :
    Tendsto (fun n => klDiv (P.map (S n)) (Q.map (S n))) atTop (𝓝 (klDiv P Q)) := by
  apply tendsto_of_le_liminf_of_limsup_le (klDiv_le_liminf_map_of_eventually_eq P Q S hS hP hQ)
  exact limsup_le_of_le (h := Eventually.of_forall (fun n =>
    klDiv_map_le_of_measurable P Q (S n) (hS n)))

/-- A uniform bound on stopped/observed entropies survives removal of the observations. -/
theorem klDiv_le_of_map_eventually_eq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S : ℕ → Ω → Ω) (hS : ∀ n, Measurable (S n))
    (hP : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, S n x = x)
    (hQ : ∀ᵐ x ∂Q, ∀ᶠ n : ℕ in atTop, S n x = x)
    (C : ℝ≥0∞) (hC : ∀ n, klDiv (P.map (S n)) (Q.map (S n)) ≤ C) : klDiv P Q ≤ C := by
  exact (klDiv_le_liminf_map_of_eventually_eq P Q S hS hP hQ).trans
    (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall hC)))

end SqrtDiffusion.Probability
