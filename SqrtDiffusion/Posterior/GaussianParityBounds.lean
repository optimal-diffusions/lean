import SqrtDiffusion.Posterior.GaussianParity

/-! # Quantitative scalar Gaussian parity kernel bounds

The amplitude is `t`; the Gaussian strength is `t²`. All estimates retain
the signal replica second moment instead of replacing it by a trace bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

theorem abs_exp_remainder_le_sq (θ : ℝ) (hθ : |θ| ≤ 1) :
    |Real.exp θ - 1 - θ| ≤ θ ^ 2 :=
  Real.abs_exp_sub_one_sub_id_le hθ

theorem cosh_sub_one_nonneg (θ : ℝ) : 0 ≤ Real.cosh θ - 1 := by
  rw [Real.cosh_eq]
  have hp := Real.add_one_le_exp θ
  have hn := Real.add_one_le_exp (-θ)
  linarith

theorem cosh_sub_one_le_sq (θ : ℝ) (hθ : |θ| ≤ 1) :
    Real.cosh θ - 1 ≤ θ ^ 2 := by
  have hp := abs_exp_remainder_le_sq θ hθ
  have hn := abs_exp_remainder_le_sq (-θ) (by simpa only [abs_neg] using hθ)
  rw [abs_le] at hp hn
  rw [Real.cosh_eq]
  nlinarith [hp.2, hn.2]

theorem abs_sinh_le_two_mul_abs (θ : ℝ) (hθ : |θ| ≤ 1) :
    |Real.sinh θ| ≤ 2 * |θ| := by
  have hp := Real.abs_exp_sub_one_le hθ
  have hn := Real.abs_exp_sub_one_le (by simpa only [abs_neg] using hθ : |-θ| ≤ 1)
  rw [abs_neg] at hn
  rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb : |Real.exp θ - Real.exp (-θ)| ≤
      |Real.exp θ - 1| + |Real.exp (-θ) - 1| := by
    simpa only [sub_sub_sub_cancel_right, sub_zero, zero_sub, abs_neg] using
      abs_sub_le (Real.exp θ - 1) 0 (Real.exp (-θ) - 1)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  linarith

theorem weighted_cosh_remainder_le (q q' W θ : ℝ) (hW : 0 ≤ W)
    (hq : |q| ≤ W) (hq' : |q'| ≤ W) (hθ : |θ| ≤ 1) :
    |q * q' * (Real.cosh θ - 1)| ≤ W ^ 2 * θ ^ 2 := by
  rw [abs_mul, abs_mul, abs_of_nonneg (cosh_sub_one_nonneg θ)]
  apply mul_le_mul
  · nlinarith [mul_le_mul hq hq' (abs_nonneg q') hW]
  · exact cosh_sub_one_le_sq θ hθ
  · exact cosh_sub_one_nonneg θ
  · positivity

theorem weighted_sinh_le (q q' W θ : ℝ) (hW : 0 ≤ W)
    (hq : |q| ≤ W) (hq' : |q'| ≤ W) (hθ : |θ| ≤ 1) :
    |q * q' * Real.sinh θ| ≤ 2 * W ^ 2 * |θ| := by
  rw [abs_mul, abs_mul]
  calc
    _ ≤ W ^ 2 * (2 * |θ|) := by
      apply mul_le_mul
      · nlinarith [mul_le_mul hq hq' (abs_nonneg q') hW]
      · exact abs_sinh_le_two_mul_abs θ hθ
      · positivity
      · positivity
    _ = _ := by ring

theorem exp_le_two_of_le_half (θ : ℝ) (hθ : θ ≤ 1 / 2) : Real.exp θ ≤ 2 := by
  have h := Real.exp_le_two_add_div_two_sub
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2)
  norm_num at h
  exact (Real.exp_monotone hθ).trans (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The bounded-support replica inner product estimate is dimension free. -/
theorem ae_abs_replica_inner_le (U : Ω → E) (R : ℝ) (hR : 0 ≤ R)
    (hU : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ∀ᵐ ω ∂μ.prod μ, |⟪U ω.1, U ω.2⟫| ≤ R ^ 2 := by
  have h1 := (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hU
  have h2 := (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hU
  filter_upwards [h1, h2] with ω hω1 hω2
  exact (abs_real_inner_le_norm _ _).trans (by nlinarith [mul_le_mul hω1 hω2 (norm_nonneg _) hR])

/-- A bounded measurable real function on a finite measure has a genuine integral. -/
theorem integrable_of_ae_abs_bound {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ᵐ x ∂ν, |f x| ≤ C) : Integrable f ν := by
  exact (integrable_const (μ := ν) C).mono' hf.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hbound)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem sq_integral_le_integral_sq_real [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hfsq : Integrable (fun ω => f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let m := ∫ ω, f ω ∂μ
  have heq (ω : Ω) : (f ω - m) ^ 2 = f ω ^ 2 - (2 * m) * f ω + m ^ 2 := by ring
  have hi : Integrable (fun ω => f ω ^ 2 - (2 * m) * f ω) μ :=
    hfsq.sub (hf.const_mul _)
  have hn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  simp_rw [heq] at hn
  rw [integral_add hi (integrable_const _), integral_sub hfsq (hf.const_mul _),
    integral_const_mul] at hn
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul] at hn
  dsimp [m] at hn
  nlinarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem integral_abs_le_of_sq_integral_le [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hfsq : Integrable (fun ω => f ω ^ 2) μ)
    (L : ℝ) (hL : 0 ≤ L) (hmoment : ∫ ω, f ω ^ 2 ∂μ ≤ L ^ 2) :
    ∫ ω, |f ω| ∂μ ≤ L := by
  have habssq : Integrable (fun ω => |f ω| ^ 2) μ := by
    simpa only [sq_abs] using hfsq
  have hs := sq_integral_le_integral_sq_real (fun ω => |f ω|) hf.abs habssq
  simp only [sq_abs] at hs
  have hn : 0 ≤ ∫ ω, |f ω| ∂μ := integral_nonneg fun ω => abs_nonneg _
  nlinarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem abs_integral_centered_mul_exp_le (f θ : Ω → ℝ)
    (hfmeas : Measurable f) (hθmeas : Measurable θ) (A : ℝ) (hA : 0 ≤ A)
    (hfbound : ∀ᵐ ω ∂μ, |f ω| ≤ A) (hθbound : ∀ᵐ ω ∂μ, |θ ω| ≤ 1)
    (hcenter : ∫ ω, f ω ∂μ = 0) :
    |∫ ω, f ω * Real.exp (θ ω) ∂μ| ≤ 2 * A * ∫ ω, |θ ω| ∂μ := by
  have hiθ := integrable_of_ae_abs_bound θ hθmeas 1 hθbound
  have hif := integrable_of_ae_abs_bound f hfmeas A hfbound
  have hexp : ∀ᵐ ω ∂μ, |f ω * Real.exp (θ ω)| ≤ A * Real.exp 1 := by
    filter_upwards [hfbound, hθbound] with ω hf hθ
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul hf (Real.exp_monotone ((le_abs_self _).trans hθ))
      (Real.exp_nonneg _) hA
  have hiexp := integrable_of_ae_abs_bound (fun ω => f ω * Real.exp (θ ω))
    (by fun_prop) (A * Real.exp 1) hexp
  have hirem : Integrable (fun ω => f ω * (Real.exp (θ ω) - 1)) μ := by
    have heq (ω : Ω) : f ω * (Real.exp (θ ω) - 1) = f ω * Real.exp (θ ω) - f ω := by ring
    simp_rw [heq]
    exact hiexp.sub hif
  have heq : ∫ ω, f ω * (Real.exp (θ ω) - 1) ∂μ =
      ∫ ω, f ω * Real.exp (θ ω) ∂μ := by
    have hp (ω : Ω) : f ω * (Real.exp (θ ω) - 1) = f ω * Real.exp (θ ω) - f ω := by ring
    simp_rw [hp]
    rw [integral_sub hiexp hif, hcenter, sub_zero]
  rw [← heq]
  calc
    _ ≤ ∫ ω, |f ω * (Real.exp (θ ω) - 1)| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω => f ω * (Real.exp (θ ω) - 1))
    _ ≤ ∫ ω, (2 * A) * |θ ω| ∂μ := by
      apply integral_mono_ae hirem.abs (hiθ.abs.const_mul _)
      filter_upwards [hfbound, hθbound] with ω hf hθ
      rw [abs_mul]
      calc
        _ ≤ A * (2 * |θ ω|) := mul_le_mul hf (Real.abs_exp_sub_one_le hθ) (abs_nonneg _) hA
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]

theorem integral_sq_bounded_gaussianWeightedEvenNumerator_le (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W)
    (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    ∫ g, (gaussianWeightedEvenNumerator μ t w U g) ^ 2 ∂stdGaussian E ≤
      (∫ ω, w ω ∂μ) ^ 2 +
        W ^ 2 * t ^ 4 * ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ := by
  let C := fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫
  let Q := fun ω : Ω × Ω => w ω.1 * w ω.2
  have hCmeas : Measurable C := by dsimp [C]; fun_prop
  have hQmeas : Measurable Q := by dsimp [Q]; fun_prop
  have hC := ae_abs_replica_inner_le U R hR hUbound
  have hw1 := (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
  have hw2 := (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
  have hQbound : ∀ᵐ ω ∂μ.prod μ, |Q ω| ≤ W ^ 2 := by
    filter_upwards [hw1, hw2] with ω h1 h2
    dsimp [Q]
    rw [abs_mul]
    nlinarith [mul_le_mul h1 h2 (abs_nonneg _) hW]
  have hCsq : ∀ᵐ ω ∂μ.prod μ, |C ω ^ 2| ≤ R ^ 4 := by
    filter_upwards [hC] with ω hω
    change |C ω| ≤ R ^ 2 at hω
    rw [abs_of_nonneg (sq_nonneg _)]
    have hs := mul_self_le_mul_self (abs_nonneg (C ω)) hω
    nlinarith [sq_abs (C ω)]
  have hθ : ∀ᵐ ω ∂μ.prod μ, |t ^ 2 * C ω| ≤ 1 := by
    filter_upwards [hC] with ω hω
    change |C ω| ≤ R ^ 2 at hω
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hω (sq_nonneg t)).trans hsmall
  have hrem : ∀ᵐ ω ∂μ.prod μ,
      |Q ω * (Real.cosh (t ^ 2 * C ω) - 1)| ≤ W ^ 2 * t ^ 4 * C ω ^ 2 := by
    filter_upwards [hw1, hw2, hθ] with ω h1 h2 h3
    have h := weighted_cosh_remainder_le (w ω.1) (w ω.2) W (t ^ 2 * C ω) hW h1 h2 h3
    convert h using 1
    ring
  have hiQ := integrable_of_ae_abs_bound Q hQmeas (W ^ 2) hQbound
  have hiC := integrable_of_ae_abs_bound (fun ω => C ω ^ 2) (hCmeas.pow_const 2) (R ^ 4) hCsq
  have hiB : Integrable (fun ω => W ^ 2 * t ^ 4 * C ω ^ 2) (μ.prod μ) :=
    hiC.const_mul _
  have hirem : Integrable (fun ω => Q ω * (Real.cosh (t ^ 2 * C ω) - 1)) (μ.prod μ) :=
    hiB.mono' (by fun_prop) (by simpa only [Real.norm_eq_abs] using hrem)
  rw [integral_sq_bounded_gaussianWeightedEvenNumerator t U w hUmeas hwmeas R W hR hW
    hUbound hwbound]
  have heq (ω : Ω × Ω) : Q ω * Real.cosh (t ^ 2 * C ω) =
      Q ω + Q ω * (Real.cosh (t ^ 2 * C ω) - 1) := by ring
  change (∫ ω, Q ω * Real.cosh (t ^ 2 * C ω) ∂μ.prod μ) ≤ _
  simp_rw [heq]
  rw [integral_add hiQ hirem]
  have hmean : ∫ ω, Q ω ∂μ.prod μ = (∫ ω, w ω ∂μ) ^ 2 := by
    dsimp [Q]
    rw [integral_prod_mul]
    ring
  rw [hmean]
  apply add_le_add le_rfl
  calc
    _ ≤ ∫ ω, W ^ 2 * t ^ 4 * C ω ^ 2 ∂μ.prod μ :=
      integral_mono_ae hirem hiB (hrem.mono fun ω h => (le_abs_self _).trans h)
    _ = _ := by rw [integral_const_mul]

theorem integral_sq_bounded_gaussianWeightedOddNumerator_le (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W)
    (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    ∫ g, (gaussianWeightedOddNumerator μ t w U g) ^ 2 ∂stdGaussian E ≤
      2 * W ^ 2 * t ^ 2 * ∫ ω, |⟪U ω.1, U ω.2⟫| ∂μ.prod μ := by
  let C := fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫
  let Q := fun ω : Ω × Ω => w ω.1 * w ω.2
  have hCmeas : Measurable C := by dsimp [C]; fun_prop
  have hC := ae_abs_replica_inner_le U R hR hUbound
  have hw1 := (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
  have hw2 := (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
  have hiC := integrable_of_ae_abs_bound (fun ω => |C ω|) (by fun_prop) (R ^ 2)
    (by simpa only [abs_abs] using hC)
  have hiB : Integrable (fun ω => 2 * W ^ 2 * t ^ 2 * |C ω|) (μ.prod μ) :=
    hiC.const_mul _
  have hkernel : ∀ᵐ ω ∂μ.prod μ,
      |Q ω * Real.sinh (t ^ 2 * C ω)| ≤ 2 * W ^ 2 * t ^ 2 * |C ω| := by
    filter_upwards [hC, hw1, hw2] with ω hc h1 h2
    have hθ : |t ^ 2 * C ω| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hc (sq_nonneg t)).trans hsmall
    have h := weighted_sinh_le (w ω.1) (w ω.2) W (t ^ 2 * C ω) hW h1 h2 hθ
    simpa only [Q, abs_mul, abs_of_nonneg (sq_nonneg t), mul_assoc] using h
  have hi : Integrable (fun ω => Q ω * Real.sinh (t ^ 2 * C ω)) (μ.prod μ) :=
    hiB.mono' (by dsimp [Q]; fun_prop) (by simpa only [Real.norm_eq_abs] using hkernel)
  rw [integral_sq_bounded_gaussianWeightedOddNumerator t U w hUmeas hwmeas R W hR hW
    hUbound hwbound]
  change (∫ ω, Q ω * Real.sinh (t ^ 2 * C ω) ∂μ.prod μ) ≤ _
  calc
    _ ≤ ∫ ω, 2 * W ^ 2 * t ^ 2 * |C ω| ∂μ.prod μ :=
      integral_mono_ae hi hiB (hkernel.mono fun ω h => (le_abs_self _).trans h)
    _ = _ := by rw [integral_const_mul]

theorem integral_abs_replica_inner_le_of_secondMoment [IsProbabilityMeasure μ]
    (U : Ω → E) (hUmeas : Measurable U) (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hsecond : ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ ≤ L ^ 2) :
    ∫ ω, |⟪U ω.1, U ω.2⟫| ∂μ.prod μ ≤ L := by
  have hm : Measurable (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫) := by fun_prop
  have hb := ae_abs_replica_inner_le U R hR hUbound
  have hi := integrable_of_ae_abs_bound _ hm (R ^ 2) hb
  have hisq := integrable_of_ae_abs_bound (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ ^ 2)
    (hm.pow_const 2) (R ^ 4) (by
      filter_upwards [hb] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]
      have hs := mul_self_le_mul_self (abs_nonneg ⟪U ω.1, U ω.2⟫) hω
      nlinarith [sq_abs ⟪U ω.1, U ω.2⟫])
  exact integral_abs_le_of_sq_integral_le _ hi hisq L hL hsecond

theorem integral_sq_bounded_gaussianWeightedOddNumerator_le_secondMoment [IsProbabilityMeasure μ]
    (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W L : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W)
    (hsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hsecond : ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ ≤ L ^ 2) :
    ∫ g, (gaussianWeightedOddNumerator μ t w U g) ^ 2 ∂stdGaussian E ≤
      2 * W ^ 2 * t ^ 2 * L := by
  exact (integral_sq_bounded_gaussianWeightedOddNumerator_le t U w hUmeas hwmeas R W hR hW
    hUbound hwbound hsmall).trans (mul_le_mul_of_nonneg_left
      (integral_abs_replica_inner_le_of_secondMoment U hUmeas R L hR hL hUbound hsecond)
      (by positivity))

omit [FiniteDimensional ℝ E] in
theorem abs_integral_centered_anchorWeight_le [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 ≤ a) (β : E) (U : Ω → E) (f : Ω → ℝ)
    (hUmeas : Measurable U) (hfmeas : Measurable f)
    (R B A L : ℝ) (_hR : 0 ≤ R) (hB : 0 ≤ B) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hβ : ‖β‖ ≤ B)
    (hfbound : ∀ᵐ ω ∂μ, |f ω| ≤ A) (hcenter : ∫ ω, f ω ∂μ = 0)
    (hsmall : a * B * R ≤ 1)
    (hprojection : ∫ ω, ⟪β, U ω⟫ ^ 2 ∂μ ≤ L ^ 2) :
    |∫ ω, f ω * Real.exp (a * ⟪β, U ω⟫) ∂μ| ≤ 2 * a * A * L := by
  have hm : Measurable (fun ω => ⟪β, U ω⟫) := by fun_prop
  have hb : ∀ᵐ ω ∂μ, |⟪β, U ω⟫| ≤ B * R := by
    filter_upwards [hUbound] with ω hω
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hβ hω (norm_nonneg _) hB)
  have hi := integrable_of_ae_abs_bound _ hm (B * R) hb
  have hisq := integrable_of_ae_abs_bound (fun ω => ⟪β, U ω⟫ ^ 2) (hm.pow_const 2)
    ((B * R) ^ 2) (by
      filter_upwards [hb] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]
      have hs := mul_self_le_mul_self (abs_nonneg ⟪β, U ω⟫) hω
      nlinarith [sq_abs ⟪β, U ω⟫])
  have hθ : ∀ᵐ ω ∂μ, |a * ⟪β, U ω⟫| ≤ 1 := by
    filter_upwards [hb] with ω hω
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left hω ha).trans (by nlinarith [hsmall])
  have h := abs_integral_centered_mul_exp_le f (fun ω => a * ⟪β, U ω⟫)
    hfmeas (by fun_prop) A hA hfbound hθ hcenter
  have habs : ∫ ω, |a * ⟪β, U ω⟫| ∂μ = a * ∫ ω, |⟪β, U ω⟫| ∂μ := by
    simp_rw [abs_mul, abs_of_nonneg ha]
    rw [integral_const_mul]
  rw [habs] at h
  calc
    _ ≤ 2 * A * (a * ∫ ω, |⟪β, U ω⟫| ∂μ) := h
    _ ≤ 2 * A * (a * L) := by
      gcongr
      exact integral_abs_le_of_sq_integral_le _ hi hisq L hL hprojection
    _ = _ := by ring

section FiniteCoordinates

variable {ι : Type*} [Fintype ι]

theorem integrable_coord_mul_of_bounded (U : Ω → EuclideanSpace ℝ ι)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (i j : ι) :
    Integrable (fun ω => U ω i * U ω j) μ := by
  refine integrable_of_ae_abs_bound _ (by fun_prop) (R ^ 2) ?_
  filter_upwards [hUbound] with ω hω
  have hi : |U ω i| ≤ R := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (U ω) i).trans hω
  have hj : |U ω j| ≤ R := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (U ω) j).trans hω
  rw [abs_mul]
  nlinarith [mul_le_mul hi hj (abs_nonneg _) hR]

theorem integral_prod_inner_sq_eq_frobeniusSq_of_bounded (U : Ω → EuclideanSpace ℝ ι)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ = frobeniusSq (secondMomentMatrix (μ := μ) U) := by
  have hb := ae_abs_replica_inner_le U R hR hUbound
  have hi := integrable_of_ae_abs_bound (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ ^ 2)
    (by fun_prop) (R ^ 4) (by
      filter_upwards [hb] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]
      have hs := mul_self_le_mul_self (abs_nonneg ⟪U ω.1, U ω.2⟫) hω
      nlinarith [sq_abs ⟪U ω.1, U ω.2⟫])
  rw [integral_prod _ hi]
  exact integral_inner_sq_eq_frobeniusSq U
    (integrable_coord_mul_of_bounded U hUmeas R hR hUbound)

omit [IsFiniteMeasure μ] in
theorem integral_projection_sq_eq_secondMomentMatrix (U : Ω → EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ ι)
    (hU : ∀ i j, Integrable (fun ω => U ω i * U ω j) μ) :
    ∫ ω, ⟪β, U ω⟫ ^ 2 ∂μ =
      ∑ i, ∑ j, (β i * β j) * secondMomentMatrix (μ := μ) U i j := by
  simp_rw [inner_sq_eq_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul, secondMomentMatrix]
    · intro j _
      exact (hU i j).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ => (hU i j).const_mul _

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
theorem matrix_pairing_sq_le_frobeniusSq_mul (A B : ι → ι → ℝ) :
    (∑ i, ∑ j, A i j * B i j) ^ 2 ≤ frobeniusSq A * frobeniusSq B := by
  simpa only [Fintype.sum_prod_type, frobeniusSq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : ι × ι => A p.1 p.2) (fun p : ι × ι => B p.1 p.2)

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
theorem frobeniusSq_real_rank_one (β : EuclideanSpace ℝ ι) :
    frobeniusSq (fun i j => β i * β j) = ‖β‖ ^ 4 := by
  have heq : frobeniusSq (fun i j => β i * β j) = ⟪β, β⟫ ^ 2 := by
    rw [inner_sq_eq_sum]
    simp only [frobeniusSq, pow_two]
  rw [heq, real_inner_self_eq_norm_sq]
  ring

omit [IsFiniteMeasure μ] in
theorem integral_projection_sq_le_frobeniusSq (U : Ω → EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ ι)
    (hU : ∀ i j, Integrable (fun ω => U ω i * U ω j) μ) :
    (∫ ω, ⟪β, U ω⟫ ^ 2 ∂μ) ^ 2 ≤
      ‖β‖ ^ 4 * frobeniusSq (secondMomentMatrix (μ := μ) U) := by
  rw [integral_projection_sq_eq_secondMomentMatrix U β hU]
  have h := matrix_pairing_sq_le_frobeniusSq_mul (fun i j => β i * β j)
    (secondMomentMatrix (μ := μ) U)
  rw [frobeniusSq_real_rank_one] at h
  exact h

omit [IsFiniteMeasure μ] in
theorem integral_projection_sq_le_of_frobeniusSq (U : Ω → EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ ι)
    (hU : ∀ i j, Integrable (fun ω => U ω i * U ω j) μ)
    (L : ℝ) (_hL : 0 ≤ L) (hβ : ‖β‖ ^ 2 ≤ L)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    ∫ ω, ⟪β, U ω⟫ ^ 2 ∂μ ≤ L ^ 2 := by
  have h := integral_projection_sq_le_frobeniusSq U β hU
  have hβ4 : ‖β‖ ^ 4 ≤ L ^ 2 := by
    have hs := mul_self_le_mul_self (sq_nonneg ‖β‖) hβ
    nlinarith
  have hbound : ‖β‖ ^ 4 * frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ (L ^ 2) ^ 2 := by
    calc
      _ ≤ ‖β‖ ^ 4 * L ^ 2 := mul_le_mul_of_nonneg_left hcov (by positivity)
      _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hβ4 (sq_nonneg _)
      _ = _ := by ring
  have hn : 0 ≤ ∫ ω, ⟪β, U ω⟫ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  nlinarith [h.trans hbound]

omit [IsFiniteMeasure μ] in
theorem ae_anchorWeight_le_two (a : ℝ) (ha : 0 ≤ a)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι)
    (R L : ℝ) (hR : 0 ≤ R) (hL : L ≤ R ^ 2) (hβ : ‖β‖ ^ 2 ≤ L)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hsmall : a * R ^ 2 ≤ 1 / 2) :
    ∀ᵐ ω ∂μ, |Real.exp (a * ⟪β, U ω⟫)| ≤ 2 := by
  have hβR : ‖β‖ ≤ R := by nlinarith [norm_nonneg β]
  filter_upwards [hUbound] with ω hω
  rw [Real.abs_exp]
  apply exp_le_two_of_le_half
  have hi : ⟪β, U ω⟫ ≤ R ^ 2 := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (by nlinarith [mul_le_mul hβR hω (norm_nonneg _) hR]))
  exact (mul_le_mul_of_nonneg_left hi ha).trans hsmall

theorem abs_integral_centered_anchorWeight_le_frobenius [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 ≤ a) (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι)
    (f : Ω → ℝ) (hUmeas : Measurable U) (hfmeas : Measurable f)
    (R A L : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hfbound : ∀ᵐ ω ∂μ, |f ω| ≤ A) (hcenter : ∫ ω, f ω ∂μ = 0)
    (hsmall : a * R ^ 2 ≤ 1)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    |∫ ω, f ω * Real.exp (a * ⟪β, U ω⟫) ∂μ| ≤ 2 * a * A * L := by
  have hβR : ‖β‖ ≤ R := by nlinarith [norm_nonneg β]
  exact abs_integral_centered_anchorWeight_le a ha β U f hUmeas hfmeas
    R R A L hR hR hA hL hUbound hβR hfbound hcenter (by nlinarith [hsmall])
    (integral_projection_sq_le_of_frobeniusSq U β
      (integrable_coord_mul_of_bounded U hUmeas R hR hUbound) L hL hβ hcov)

theorem integral_sq_anchorEvenObservable_le [IsProbabilityMeasure μ]
    (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t ^ 2)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (f : Ω → ℝ)
    (hUmeas : Measurable U) (hfmeas : Measurable f)
    (R A L : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hfbound : ∀ᵐ ω ∂μ, |f ω| ≤ A) (hcenter : ∫ ω, f ω ∂μ = 0)
    (hasmall : a * R ^ 2 ≤ 1 / 2) (htsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    ∫ g, (gaussianWeightedEvenNumerator μ t
      (fun ω => f ω * Real.exp (a * ⟪β, U ω⟫)) U g) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      8 * A ^ 2 * t ^ 4 * L ^ 2 := by
  have hw := ae_anchorWeight_le_two a ha β U R L hR hLR hβ hUbound hasmall
  have hfweight : ∀ᵐ ω ∂μ, |f ω * Real.exp (a * ⟪β, U ω⟫)| ≤ 2 * A := by
    filter_upwards [hfbound, hw] with ω hf hw
    rw [abs_mul]
    nlinarith [mul_le_mul hf hw (abs_nonneg _) hA]
  have hrep : ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ ≤ L ^ 2 := by
    rw [integral_prod_inner_sq_eq_frobeniusSq_of_bounded U hUmeas R hR hUbound]
    exact hcov
  have hmean := abs_integral_centered_anchorWeight_le_frobenius a ha β U f hUmeas hfmeas
    R A L hR hA hL hLR hβ hUbound hfbound hcenter (by linarith) hcov
  have hmeansq : (∫ ω, f ω * Real.exp (a * ⟪β, U ω⟫) ∂μ) ^ 2 ≤ (2 * a * A * L) ^ 2 := by
    have hs := mul_self_le_mul_self (abs_nonneg _) hmean
    nlinarith [sq_abs (∫ ω, f ω * Real.exp (a * ⟪β, U ω⟫) ∂μ)]
  have hscale : a ^ 2 ≤ t ^ 4 := by
    have hs := mul_self_le_mul_self ha hat
    nlinarith
  calc
    _ ≤ (∫ ω, f ω * Real.exp (a * ⟪β, U ω⟫) ∂μ) ^ 2 +
        (2 * A) ^ 2 * t ^ 4 * ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ :=
      integral_sq_bounded_gaussianWeightedEvenNumerator_le t U _ hUmeas (by fun_prop)
        R (2 * A) hR (by positivity) hUbound hfweight htsmall
    _ ≤ (2 * a * A * L) ^ 2 + (2 * A) ^ 2 * t ^ 4 * L ^ 2 := by
      exact add_le_add hmeansq (mul_le_mul_of_nonneg_left hrep (by positivity))
    _ ≤ 8 * A ^ 2 * t ^ 4 * L ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ 4 * A ^ 2 * L ^ 2)]

theorem integral_sq_anchorOddObservable_le [IsProbabilityMeasure μ]
    (a t : ℝ) (ha : 0 ≤ a)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (f : Ω → ℝ)
    (hUmeas : Measurable U) (hfmeas : Measurable f)
    (R A L : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hfbound : ∀ᵐ ω ∂μ, |f ω| ≤ A)
    (hasmall : a * R ^ 2 ≤ 1 / 2) (htsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    ∫ g, (gaussianWeightedOddNumerator μ t
      (fun ω => f ω * Real.exp (a * ⟪β, U ω⟫)) U g) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      8 * A ^ 2 * t ^ 2 * L := by
  have hw := ae_anchorWeight_le_two a ha β U R L hR hLR hβ hUbound hasmall
  have hfweight : ∀ᵐ ω ∂μ, |f ω * Real.exp (a * ⟪β, U ω⟫)| ≤ 2 * A := by
    filter_upwards [hfbound, hw] with ω hf hw
    rw [abs_mul]
    nlinarith [mul_le_mul hf hw (abs_nonneg _) hA]
  have hrep : ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ ≤ L ^ 2 := by
    rw [integral_prod_inner_sq_eq_frobeniusSq_of_bounded U hUmeas R hR hUbound]
    exact hcov
  have h := integral_sq_bounded_gaussianWeightedOddNumerator_le_secondMoment t U _ hUmeas
    (by fun_prop) R (2 * A) L hR (by positivity) hL hUbound hfweight htsmall hrep
  convert h using 1
  ring

theorem integral_sq_anchorEvenPartition_le [IsProbabilityMeasure μ]
    (a t : ℝ) (ha : 0 ≤ a)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hasmall : a * R ^ 2 ≤ 1 / 2) (htsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    ∫ g, (gaussianWeightedEvenNumerator μ t
      (fun ω => Real.exp (a * ⟪β, U ω⟫)) U g) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤ 8 := by
  let w := fun ω => Real.exp (a * ⟪β, U ω⟫)
  have hwmeas : Measurable w := by dsimp [w]; fun_prop
  have hw := ae_anchorWeight_le_two a ha β U R L hR hLR hβ hUbound hasmall
  have hiw := integrable_of_ae_abs_bound w hwmeas 2 hw
  have hmean : |∫ ω, w ω ∂μ| ≤ 2 := by
    calc
      _ ≤ ∫ ω, |w ω| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm w
      _ ≤ ∫ _ : Ω, (2 : ℝ) ∂μ := integral_mono_ae hiw.abs (integrable_const _) hw
      _ = 2 := by simp
  have hmeansq : (∫ ω, w ω ∂μ) ^ 2 ≤ 4 := by
    have hs := mul_self_le_mul_self (abs_nonneg _) hmean
    nlinarith [sq_abs (∫ ω, w ω ∂μ)]
  have hrep : ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ ≤ L ^ 2 := by
    rw [integral_prod_inner_sq_eq_frobeniusSq_of_bounded U hUmeas R hR hUbound]
    exact hcov
  have htL : t ^ 2 * L ≤ 1 :=
    (mul_le_mul_of_nonneg_left hLR (sq_nonneg t)).trans htsmall
  have htLsq : t ^ 4 * L ^ 2 ≤ 1 := by
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ t ^ 2 * L) htL
    nlinarith
  calc
    _ ≤ (∫ ω, w ω ∂μ) ^ 2 + 2 ^ 2 * t ^ 4 * ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ :=
      integral_sq_bounded_gaussianWeightedEvenNumerator_le t U w hUmeas hwmeas R 2 hR
        (by norm_num) hUbound hw htsmall
    _ ≤ 4 + 2 ^ 2 * t ^ 4 * L ^ 2 := by
      exact add_le_add hmeansq (mul_le_mul_of_nonneg_left hrep (by positivity))
    _ ≤ 8 := by nlinarith

theorem integral_sq_anchorOddPartition_le [IsProbabilityMeasure μ]
    (a t : ℝ) (ha : 0 ≤ a)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hasmall : a * R ^ 2 ≤ 1 / 2) (htsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    ∫ g, (gaussianWeightedOddNumerator μ t
      (fun ω => Real.exp (a * ⟪β, U ω⟫)) U g) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      8 * t ^ 2 * L := by
  have h := integral_sq_anchorOddObservable_le a t ha β U (fun _ => (1 : ℝ)) hUmeas
    (by fun_prop) R 1 L hR (by norm_num) hL hLR hβ hUbound
    (by simp) hasmall htsmall hcov
  simpa only [one_mul, one_pow, mul_one] using h

end FiniteCoordinates

end SqrtDiffusion.Posterior
