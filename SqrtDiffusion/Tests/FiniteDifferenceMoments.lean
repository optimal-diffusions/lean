import SqrtDiffusion.Channel.CovarianceThirdMoment
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Actual local posterior moment input for exact finite differences -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

/-- The cubic Gaussian weight decreases beyond radius two. -/
theorem cubic_gaussian_weight_antitone :
    AntitoneOn (fun t : ℝ => t ^ 3 * Real.exp (-t ^ 2 / 2)) (Ici 2) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 * Real.exp (-t ^ 2 / 2))
      ((3 * t ^ 2 - t ^ 4) * Real.exp (-t ^ 2 / 2)) t := by
    convert ((hasDerivAt_id t).pow 3).mul
      ((((hasDerivAt_id t).pow 2).neg.div_const 2).exp) using 1
    · funext θ
      rfl
    · dsimp
      ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2) (by fun_prop)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht2 : 2 ≤ t := (interior_subset ht)
  rw [(hd t).deriv]
  apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
  nlinarith [sq_nonneg (t ^ 2 - 4)]

/-- A scalar tail estimate with every numerical constant discharged. -/
theorem cubic_gaussian_weight_tail (R t : ℝ) (hR : 1 ≤ R) (ht : 2 * R ≤ t) :
    t ^ 3 * Real.exp (-t ^ 2 / 2) ≤ 4 * R ^ 3 * Real.exp (-R ^ 2 / 2) := by
  have hmono := cubic_gaussian_weight_antitone (show 2 ≤ 2 * R by linarith)
    (show 2 ≤ t by linarith) ht
  have hR0 : 0 ≤ R := by linarith
  have he : Real.exp (-(3 * R ^ 2 / 2)) ≤ 1 / 2 := by
    have he' := Real.add_one_le_exp (3 * R ^ 2 / 2)
    have hp := Real.exp_pos (3 * R ^ 2 / 2)
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [sq_nonneg (R - 1)]
  have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ 8 * R ^ 3 * Real.exp (-R ^ 2 / 2) by positivity)
  have heq : Real.exp (-(2 * R) ^ 2 / 2) =
      Real.exp (-R ^ 2 / 2) * Real.exp (-(3 * R ^ 2 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp at hmono
  rw [heq] at hmono
  nlinarith

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def finiteDifferenceRadius (u : ℝ) (x : E) : ℝ :=
  1 + ‖x‖ + Real.exp u * Real.sqrt (2 * (Fintype.card ι : ℝ))

theorem finiteDifferenceRadius_ge_one (u : ℝ) (x : E) :
    1 ≤ finiteDifferenceRadius u x := by
  unfold finiteDifferenceRadius
  have h := mul_nonneg (Real.exp_pos u).le (Real.sqrt_nonneg (2 * (Fintype.card ι : ℝ)))
  linarith [norm_nonneg x]

/-- Finite prior second moments supply the source half-mass ball, including dimension zero. -/
theorem prior_half_mass_ball (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ)
    (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ)) :
    (1 / 2 : ℝ) ≤ μ.real {y : E | ‖y‖ ≤ Real.sqrt (2 * (Fintype.card ι : ℝ))} := by
  by_cases hd : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd
    have hy (y : E) : y = 0 := by ext i; exact isEmptyElim i
    have heq : {y : E | ‖y‖ ≤ Real.sqrt (2 * (Fintype.card ι : ℝ))} = univ := by
      ext y
      simp [hy y]
    rw [heq]
    norm_num
  · have hdpos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let B : Set E := {y | ‖y‖ ≤ Real.sqrt (2 * (Fintype.card ι : ℝ))}
    have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (μ := μ) (f := fun y : E => ‖y‖ ^ 2) (Filter.Eventually.of_forall (fun y => sq_nonneg ‖y‖))
      hμ.integrable_norm_pow' (2 * (Fintype.card ι : ℝ))
    have hsub : Bᶜ ⊆ {y : E | 2 * (Fintype.card ι : ℝ) ≤ ‖y‖ ^ 2} := by
      intro y hy
      have hh : Real.sqrt (2 * (Fintype.card ι : ℝ)) < ‖y‖ := lt_of_not_ge hy
      have hs := Real.sq_sqrt (show 0 ≤ 2 * (Fintype.card ι : ℝ) by positivity)
      have hp := Real.sqrt_nonneg (2 * (Fintype.card ι : ℝ))
      change 2 * (Fintype.card ι : ℝ) ≤ ‖y‖ ^ 2
      rw [← hs]
      exact pow_le_pow_left₀ hp hh.le 2
    have hr := measureReal_mono (μ := μ) hsub
    have hmass : μ.real Bᶜ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * (Fintype.card ι : ℝ) by positivity)
      nlinarith
    have hcomp : μ.real Bᶜ = 1 - μ.real B := by rw [measureReal_compl hB]; simp
    change 1 / 2 ≤ μ.real B
    linarith

/-- Source scaled half-mass ball under the same actual prior law. -/
theorem prior_scaled_half_mass_ball (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ)
    (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ)) (u : ℝ) :
    (1 / 2 : ℝ) ≤ μ.real {y : E | ‖Real.exp u • y‖ ≤
      Real.exp u * Real.sqrt (2 * (Fintype.card ι : ℝ))} := by
  have heq : {y : E | ‖Real.exp u • y‖ ≤ Real.exp u * Real.sqrt (2 * (Fintype.card ι : ℝ))} =
      {y : E | ‖y‖ ≤ Real.sqrt (2 * (Fintype.card ι : ℝ))} := by
    ext y
    simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u),
      mul_le_mul_iff_right₀ (Real.exp_pos u)]
  rw [heq]
  exact prior_half_mass_ball μ hμ hm

/-- The genuine quadratic normalizer is uniformly positive on the source unit neighborhood. -/
theorem finiteDifference_normalizer_lower (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (u : ℝ) (x w : E) (hw : ‖w - x‖ ≤ 1) :
    Real.exp (-finiteDifferenceRadius u x ^ 2 / 2) / 2 ≤ Channel.normalizer μ u w := by
  let B : Set E := {y | ‖y‖ ≤ Real.sqrt (2 * (Fintype.card ι : ℝ))}
  let k := Real.exp (-finiteDifferenceRadius u x ^ 2 / 2)
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hmB : 1 / 2 ≤ μ.real B := prior_half_mass_ball μ hμ hm
  have hweight (y : E) (hy : y ∈ B) : k ≤ Channel.quadraticWeight (Real.exp u) w y := by
    have hww : ‖w‖ ≤ 1 + ‖x‖ := by
      have h' := norm_add_le (w - x) x
      simp only [sub_add_cancel] at h'
      linarith
    have hr : ‖w - Real.exp u • y‖ ≤ finiteDifferenceRadius u x := by
      have hn := norm_sub_le w (Real.exp u • y)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hn
      have ht := mul_le_mul_of_nonneg_left hy (Real.exp_pos u).le
      unfold finiteDifferenceRadius
      linarith
    dsimp [k, Channel.quadraticWeight]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (finiteDifferenceRadius u x - ‖w - Real.exp u • y‖), norm_nonneg (w - Real.exp u • y)]
  have hi := Channel.integrable_quadraticWeight μ (Real.exp u) w
  have hloc : k * μ.real B ≤ ∫ y in B, Channel.quadraticWeight (Real.exp u) w y ∂μ := by
    have heq : (∫ _ in B, k ∂μ) = k * μ.real B := by simp [mul_comm]
    rw [← heq]
    apply integral_mono_ae (integrable_const k) hi.integrableOn
    filter_upwards [ae_restrict_mem hB] with y hy
    exact hweight y hy
  have hwhole : (∫ y in B, Channel.quadraticWeight (Real.exp u) w y ∂μ) ≤ Channel.normalizer μ u w := by
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun y => (Channel.quadraticWeight_pos _ _ y).le)) hi
  have hmass := mul_le_mul_of_nonneg_left hmB (show 0 ≤ k from (Real.exp_pos _).le)
  have htotal := hmass.trans (hloc.trans hwhole)
  change k / 2 ≤ Channel.normalizer μ u w
  linarith

/-- Direct weighted cubic bound, with no tail or moment accuracy premise. -/
theorem finiteDifference_residual_cubic_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (u : ℝ) (x w : E) (hw : ‖w - x‖ ≤ 1) :
    (∫ y, ‖Real.exp u • y - w‖ ^ 3 ∂Channel.posterior μ u w) ≤
      20 * finiteDifferenceRadius u x ^ 3 := by
  let R := finiteDifferenceRadius u x
  let N := Channel.normalizer μ u w
  let W := Channel.quadraticWeight (Real.exp u) w
  let f : E → ℝ := fun y => ‖Real.exp u • y - w‖ ^ 3
  have hR : 1 ≤ R := finiteDifferenceRadius_ge_one u x
  have hR0 : 0 ≤ R := by linarith
  have hN : 0 < N := Channel.normalizer_pos μ u w
  have hNl : Real.exp (-R ^ 2 / 2) / 2 ≤ N := finiteDifference_normalizer_lower μ hμ hm u x w hw
  have hpoint (y : E) : W y * f y ≤ 8 * R ^ 3 * W y + 8 * R ^ 3 * N := by
    let t := ‖Real.exp u • y - w‖
    have ht : 0 ≤ t := norm_nonneg _
    have hwpos : 0 ≤ W y := (Channel.quadraticWeight_pos _ _ y).le
    have heq : W y = Real.exp (-t ^ 2 / 2) := by
      dsimp [W, t, Channel.quadraticWeight]
      rw [norm_sub_rev]
    by_cases hsmall : t ≤ 2 * R
    · have hpow := pow_le_pow_left₀ ht hsmall 3
      have hh := mul_le_mul_of_nonneg_right hpow hwpos
      dsimp [f, t] at *
      nlinarith [mul_nonneg (show 0 ≤ 8 * R ^ 3 by positivity) hN.le]
    · have htail := cubic_gaussian_weight_tail R t hR (le_of_not_ge hsmall)
      have hn := mul_le_mul_of_nonneg_left hNl (show 0 ≤ 8 * R ^ 3 by positivity)
      rw [heq]
      change Real.exp (-t ^ 2 / 2) * t ^ 3 ≤ _
      have hn' : 4 * R ^ 3 * Real.exp (-R ^ 2 / 2) ≤ 8 * R ^ 3 * N := by
        convert hn using 1
        ring
      calc
        _ = t ^ 3 * Real.exp (-t ^ 2 / 2) := by ring
        _ ≤ 8 * R ^ 3 * N := htail.trans hn'
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hiW := Channel.integrable_quadraticWeight μ (Real.exp u) w
  have hir : Integrable (fun y => 8 * R ^ 3 * W y + 8 * R ^ 3 * N) μ :=
    (hiW.const_mul _).add (integrable_const _)
  have hif : Integrable (fun y => W y * f y) μ := by
    apply hir.mono' (by dsimp [W, f, Channel.quadraticWeight]; fun_prop)
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Channel.quadraticWeight_pos _ _ y).le (by dsimp [f]; positivity))]
    exact hpoint y
  have hnum := integral_mono hif hir hpoint
  have hintW : (∫ y, W y ∂μ) = N := rfl
  rw [integral_add (hiW.const_mul _) (integrable_const _), integral_const_mul, hintW] at hnum
  simp [integral_const] at hnum
  have hratio : N⁻¹ * (∫ y, W y * f y ∂μ) ≤ 16 * R ^ 3 := by
    have hh := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hN.le)
    have hcancel : N⁻¹ * (8 * R ^ 3 * N + 8 * R ^ 3 * N) = 16 * R ^ 3 := by
      field_simp
      ring
    exact hh.trans_eq hcancel
  rw [Channel.posterior_integral_eq_normalized]
  change N⁻¹ * (∫ y, W y * f y ∂μ) ≤ 20 * R ^ 3
  exact hratio.trans (by nlinarith [pow_nonneg hR0 3])

/-- Cubic Jensen for a genuine integrable vector and its actual mean. -/
theorem norm_integral_cube_le {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Ω → F) (hV : MemLp V 3 ν) :
    ‖∫ y, V y ∂ν‖ ^ 3 ≤ ∫ y, ‖V y‖ ^ 3 ∂ν := by
  have hiV : Integrable V ν := hV.integrable (by norm_num)
  let a := ∫ y, ‖V y‖ ∂ν
  have ha : 0 ≤ a := integral_nonneg (fun y => norm_nonneg (V y))
  have hn : ‖∫ y, V y ∂ν‖ ≤ a := norm_integral_le_integral_norm _
  have his : Integrable (fun y => a ^ 3 + 3 * a ^ 2 * (‖V y‖ - a)) ν :=
    (integrable_const _).add ((hiV.norm.sub (integrable_const _)).const_mul _)
  have hscalar (y : Ω) : a ^ 3 + 3 * a ^ 2 * (‖V y‖ - a) ≤ ‖V y‖ ^ 3 := by
    have hh := mul_nonneg (sq_nonneg (‖V y‖ - a)) (show 0 ≤ ‖V y‖ + 2 * a by positivity)
    nlinarith
  have hm := integral_mono his hV.integrable_norm_pow' hscalar
  have his' : Integrable (fun y => 3 * a ^ 2 * (‖V y‖ - a)) ν :=
    (hiV.norm.sub (integrable_const a)).const_mul (3 * a ^ 2)
  rw [integral_add (integrable_const (a ^ 3)) his',
    integral_const_mul, integral_sub hiV.norm (integrable_const _)] at hm
  simp [a] at hm
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 3).trans hm

/-- The genuine centered posterior cubic moment, uniformly on the source unit neighborhood. -/
theorem finiteDifference_centered_cubic_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (u : ℝ) (x w : E) (hw : ‖w - x‖ ≤ 1) :
    (∫ y, ‖Channel.posteriorFluctuation μ u w y‖ ^ 3 ∂Channel.posterior μ u w) ≤
      160 * finiteDifferenceRadius u x ^ 3 := by
  let ν := Channel.posterior μ u w
  let V : E → E := fun y => Real.exp u • y - w
  let m := Channel.posteriorMean μ u w - w
  have hV : MemLp V 3 ν := ((Channel.memLp_posterior_nat μ u w 3).const_smul (Real.exp u)).sub (memLp_const w)
  have hiV : Integrable V ν := hV.integrable (by norm_num)
  have hiSignal : Integrable (fun y : E => Real.exp u • y) ν :=
    ((Channel.memLp_posterior_nat μ u w 3).const_smul (Real.exp u)).integrable (by norm_num)
  have hmV : (∫ y, V y ∂ν) = m := by
    change (∫ y, Real.exp u • y - w ∂ν) = m
    rw [integral_sub hiSignal (integrable_const w)]
    simp [ν, m, Channel.posteriorMean_eq_integral]
  have hm3 : ‖m‖ ^ 3 ≤ ∫ y, ‖V y‖ ^ 3 ∂ν := by
    rw [← hmV]
    exact norm_integral_cube_le ν V hV
  have hU := Channel.memLp_posteriorFluctuation μ u w 3
  have hpoint (y : E) : ‖Channel.posteriorFluctuation μ u w y‖ ^ 3 ≤
      4 * (‖V y‖ ^ 3 + ‖m‖ ^ 3) := by
    have heq : Channel.posteriorFluctuation μ u w y = V y - m := by
      dsimp [Channel.posteriorFluctuation, V, m]
      module
    rw [heq]
    have hn := norm_sub_le (V y) m
    have hp := pow_le_pow_left₀ (norm_nonneg (V y - m)) hn 3
    have hh := mul_nonneg (sq_nonneg (‖V y‖ - ‖m‖)) (show 0 ≤ ‖V y‖ + ‖m‖ by positivity)
    nlinarith
  have hir : Integrable (fun y => 4 * (‖V y‖ ^ 3 + ‖m‖ ^ 3)) ν :=
    (hV.integrable_norm_pow'.add (integrable_const _)).const_mul _
  have hbound := integral_mono hU.integrable_norm_pow' hir hpoint
  rw [integral_const_mul, integral_add hV.integrable_norm_pow' (integrable_const _)] at hbound
  simp only [integral_const, smul_eq_mul] at hbound
  have hvprob : ν.real univ = 1 := by dsimp [ν]; simp
  rw [hvprob, one_mul] at hbound
  have hactual := finiteDifference_residual_cubic_moment μ hμ hm u x w hw
  change (∫ y, ‖V y‖ ^ 3 ∂ν) ≤ 20 * finiteDifferenceRadius u x ^ 3 at hactual
  nlinarith

/-- The actual covariance derivative bound follows from its proved centered third-moment tensor. -/
theorem finiteDifference_covariance_derivative_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (u : ℝ) (x w : E) (hw : ‖w - x‖ ≤ 1) :
    ‖fderiv ℝ (Channel.posteriorCovariance μ u) w‖ ≤ 160 * finiteDifferenceRadius u x ^ 3 :=
  (Channel.norm_fderiv_posteriorCovariance_le_third_moment μ hμ u w).trans
    (finiteDifference_centered_cubic_moment μ hμ hm u x w hw)

end SqrtDiffusion.Tests
