import DiffusionLower.Model.Basic
import DiffusionLower.External.KLS.Spectral.RegularPoincare
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth convex barrier for a closed ball

Source: `main_lower.tex`, the proof of Lemma `lem:reference-posterior`:
"The convex-domain form follows also by approximating the indicator with smooth
convex barriers."

`smoothRamp` is the antiderivative of `Real.smoothTransition` vanishing at the
origin: smooth, zero on `(-∞,0]`, positive and convex on `(0,∞)`, with bounded
first derivative and a second derivative supported in `[0,1]`.

`ballBarrier R y = smoothRamp (‖y‖² - R²)` is then smooth, convex, zero exactly
on the closed ball of radius `R`, and positive outside it.  Its Hessian is
bounded, which is what lets `V + k • ballBarrier R` be an `IsRegularPotential`
for every `k ≥ 0`, with a lower curvature bound that does not degrade as
`k → ∞`.
-/

open MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ContDiff

namespace DiffusionLower.Cloud

/-! ### The scalar ramp -/

/-- The antiderivative of `Real.smoothTransition` vanishing at the origin. -/
noncomputable def smoothRamp (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.smoothTransition s

theorem hasDerivAt_smoothRamp (t : ℝ) :
    HasDerivAt smoothRamp (Real.smoothTransition t) t := by
  refine intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable _ _) ?_
    Real.smoothTransition.continuous.continuousAt
  exact Real.smoothTransition.continuous.stronglyMeasurableAtFilter _ _

@[simp] theorem deriv_smoothRamp : deriv smoothRamp = Real.smoothTransition := by
  funext t
  exact (hasDerivAt_smoothRamp t).deriv

theorem contDiff_smoothRamp : ContDiff ℝ ∞ smoothRamp := by
  rw [contDiff_infty_iff_deriv, deriv_smoothRamp]
  exact ⟨fun t => (hasDerivAt_smoothRamp t).differentiableAt, Real.smoothTransition.contDiff⟩

theorem smoothRamp_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothRamp t = 0 := by
  rw [smoothRamp, intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) ?_]
  · simp
  · intro s hs
    rw [Set.uIcc_of_ge ht] at hs
    exact Real.smoothTransition.zero_of_nonpos hs.2

theorem smoothRamp_nonneg (t : ℝ) : 0 ≤ smoothRamp t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothRamp_of_nonpos ht]
  · rw [smoothRamp]
    refine intervalIntegral.integral_nonneg (le_of_lt ht) fun s _ => Real.smoothTransition.nonneg s

theorem smoothRamp_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < smoothRamp t := by
  rw [smoothRamp]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Real.smoothTransition.continuous.intervalIntegrable _ _) ?_ ht
  intro s hs
  exact Real.smoothTransition.pos_of_pos hs.1

/-- The second derivative of the ramp vanishes outside `[0,1]`. -/
theorem deriv_smoothTransition_eq_zero_of_nonpos {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[nhds t] fun _ : ℝ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

theorem deriv_smoothTransition_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[nhds t] fun _ : ℝ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- The second derivative of the ramp is globally bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, deriv Real.smoothTransition t ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [deriv_smoothTransition_eq_zero_of_nonpos ht]; exact le_max_right _ _
  rcases le_or_gt t 1 with ht1 | ht1
  · refine le_trans ?_ (le_max_left _ _)
    have := hM t ⟨by linarith, by linarith⟩
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
  · rw [deriv_smoothTransition_eq_zero_of_one_lt ht1]; exact le_max_right _ _

/-! ### The barrier for a closed ball -/

variable {m : ℕ}

/-- The inner product of a real Euclidean space as an ordinary continuous
linear map, avoiding the conjugate-linear bundling of `innerSL`. -/
noncomputable def innerCLM (m : ℕ) : Euc m →L[ℝ] (Euc m →L[ℝ] ℝ) := innerSL ℝ

@[simp] theorem innerCLM_apply (y v : Euc m) : innerCLM m y v = ⟪y, v⟫ := rfl

/-- The smooth convex barrier of the closed ball of radius `R`: zero on the
ball, positive outside it. -/
noncomputable def ballBarrier (R : ℝ) (y : Euc m) : ℝ := smoothRamp (‖y‖ ^ 2 - R ^ 2)

theorem contDiff_ballBarrier (R : ℝ) : ContDiff ℝ ∞ (ballBarrier (m := m) R) :=
  contDiff_smoothRamp.comp ((contDiff_norm_sq ℝ).sub contDiff_const)

theorem ballBarrier_nonneg (R : ℝ) (y : Euc m) : 0 ≤ ballBarrier R y :=
  smoothRamp_nonneg _

theorem ballBarrier_eq_zero {R : ℝ} {y : Euc m} (hy : ‖y‖ ≤ R) : ballBarrier R y = 0 := by
  refine smoothRamp_of_nonpos ?_
  nlinarith [norm_nonneg y]

theorem ballBarrier_pos {R : ℝ} (hR : 0 ≤ R) {y : Euc m} (hy : R < ‖y‖) :
    0 < ballBarrier R y := by
  refine smoothRamp_pos_of_pos ?_
  nlinarith [norm_nonneg y]

private theorem hasFDerivAt_normSq_sub (R : ℝ) (y : Euc m) :
    HasFDerivAt (fun z : Euc m => ‖z‖ ^ 2 - R ^ 2) ((2 : ℝ) • innerCLM m y) y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const (R ^ 2)
  refine h.congr_fderiv ?_
  ext v
  have hsl : ∀ a b : Euc m, (innerSL ℝ a) b = ⟪a, b⟫ := fun _ _ => rfl
  simp [innerCLM, two_smul, hsl]

/-- The gradient of the barrier. -/
theorem hasFDerivAt_ballBarrier (R : ℝ) (y : Euc m) :
    HasFDerivAt (ballBarrier R)
      ((2 * Real.smoothTransition (‖y‖ ^ 2 - R ^ 2)) • innerCLM m y) y := by
  have h : HasFDerivAt (ballBarrier R)
      (Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) • ((2 : ℝ) • innerCLM m y)) y :=
    (hasDerivAt_smoothRamp (‖y‖ ^ 2 - R ^ 2)).comp_hasFDerivAt y
      (hasFDerivAt_normSq_sub R y)
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

theorem fderiv_ballBarrier (R : ℝ) (y : Euc m) :
    fderiv ℝ (ballBarrier R) y
      = (2 * Real.smoothTransition (‖y‖ ^ 2 - R ^ 2)) • innerCLM m y :=
  (hasFDerivAt_ballBarrier R y).fderiv

private theorem hasFDerivAt_barrierCoeff (R : ℝ) (y : Euc m) :
    HasFDerivAt (fun z : Euc m => 2 * Real.smoothTransition (‖z‖ ^ 2 - R ^ 2))
      ((4 * deriv Real.smoothTransition (‖y‖ ^ 2 - R ^ 2)) • innerCLM m y) y := by
  have hd : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (‖y‖ ^ 2 - R ^ 2)) (‖y‖ ^ 2 - R ^ 2) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      (‖y‖ ^ 2 - R ^ 2)).hasDerivAt
  have h := (hd.comp_hasFDerivAt y (hasFDerivAt_normSq_sub R y)).const_mul (2 : ℝ)
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- The Hessian of the barrier. -/
theorem hasFDerivAt_fderiv_ballBarrier (R : ℝ) (y : Euc m) :
    HasFDerivAt (fderiv ℝ (ballBarrier R))
      ((2 * Real.smoothTransition (‖y‖ ^ 2 - R ^ 2)) • innerCLM m
        + ((4 * deriv Real.smoothTransition (‖y‖ ^ 2 - R ^ 2)) • innerCLM m y).smulRight
            (innerCLM m y)) y := by
  have hfun : fderiv ℝ (ballBarrier R)
      = fun z : Euc m => (2 * Real.smoothTransition (‖z‖ ^ 2 - R ^ 2)) • innerCLM m z := by
    funext z; exact fderiv_ballBarrier R z
  rw [hfun]
  exact (hasFDerivAt_barrierCoeff R y).smul
    (ContinuousLinearMap.hasFDerivAt (innerCLM m))

/-- The barrier's Hessian quadratic form, explicitly. -/
theorem secondFDeriv_ballBarrier (R : ℝ) (y v : Euc m) :
    fderiv ℝ (fderiv ℝ (ballBarrier R)) y v v
      = 2 * Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) * ‖v‖ ^ 2
        + 4 * deriv Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) * ⟪y, v⟫ ^ 2 := by
  rw [(hasFDerivAt_fderiv_ballBarrier R y).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerCLM_apply, smul_eq_mul]
  rw [real_inner_self_eq_norm_sq]
  ring

/-- The barrier is convex: its Hessian is positive semidefinite. -/
theorem secondFDeriv_ballBarrier_nonneg (R : ℝ) (y v : Euc m) :
    0 ≤ fderiv ℝ (fderiv ℝ (ballBarrier R)) y v v := by
  rw [secondFDeriv_ballBarrier]
  have h1 := Real.smoothTransition.nonneg (‖y‖ ^ 2 - R ^ 2)
  have h2 := deriv_smoothTransition_nonneg (‖y‖ ^ 2 - R ^ 2)
  positivity

/-- The barrier's Hessian is globally bounded: its second derivative term is
supported where `R² ≤ ‖y‖² ≤ R² + 1`, so the factor `‖y‖²` it carries stays
bounded.  This is what keeps `V + k • ballBarrier R` an `IsRegularPotential`
for every `k`. -/
theorem secondFDeriv_ballBarrier_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y v : Euc m,
      fderiv ℝ (fderiv ℝ (ballBarrier R)) y v v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  refine ⟨2 + 4 * M * (R ^ 2 + 1), by positivity, fun y v => ?_⟩
  rw [secondFDeriv_ballBarrier]
  have hcs : ⟪y, v⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := abs_real_inner_le_norm y v
    nlinarith [abs_nonneg (⟪y, v⟫ : ℝ), sq_abs (⟪y, v⟫ : ℝ), norm_nonneg y, norm_nonneg v]
  have hd0 : 0 ≤ deriv Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) :=
    deriv_smoothTransition_nonneg _
  have hst : Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) ≤ 1 :=
    Real.smoothTransition.le_one _
  have hst0 : 0 ≤ Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) :=
    Real.smoothTransition.nonneg _
  -- the second-derivative term is supported where `‖y‖² ≤ R² + 1`
  have hsupp : deriv Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) * ‖y‖ ^ 2
      ≤ M * (R ^ 2 + 1) := by
    rcases lt_or_ge (‖y‖ ^ 2 - R ^ 2) 0 with hq | hq
    · rw [deriv_smoothTransition_eq_zero_of_nonpos hq, zero_mul]
      positivity
    rcases le_or_gt (‖y‖ ^ 2 - R ^ 2) 1 with hq1 | hq1
    · have hy : ‖y‖ ^ 2 ≤ R ^ 2 + 1 := by linarith
      have := hM (‖y‖ ^ 2 - R ^ 2)
      nlinarith [sq_nonneg ‖y‖, norm_nonneg y]
    · rw [deriv_smoothTransition_eq_zero_of_one_lt hq1, zero_mul]
      positivity
  nlinarith [sq_nonneg ‖v‖, norm_nonneg v, hcs, hsupp, hd0, hst, hst0, hM0]

end DiffusionLower.Cloud
