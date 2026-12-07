import DiffusionLower.Smoothness.Tempered
import DiffusionLower.Smoothness.ParametricIntegralDeriv

/-!
# Parametric integrals of tempered integrands

Milestone M7.6e.  `referenceDensity` and the unnormalized posterior first
moment are integrals of the Gaussian kernel against the reference cloud, which
is a probability measure.  This file differentiates such an integral at every
order and transfers the bounds of `Tempered` through it: if each `t`-derivative
of the integrand is bounded by `C e^{b‖x‖} W t x y`, then each `t`-derivative of
the integral is bounded by `C e^{b‖x‖} ∫ W t x y`.

The measurability of the differentiated integrand is the one point that needs
an argument, since the derivative is not given by a formula: it is a pointwise
limit of difference quotients, so `stronglyMeasurable_of_tendsto` applies.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace DiffusionLower

section Measurability

variable {Y : Type*} [MeasurableSpace Y] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in the parameter of a measurable family is measurable: it is
a pointwise limit of difference quotients. -/
theorem stronglyMeasurable_deriv_param {f : ℝ → Y → F} {t : ℝ}
    (hmeas : ∀ s, StronglyMeasurable (f s))
    (hdiff : ∀ y, DifferentiableAt ℝ (fun s => f s y) t) :
    StronglyMeasurable (fun y => deriv (fun s => f s y) t) := by
  have hseq : Tendsto (fun n : ℕ => t + 1 / (n + 1 : ℝ)) atTop (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using Tendsto.const_add t h0
    · filter_upwards with n
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      intro hcon
      have : (1 : ℝ) / (n + 1 : ℝ) = 0 := by linarith
      linarith
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n : ℕ => fun y => ((t + 1 / (n + 1 : ℝ)) - t)⁻¹ •
      (f (t + 1 / (n + 1 : ℝ)) y - f t y)) ?_ ?_
  · intro n
    exact ((hmeas _).sub (hmeas t)).const_smul _
  · refine tendsto_pi_nhds.2 fun y => ?_
    have hslope := (hasDerivAt_iff_tendsto_slope.1 (hdiff y).hasDerivAt).comp hseq
    exact hslope

end Measurability

section Integral

variable {X : Type*} [NormedAddCommGroup X]
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every order of the parametric integral is the integral of that order of the
integrand. -/
theorem IsDominatedDerivFamily.iteratedDeriv_integral {U : Set ℝ} {φ : ℕ → ℝ → Y → F}
    (h : IsDominatedDerivFamily μ U φ) (hU : IsOpen U) (k : ℕ) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv k (fun s => ∫ y, φ 0 s y ∂μ) t = ∫ y, φ k t y ∂μ := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have heq : deriv (iteratedDeriv k (fun r => ∫ y, φ 0 r y ∂μ)) t
          = deriv (fun s => ∫ y, φ k s y ∂μ) t := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hU.mem_nhds ht] with s hs using ih hs
      rw [heq]
      exact (h.hasDerivAt_integral k ht).deriv

variable [IsFiniteMeasure μ]

/-- Iterated `t`-derivatives of a smooth family are measurable in the
integration variable. -/
theorem stronglyMeasurable_iteratedDeriv_param {f : ℝ → Y → F}
    (hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun s => f s y) (Ioi 0))
    (hmeas : ∀ s, 0 < s → StronglyMeasurable (f s)) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    StronglyMeasurable (fun y => iteratedDeriv k (fun s => f s y) t) := by
  induction k generalizing t with
  | zero => simpa using hmeas t ht
  | succ k ih =>
      have hmeas' : ∀ s, 0 < s →
          StronglyMeasurable (fun y => iteratedDeriv k (fun r => f r y) s) :=
        fun s hs => ih hs
      have hcut : StronglyMeasurable
          (fun y => deriv (fun s => (if 0 < s then iteratedDeriv k (fun r => f r y) s else 0)) t) := by
        refine stronglyMeasurable_deriv_param (f := fun s y =>
          if 0 < s then iteratedDeriv k (fun r => f r y) s else 0) ?_ ?_
        · intro s
          by_cases hs : 0 < s
          · simpa [hs] using hmeas' s hs
          · simpa [hs] using stronglyMeasurable_const (α := Y) (b := (0 : F))
        · intro y
          refine DifferentiableAt.congr_of_eventuallyEq
            (hasDerivAt_iteratedDeriv isOpen_Ioi (hsmooth y) ht k).differentiableAt ?_
          filter_upwards [Ioi_mem_nhds ht] with s hs
          have hs0 : (0 : ℝ) < s := hs
          simp [hs0]
      have hfun : (fun y => iteratedDeriv (k + 1) (fun s => f s y) t)
          = fun y => deriv
            (fun s => (if 0 < s then iteratedDeriv k (fun r => f r y) s else 0)) t := by
        funext y
        have hEq : (fun s => (if 0 < s then iteratedDeriv k (fun r => f r y) s else 0))
            =ᶠ[𝓝 t] iteratedDeriv k (fun r => f r y) := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          have hs0 : (0 : ℝ) < s := hs
          simp [hs0]
        rw [iteratedDeriv_succ, hEq.deriv_eq]
      rw [hfun]
      exact hcut

/-- **Differentiating a parametric integral at every order, with the bounds of
`Tempered`.** -/
theorem tempered_integral {f : ℝ → X → Y → F} {W : ℝ → X → Y → ℝ}
    (hsmooth : ∀ x y, ContDiffOn ℝ ∞ (fun s => f s x y) (Ioi 0))
    (hmeas : ∀ s, 0 < s → ∀ x, StronglyMeasurable (fun y => f s x y))
    (hWnn : ∀ t, 0 < t → ∀ x y, 0 ≤ W t x y)
    (hWmeas : ∀ t, 0 < t → ∀ x, StronglyMeasurable (fun y => W t x y))
    (hWbd : ∀ t₁ t₂ : ℝ, 0 < t₁ → ∀ x : X, ∃ M : ℝ, ∀ t ∈ Icc t₁ t₂, ∀ y, W t x y ≤ M)
    (hbd : ∀ t₁ t₂ : ℝ, 0 < t₁ → ∀ k : ℕ, ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ t ∈ Icc t₁ t₂,
      ∀ (x : X) (y : Y), ‖iteratedDeriv k (fun s => f s x y) t‖ ≤
        C * Real.exp (b * ‖x‖) * W t x y) :
    Tempered (fun t x => ∫ y, W t x y ∂μ) (fun t x => ∫ y, f t x y ∂μ) := by
  classical
  -- the derivative family at a fixed `x`, cut off at nonpositive variances
  set φ : X → ℕ → ℝ → Y → F := fun x k t y =>
    if 0 < t then iteratedDeriv k (fun s => f s x y) t else 0 with hφ
  have hmeasφ : ∀ (x : X) (k : ℕ) (t : ℝ), StronglyMeasurable (φ x k t) := by
    intro x k t
    by_cases ht : 0 < t
    · simpa [hφ, ht] using
        stronglyMeasurable_iteratedDeriv_param (hsmooth x) (fun s hs => hmeas s hs x) k ht
    · simpa [hφ, ht] using stronglyMeasurable_const (α := Y) (b := (0 : F))
  have hfam : ∀ x : X, IsDominatedDerivFamily μ (Ioi 0) (φ x) := by
    intro x
    refine ⟨fun k t => (hmeasφ x k t).aestronglyMeasurable, ?_, ?_⟩
    · intro k y t ht
      have ht0 : (0 : ℝ) < t := ht
      have hval : φ x (k + 1) t y = iteratedDeriv (k + 1) (fun s => f s x y) t := by
        simp [hφ, ht0]
      rw [hval]
      refine (hasDerivAt_iteratedDeriv isOpen_Ioi (hsmooth x y) ht k).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht0] with s hs
      have hs0 : (0 : ℝ) < s := hs
      simp [hφ, hs0]
    · intro k t₀ ht₀
      have ht₀0 : (0 : ℝ) < t₀ := ht₀
      obtain ⟨C, b, hC, hb, hCb⟩ := hbd (t₀ / 2) (2 * t₀) (by positivity) k
      obtain ⟨M, hM⟩ := hWbd (t₀ / 2) (2 * t₀) (by positivity) x
      refine ⟨t₀ / 2, by positivity, ?_, fun _ => C * Real.exp (b * ‖x‖) * M,
        integrable_const _, ?_⟩
      · intro s hs
        have : |s - t₀| < t₀ / 2 := by simpa [Real.dist_eq] using hs
        have := abs_lt.1 this
        exact show (0 : ℝ) < s by linarith [this.1]
      · filter_upwards with y s hs
        have hd : |s - t₀| < t₀ / 2 := by simpa [Real.dist_eq] using hs
        have hd' := abs_lt.1 hd
        have hs1 : t₀ / 2 ≤ s := by linarith [hd'.1]
        have hs2 : s ≤ 2 * t₀ := by linarith [hd'.2]
        have hs0 : (0 : ℝ) < s := by linarith
        have hmem : s ∈ Icc (t₀ / 2) (2 * t₀) := ⟨hs1, hs2⟩
        have h1 := hCb s hmem x y
        have h2 := hM s hmem y
        have hW0 := hWnn s hs0 x y
        have hval : φ x k s y = iteratedDeriv k (fun r => f r x y) s := by simp [hφ, hs0]
        rw [hval]
        refine h1.trans ?_
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hzero : ∀ (x : X) (t : ℝ), 0 < t → ∫ y, φ x 0 t y ∂μ = ∫ y, f t x y ∂μ := by
    intro x t ht
    simp [hφ, ht]
  have hintW : ∀ (t : ℝ), 0 < t → ∀ (t₁ t₂ : ℝ), 0 < t₁ → t ∈ Icc t₁ t₂ → ∀ x : X,
      Integrable (fun y => W t x y) μ := by
    intro t ht t₁ t₂ ht₁ hmem x
    obtain ⟨M, hM⟩ := hWbd t₁ t₂ ht₁ x
    refine (integrable_const M).mono' (hWmeas t ht x).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hWnn t ht x y)]
    exact hM t hmem y
  refine ⟨fun x => ?_, fun t ht x => ?_, ?_⟩
  · -- smoothness
    have h := (hfam x).contDiffOn_integral isOpen_Ioi 0
    refine h.congr fun t ht => ?_
    exact (hzero x t ht).symm
  · -- the weight is nonnegative
    exact integral_nonneg fun y => hWnn t ht x y
  · -- the bounds
    intro t₁ t₂ ht₁ k
    obtain ⟨C, b, hC, hb, hCb⟩ := hbd t₁ t₂ ht₁ k
    refine ⟨C, b, hC, hb, fun t ht x => ?_⟩
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le ht₁ ht.1
    have hderiv : iteratedDeriv k (fun s => ∫ y, f s x y ∂μ) t = ∫ y, φ x k t y ∂μ := by
      have heq : (fun s => ∫ y, f s x y ∂μ) =ᶠ[𝓝 t] fun s => ∫ y, φ x 0 s y ∂μ := by
        filter_upwards [Ioi_mem_nhds ht0] with s hs using (hzero x s hs).symm
      rw [heq.iteratedDeriv_eq k]
      exact (hfam x).iteratedDeriv_integral isOpen_Ioi k ht0
    rw [hderiv]
    have hbdy : ∀ y, ‖φ x k t y‖ ≤ C * Real.exp (b * ‖x‖) * W t x y := by
      intro y
      have hval : φ x k t y = iteratedDeriv k (fun s => f s x y) t := by simp [hφ, ht0]
      rw [hval]
      exact hCb t ht x y
    have hintφ : Integrable (fun y => φ x k t y) μ := (hfam x).integrable k ht0
    have hintW' : Integrable (fun y => C * Real.exp (b * ‖x‖) * W t x y) μ :=
      ((hintW t ht0 t₁ t₂ ht₁ ht x).const_mul _)
    calc ‖∫ y, φ x k t y ∂μ‖ ≤ ∫ y, ‖φ x k t y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, C * Real.exp (b * ‖x‖) * W t x y ∂μ :=
          MeasureTheory.integral_mono hintφ.norm hintW' hbdy
      _ = C * Real.exp (b * ‖x‖) * ∫ y, W t x y ∂μ := by
          rw [MeasureTheory.integral_const_mul]

end Integral

end DiffusionLower
