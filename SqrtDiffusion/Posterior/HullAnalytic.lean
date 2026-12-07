import SqrtDiffusion.Posterior.AnalyticExponentialIntegral
import SqrtDiffusion.Posterior.InterpolationMeasure
import SqrtDiffusion.Posterior.InterpolationSectorGeometry
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Holomorphy of exponentially weighted integrals (hull analyticity, module M5)

Let `ℓ_k`, `k ∈ κ` (a `Fintype`), be real measurable functions on a measure space `(Ω, μ)`, let
`V : Ω → E` be a strongly measurable weight with values in a complex Banach space `E`
(`V = 1` for the partition function, `V = Y - m`, or products of two coordinates for moments),
and let `a : P → κ → ℂ` be a holomorphic coefficient map on an open set of a complex normed
space `P` (`P = ℂ` for the time `u`, `P = ℂ × ℂ` for time and radial parameter).
We prove that
`p ↦ ∫ exp(∑_k a_k(p) ℓ_k) V dμ`
is holomorphic, and compute its first and second `u`-derivatives under the integral sign.

Convergence is formulated through the real exponent vectors `r` for which
`‖V‖ exp(∑ r_k ℓ_k)` is integrable (`hullDomain`). Because `ℓ_k` is real, only `Re a_k(p)` enters
(`norm_cexp_hullExponent`), and the hypothesis is `Re a(p) ∈ interior (hullDomain μ V ℓ)`;
equivalently (`mem_interior_hullDomain_of_vertices`) integrability at the `2^|κ|` vertices of a
box about `Re a(p)`. Moment weights `ℓ_j V` stay admissible (`interior_hullDomain_subset_smul`).

Main statements: `differentiableOn_hullIntegral`, `analyticOnNhd_hullIntegral`,
`hasDerivAt_hullIntegral_path`, `hasDerivAt_deriv_hullIntegral_path`,
`differentiableOn_normalizedHullIntegral`, `differentiableOn_hullCovariance`,
`hasDerivAt_log_hullIntegral_path`, `hasDerivAt_deriv_log_hullIntegral_path`,
`hasDerivAt_log_hullIntegral_coord`, `hasDerivAt_hullMean_coord`
(posterior mean and covariance as derivatives of the log-partition function), and the radial
variant `differentiableOn_radialPartition`, `hasDerivAt_radialLogPartition`,
`norm_deriv_radialLogPartition_le`, `differentiableOn_radialJeffreys`.
No hull geometry, non-vanishing of partition functions, or quantitative bounds are asserted here.
-/

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory
open scoped BigOperators Topology

namespace SqrtDiffusion.Posterior

section Hull

variable {Ω κ E : Type*} [MeasurableSpace Ω] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The complex exponent `∑ k, a k * ℓ k x` of a finite family of real statistics. -/
def hullExponent (a : κ → ℂ) (ℓ : κ → Ω → ℝ) (x : Ω) : ℂ :=
  ∑ k, a k * (ℓ k x : ℂ)

/-- The exponentially weighted integral `∫ exp(∑ a_k ℓ_k) V dμ`. -/
def hullIntegral (μ : Measure Ω) (V : Ω → E) (ℓ : κ → Ω → ℝ) (a : κ → ℂ) : E :=
  ∫ x, Complex.exp (hullExponent a ℓ x) • V x ∂μ

/-- Real exponent vectors `r` at which `‖V‖ exp(∑ r_k ℓ_k)` is integrable. -/
def hullDomain (μ : Measure Ω) (V : Ω → E) (ℓ : κ → Ω → ℝ) : Set (κ → ℝ) :=
  {r | Integrable (fun x => ‖V x‖ * Real.exp (∑ k, r k * ℓ k x)) μ}

/-- The vertex `r₀ + 2ρ ε` of the box of half-width `2ρ`, with signs `ε`. -/
def hullVertex (r₀ : κ → ℝ) (ρ : ℝ) (ε : κ → Bool) : κ → ℝ :=
  fun k => r₀ k + 2 * ρ * rectangleSign (ε k)

theorem norm_cexp_hullExponent (a : κ → ℂ) (ℓ : κ → Ω → ℝ) (x : Ω) :
    ‖Complex.exp (hullExponent a ℓ x)‖ = Real.exp (∑ k, (a k).re * ℓ k x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [hullExponent, Complex.re_sum, Complex.mul_re]

theorem measurable_hullExponent {ℓ : κ → Ω → ℝ} (hℓ : ∀ k, Measurable (ℓ k)) (a : κ → ℂ) :
    Measurable (hullExponent a ℓ) := by
  unfold hullExponent
  exact Finset.measurable_sum _ (fun k _ =>
    measurable_const.mul (Complex.measurable_ofReal.comp (hℓ k)))

/-- Some vertex realizes the largest exponent over the polydisc. -/
theorem exists_hullVertex_eq (r₀ : κ → ℝ) (ρ : ℝ) (ℓ : κ → Ω → ℝ) (x : Ω) :
    ∃ ε : κ → Bool, ∑ k, hullVertex r₀ ρ ε k * ℓ k x =
      ∑ k, r₀ k * ℓ k x + 2 * ρ * ∑ k, |ℓ k x| := by
  refine ⟨fun k => decide (0 ≤ ℓ k x), ?_⟩
  have h : ∀ k, rectangleSign (decide (0 ≤ ℓ k x)) * ℓ k x = |ℓ k x| := by
    intro k
    by_cases hk : 0 ≤ ℓ k x
    · simp [rectangleSign, hk, abs_of_nonneg hk]
    · simp [rectangleSign, hk, abs_of_neg (lt_of_not_ge hk)]
  simp only [hullVertex, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h]

theorem hullExponent_re_le {t t₀ : κ → ℂ} {ρ : ℝ} (ht : ∀ k, ‖t k - t₀ k‖ ≤ ρ)
    (ℓ : κ → Ω → ℝ) (x : Ω) :
    ∑ k, (t k).re * ℓ k x ≤ ∑ k, (t₀ k).re * ℓ k x + ρ * ∑ k, |ℓ k x| := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have h0 : |(t k).re - (t₀ k).re| ≤ ‖t k - t₀ k‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (t k - t₀ k)
  have h1 : |(t k).re - (t₀ k).re| ≤ ρ := h0.trans (ht k)
  have h2 : ((t k).re - (t₀ k).re) * ℓ k x ≤ ρ * |ℓ k x| := by
    calc _ ≤ |((t k).re - (t₀ k).re) * ℓ k x| := le_abs_self _
      _ = |(t k).re - (t₀ k).re| * |ℓ k x| := abs_mul _ _
      _ ≤ ρ * |ℓ k x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  linarith


/-- The linear form `w ↦ ∑ k, ℓ_k(x) w_k` on coefficient vectors. -/
def hullCLM (ℓ : κ → Ω → ℝ) (x : Ω) : (κ → ℂ) →L[ℂ] ℂ :=
  ∑ k, (ℓ k x : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) k

theorem hullCLM_apply (ℓ : κ → Ω → ℝ) (x : Ω) (w : κ → ℂ) :
    hullCLM ℓ x w = ∑ k, (ℓ k x : ℂ) * w k := by
  simp [hullCLM]

theorem norm_hullCLM_le (ℓ : κ → Ω → ℝ) (x : Ω) : ‖hullCLM ℓ x‖ ≤ ∑ k, |ℓ k x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun k _ => abs_nonneg _))
    (fun w => ?_)
  rw [hullCLM_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w k) (abs_nonneg _)

open Classical in
/-- Sum of the weighted vertex integrands, a pointwise majorant. -/
def hullMajorant (V : Ω → E) (ℓ : κ → Ω → ℝ) (r₀ : κ → ℝ) (ρ : ℝ) (x : Ω) : ℝ :=
  ∑ ε : κ → Bool, ‖V x‖ * Real.exp (∑ k, hullVertex r₀ ρ ε k * ℓ k x)

theorem integrable_hullMajorant {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ} {r₀ : κ → ℝ}
    {ρ : ℝ} (hv : ∀ ε : κ → Bool, hullVertex r₀ ρ ε ∈ hullDomain μ V ℓ) :
    Integrable (hullMajorant V ℓ r₀ ρ) μ := by
  classical
  unfold hullMajorant
  exact integrable_finsetSum _ (fun ε _ => hv ε)

theorem exp_sum_le_hullMajorant {t t₀ : κ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ht : ∀ k, ‖t k - t₀ k‖ ≤ ρ) (V : Ω → E) (ℓ : κ → Ω → ℝ) (x : Ω) :
    ‖V x‖ * Real.exp (∑ k, (t k).re * ℓ k x + ρ * ∑ k, |ℓ k x|) ≤
      hullMajorant V ℓ (fun k => (t₀ k).re) ρ x := by
  classical
  obtain ⟨ε, hε⟩ := exists_hullVertex_eq (fun k => (t₀ k).re) ρ ℓ x
  have h1 := hullExponent_re_le ht ℓ x
  have hsum : 0 ≤ ∑ k, |ℓ k x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h2 : ∑ k, (t k).re * ℓ k x + ρ * ∑ k, |ℓ k x| ≤
      ∑ k, hullVertex (fun k => (t₀ k).re) ρ ε k * ℓ k x := by
    have h3 := mul_nonneg hρ hsum
    rw [hε]; linarith
  unfold hullMajorant
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (norm_nonneg _)).trans
    (Finset.single_le_sum (f := fun ε : κ → Bool => ‖V x‖ *
      Real.exp (∑ k, hullVertex (fun k => (t₀ k).re) ρ ε k * ℓ k x))
      (fun _ _ => by positivity) (Finset.mem_univ ε))

theorem norm_cexp_smul_le_hullMajorant {t t₀ : κ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ht : ∀ k, ‖t k - t₀ k‖ ≤ ρ) (V : Ω → E) (ℓ : κ → Ω → ℝ) (x : Ω) :
    ‖Complex.exp (hullExponent t ℓ x) • V x‖ ≤
      hullMajorant V ℓ (fun k => (t₀ k).re) ρ x := by
  have hsum : 0 ≤ ∑ k, |ℓ k x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine le_trans ?_ (exp_sum_le_hullMajorant hρ ht V ℓ x)
  rw [norm_smul, norm_cexp_hullExponent, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)

/-- The derivative bound uses the radius to absorb the factor `∑ |ℓ_k|`. -/
theorem norm_hull_deriv_le_majorant {t t₀ : κ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (ht : ∀ k, ‖t k - t₀ k‖ ≤ ρ) (V : Ω → E) (ℓ : κ → Ω → ℝ) (x : Ω) :
    ‖(Complex.exp (hullExponent t ℓ x) • hullCLM ℓ x).smulRight (V x)‖ ≤
      ρ⁻¹ * hullMajorant V ℓ (fun k => (t₀ k).re) ρ x := by
  have hsum : 0 ≤ ∑ k, |ℓ k x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exp_sum_le_hullMajorant hρ.le ht V ℓ x) (inv_nonneg.mpr hρ.le))
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_cexp_hullExponent]
  have hL := norm_hullCLM_le ℓ x
  have hle := Real.le_inv_mul_exp (∑ k, |ℓ k x|) hρ
  calc Real.exp (∑ k, (t k).re * ℓ k x) * ‖hullCLM ℓ x‖ * ‖V x‖
      ≤ Real.exp (∑ k, (t k).re * ℓ k x) * (ρ⁻¹ * Real.exp (ρ * ∑ k, |ℓ k x|)) * ‖V x‖ := by
        gcongr
        exact hL.trans hle
    _ = ρ⁻¹ * (‖V x‖ * Real.exp (∑ k, (t k).re * ℓ k x + ρ * ∑ k, |ℓ k x|)) := by
        rw [Real.exp_add]; ring


/-- Integrability of the complex weights on a polydisc whose vertices are integrable. -/
theorem integrable_hull_of_vertices {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t t₀ : κ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (ht : ∀ k, ‖t k - t₀ k‖ ≤ ρ)
    (hv : ∀ ε : κ → Bool, hullVertex (fun k => (t₀ k).re) ρ ε ∈ hullDomain μ V ℓ) :
    Integrable (fun x => Complex.exp (hullExponent t ℓ x) • V x) μ := by
  refine (integrable_hullMajorant hv).mono' ?_ (Filter.Eventually.of_forall
    (fun x => norm_cexp_smul_le_hullMajorant hρ ht V ℓ x))
  exact (Complex.continuous_exp.measurable.comp (measurable_hullExponent hℓ t)).aestronglyMeasurable.smul hV

theorem hasFDerivAt_hull_term (V : Ω → E) (ℓ : κ → Ω → ℝ) (t : κ → ℂ) (x : Ω) :
    HasFDerivAt (fun t : κ → ℂ => Complex.exp (hullExponent t ℓ x) • V x)
      ((Complex.exp (hullExponent t ℓ x) • hullCLM ℓ x).smulRight (V x)) t := by
  have hlin : HasFDerivAt (fun t : κ → ℂ => hullExponent t ℓ x) (hullCLM ℓ x) t := by
    have : (fun t : κ → ℂ => hullExponent t ℓ x) = fun t => hullCLM ℓ x t := by
      funext t
      rw [hullCLM_apply, hullExponent]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [this]
    exact (hullCLM ℓ x).hasFDerivAt
  exact hlin.cexp.smul_const (V x)

/-- The derivative field `x ↦ (exp(Φ) • L_x).smulRight (V x)` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_hull_deriv {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) (t : κ → ℂ) :
    AEStronglyMeasurable (fun x => (Complex.exp (hullExponent t ℓ x) • hullCLM ℓ x).smulRight (V x)) μ := by
  have hL : AEStronglyMeasurable (fun x => hullCLM ℓ x) μ := by
    unfold hullCLM
    refine Finset.aestronglyMeasurable_fun_sum _ (fun k _ => ?_)
    exact (Complex.measurable_ofReal.comp (hℓ k)).aestronglyMeasurable.smul aestronglyMeasurable_const
  have he : AEStronglyMeasurable (fun x => Complex.exp (hullExponent t ℓ x)) μ :=
    (Complex.continuous_exp.measurable.comp (measurable_hullExponent hℓ t)).aestronglyMeasurable
  exact (ContinuousLinearMap.smulRightL ℂ (κ → ℂ) E).aestronglyMeasurable_comp₂ (he.smul hL) hV


/-- The Fréchet derivative of `hullIntegral`, as an integral of continuous linear maps. -/
def hullFDeriv (μ : Measure Ω) (V : Ω → E) (ℓ : κ → Ω → ℝ) (t : κ → ℂ) : (κ → ℂ) →L[ℂ] E :=
  ∫ x, (Complex.exp (hullExponent t ℓ x) • hullCLM ℓ x).smulRight (V x) ∂μ

/-- Differentiation under the integral sign, from integrability of the `2^|κ|` vertex weights of a
box of half-width `2ρ` around the real parts `Re t₀_k`. -/
theorem hasFDerivAt_hullIntegral_of_vertices {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t₀ : κ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hv : ∀ ε : κ → Bool, hullVertex (fun k => (t₀ k).re) ρ ε ∈ hullDomain μ V ℓ) :
    HasFDerivAt (hullIntegral μ V ℓ) (hullFDeriv μ V ℓ t₀) t₀ := by
  have hball : ∀ t ∈ Metric.ball t₀ ρ, ∀ k, ‖t k - t₀ k‖ ≤ ρ := by
    intro t ht k
    have h : ‖t - t₀‖ < ρ := by simpa [dist_eq_norm] using ht
    exact ((norm_le_pi_norm (t - t₀) k).trans h.le)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := μ)
    (F := fun t x => Complex.exp (hullExponent t ℓ x) • V x)
    (F' := fun t x => (Complex.exp (hullExponent t ℓ x) • hullCLM ℓ x).smulRight (V x))
    (x₀ := t₀) (s := Metric.ball t₀ ρ)
    (bound := fun x => ρ⁻¹ * hullMajorant V ℓ (fun k => (t₀ k).re) ρ x)
    (Metric.ball_mem_nhds t₀ hρ)
    (Filter.Eventually.of_forall (fun t =>
      (Complex.continuous_exp.measurable.comp (measurable_hullExponent hℓ t)).aestronglyMeasurable.smul hV))
    (integrable_hull_of_vertices hV hℓ hρ.le (fun k => by simp [hρ.le]) hv)
    (aestronglyMeasurable_hull_deriv hV hℓ t₀)
    (Filter.Eventually.of_forall (fun x t ht =>
      norm_hull_deriv_le_majorant hρ (hball t ht) V ℓ x))
    ((integrable_hullMajorant hv).const_mul _)
    (Filter.Eventually.of_forall (fun x t _ => hasFDerivAt_hull_term V ℓ t x))
  exact h


theorem exists_hullVertices_of_mem_interior {r₀ : κ → ℝ} {D : Set (κ → ℝ)}
    (h : r₀ ∈ interior D) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : κ → Bool, hullVertex r₀ ρ ε ∈ D := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  refine ⟨δ / 4, by positivity, fun ε => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro k
  have : |2 * (δ / 4) * rectangleSign (ε k)| = δ / 2 := by
    cases ε k <;> simp [rectangleSign, abs_of_pos, show (0:ℝ) < δ by positivity] <;> ring_nf
  simp only [hullVertex, Real.dist_eq, add_sub_cancel_left, this]
  linarith

theorem mem_interior_hullDomain_of_vertices {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {r₀ : κ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hv : ∀ ε : κ → Bool, hullVertex r₀ ρ ε ∈ hullDomain μ V ℓ) :
    r₀ ∈ interior (hullDomain μ V ℓ) := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds r₀ hρ) (fun r hr => ?_)
  have hr' : ∀ k, ‖((r k : ℝ) : ℂ) - ((r₀ k : ℝ) : ℂ)‖ ≤ ρ := by
    intro k
    have := (dist_pi_lt_iff hρ).mp (Metric.mem_ball.mp hr) k
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.dist_eq _ _ ▸ this).le
  have hmeas : AEStronglyMeasurable (fun x => ‖V x‖ * Real.exp (∑ k, r k * ℓ k x)) μ := by
    refine hV.norm.mul ?_
    exact (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum _ (fun k _ => measurable_const.mul (hℓ k)))).aestronglyMeasurable
  refine (integrable_hullMajorant hv).mono' hmeas (Filter.Eventually.of_forall (fun x => ?_))
  have h1 := exp_sum_le_hullMajorant hρ.le hr' V ℓ x
  have hsum : 0 ≤ ∑ k, |ℓ k x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  simp only [Complex.ofReal_re] at h1
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ h1
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hρ.le hsum]))
    (norm_nonneg _)


/-- Weighted integrability at every point whose real part is in the domain. -/
theorem integrable_hull_of_mem_domain {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ hullDomain μ V ℓ) :
    Integrable (fun x => Complex.exp (hullExponent t ℓ x) • V x) μ := by
  have h : Integrable (fun x => ‖Complex.exp (hullExponent t ℓ x) • V x‖) μ := by
    refine ht.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp only [norm_smul, norm_cexp_hullExponent]
    ring
  exact (integrable_norm_iff ((Complex.continuous_exp.measurable.comp
    (measurable_hullExponent hℓ t)).aestronglyMeasurable.smul hV)).mp h

/-- Joint complex Fréchet differentiability of the exponentially weighted integral. -/
theorem hasFDerivAt_hullIntegral {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ)) :
    HasFDerivAt (hullIntegral μ V ℓ) (hullFDeriv μ V ℓ t) t := by
  obtain ⟨ρ, hρ, hv⟩ := exists_hullVertices_of_mem_interior ht
  exact hasFDerivAt_hullIntegral_of_vertices hV hℓ hρ hv

theorem integrable_hull_deriv {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ)) :
    Integrable (fun x => (Complex.exp (hullExponent t ℓ x) • hullCLM ℓ x).smulRight (V x)) μ := by
  obtain ⟨ρ, hρ, hv⟩ := exists_hullVertices_of_mem_interior ht
  refine ((integrable_hullMajorant hv).const_mul ρ⁻¹).mono'
    (aestronglyMeasurable_hull_deriv hV hℓ t) (Filter.Eventually.of_forall (fun x => ?_))
  exact norm_hull_deriv_le_majorant hρ (fun k => by simp [hρ.le]) V ℓ x

theorem hullDerivTerm_apply (V : Ω → E) (ℓ : κ → Ω → ℝ) (t w : κ → ℂ) (x : Ω) :
    ((Complex.exp (hullExponent t ℓ x) • hullCLM ℓ x).smulRight (V x)) w =
      (hullExponent w ℓ x * Complex.exp (hullExponent t ℓ x)) • V x := by
  rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    hullCLM_apply]
  congr 1
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- The derivative acts on a direction `w` by integrating `(∑ w_k ℓ_k) exp(∑ t_k ℓ_k) V`. -/
theorem hullFDeriv_apply {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ)) (w : κ → ℂ) :
    hullFDeriv μ V ℓ t w =
      ∫ x, (hullExponent w ℓ x * Complex.exp (hullExponent t ℓ x)) • V x ∂μ := by
  unfold hullFDeriv
  rw [ContinuousLinearMap.integral_apply (integrable_hull_deriv hV hℓ ht)]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => hullDerivTerm_apply V ℓ t w x))

theorem integrable_hull_path_deriv {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ)) (w : κ → ℂ) :
    Integrable (fun x => (hullExponent w ℓ x * Complex.exp (hullExponent t ℓ x)) • V x) μ := by
  have h := ((ContinuousLinearMap.apply ℂ E w).integrable_comp (integrable_hull_deriv hV hℓ ht))
  exact h.congr (Filter.Eventually.of_forall (fun x => hullDerivTerm_apply V ℓ t w x))


/-- Chain rule: the integral along a differentiable coefficient map on a normed space. -/
theorem hasFDerivAt_hullIntegral_comp {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {a : P → κ → ℂ} {a' : P →L[ℂ] (κ → ℂ)}
    {p : P} (ha : HasFDerivAt a a' p)
    (hdom : (fun k => (a p k).re) ∈ interior (hullDomain μ V ℓ)) :
    HasFDerivAt (fun q => hullIntegral μ V ℓ (a q)) ((hullFDeriv μ V ℓ (a p)).comp a') p :=
  (hasFDerivAt_hullIntegral hV hℓ hdom).comp p ha

/-- Holomorphy of the exponentially weighted integral in an arbitrary complex parameter. -/
theorem differentiableOn_hullIntegral {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {U : Set P} (hU : IsOpen U)
    {a : P → κ → ℂ} (ha : ∀ k, DifferentiableOn ℂ (fun p => a p k) U)
    (hdom : ∀ p ∈ U, (fun k => (a p k).re) ∈ interior (hullDomain μ V ℓ)) :
    DifferentiableOn ℂ (fun p => hullIntegral μ V ℓ (a p)) U := by
  intro p hp
  have hd : DifferentiableAt ℂ a p :=
    differentiableAt_pi.mpr (fun k => (ha k).differentiableAt (hU.mem_nhds hp))
  exact ((hasFDerivAt_hullIntegral hV hℓ (hdom p hp)).differentiableAt.comp p hd).differentiableWithinAt

/-- Scalar parameters give complex analyticity. -/
theorem analyticOnNhd_hullIntegral {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {U : Set ℂ} (hU : IsOpen U)
    {a : ℂ → κ → ℂ} (ha : ∀ k, DifferentiableOn ℂ (fun z => a z k) U)
    (hdom : ∀ z ∈ U, (fun k => (a z k).re) ∈ interior (hullDomain μ V ℓ)) :
    AnalyticOnNhd ℂ (fun z => hullIntegral μ V ℓ (a z)) U :=
  (differentiableOn_hullIntegral hV hℓ hU ha hdom).analyticOnNhd hU

/-- First derivative along a path, under the integral sign. -/
theorem hasDerivAt_hullIntegral_path {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k))
    {a : ℂ → κ → ℂ} {a' : κ → ℂ} {u : ℂ} (ha : ∀ k, HasDerivAt (fun z => a z k) (a' k) u)
    (hdom : (fun k => (a u k).re) ∈ interior (hullDomain μ V ℓ)) :
    HasDerivAt (fun z => hullIntegral μ V ℓ (a z))
      (∫ x, (hullExponent a' ℓ x * Complex.exp (hullExponent (a u) ℓ x)) • V x ∂μ) u := by
  have h := (hasFDerivAt_hullIntegral hV hℓ hdom).comp_hasDerivAt u (hasDerivAt_pi.mpr ha)
  rwa [hullFDeriv_apply hV hℓ hdom] at h


theorem abs_le_inv_mul_exp_add (c y : ℝ) (hc : 0 < c) :
    |y| ≤ c⁻¹ * (Real.exp (c * y) + Real.exp (-(c * y))) := by
  have h1 := Real.le_inv_mul_exp |y| hc
  have h2 : Real.exp (c * |y|) ≤ Real.exp (c * y) + Real.exp (-(c * y)) := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; have := Real.exp_pos (-(c * y)); linarith
    · rw [h, mul_neg]; have := Real.exp_pos (c * y); linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le))

open Classical in
/-- Shift of the `j`-th coordinate of a real exponent vector. -/
def hullShift (r : κ → ℝ) (j : κ) (c : ℝ) : κ → ℝ := fun k => r k + if k = j then c else 0

theorem sum_hullShift_mul (r : κ → ℝ) (j : κ) (c : ℝ) (ℓ : κ → Ω → ℝ) (x : Ω) :
    ∑ k, hullShift r j c k * ℓ k x = ∑ k, r k * ℓ k x + c * ℓ j x := by
  classical
  simp [hullShift, add_mul, Finset.sum_add_distrib, ite_mul]

theorem dist_hullShift_le (r : κ → ℝ) (j : κ) (c : ℝ) : dist (hullShift r j c) r ≤ |c| := by
  classical
  refine (dist_pi_le_iff (abs_nonneg c)).mpr (fun k => ?_)
  by_cases hk : k = j <;> simp [hullShift, hk]

/-- A coordinate moment weight `ℓ_j V` is integrable at every interior point of the domain. -/
theorem mem_hullDomain_smul_of_mem_interior {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) (j : κ) {r : κ → ℝ}
    (hr : r ∈ interior (hullDomain μ V ℓ)) :
    r ∈ hullDomain μ (fun x => (ℓ j x : ℂ) • V x) ℓ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hr)
  have hc : 0 < δ / 2 := by positivity
  have hmem : ∀ s : ℝ, |s| = δ / 2 → hullShift r j s ∈ hullDomain μ V ℓ := by
    intro s hs
    refine hball (Metric.mem_ball.mpr ?_)
    exact lt_of_le_of_lt (dist_hullShift_le r j s) (by rw [hs]; linarith)
  have hp := hmem (δ / 2) (abs_of_pos hc)
  have hm := hmem (-(δ / 2)) (by rw [abs_neg]; exact abs_of_pos hc)
  have hbound : Integrable (fun x => (δ / 2)⁻¹ * (‖V x‖ * Real.exp (∑ k, hullShift r j (δ / 2) k * ℓ k x) +
      ‖V x‖ * Real.exp (∑ k, hullShift r j (-(δ / 2)) k * ℓ k x))) μ :=
    (hp.add hm).const_mul _
  have hmeas : AEStronglyMeasurable (fun x => ‖(ℓ j x : ℂ) • V x‖ *
      Real.exp (∑ k, r k * ℓ k x)) μ := by
    refine (((Complex.measurable_ofReal.comp (hℓ j)).aestronglyMeasurable.smul hV).norm).mul ?_
    exact (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum _ (fun k _ => measurable_const.mul (hℓ k)))).aestronglyMeasurable
  refine hbound.mono' hmeas (Filter.Eventually.of_forall (fun x => ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  rw [sum_hullShift_mul, sum_hullShift_mul]
  have h := abs_le_inv_mul_exp_add (δ / 2) (ℓ j x) hc
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hE : Real.exp (∑ k, r k * ℓ k x + (δ / 2) * ℓ j x) = Real.exp (∑ k, r k * ℓ k x) * Real.exp ((δ / 2) * ℓ j x) := Real.exp_add _ _
  have hE' : Real.exp (∑ k, r k * ℓ k x + (-(δ / 2)) * ℓ j x) = Real.exp (∑ k, r k * ℓ k x) * Real.exp (-((δ / 2) * ℓ j x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hE, hE']
  have hnn : 0 ≤ ‖V x‖ * Real.exp (∑ k, r k * ℓ k x) := by positivity
  calc |ℓ j x| * ‖V x‖ * Real.exp (∑ k, r k * ℓ k x)
      = |ℓ j x| * (‖V x‖ * Real.exp (∑ k, r k * ℓ k x)) := by ring
    _ ≤ ((δ / 2)⁻¹ * (Real.exp ((δ / 2) * ℓ j x) + Real.exp (-((δ / 2) * ℓ j x)))) *
          (‖V x‖ * Real.exp (∑ k, r k * ℓ k x)) := mul_le_mul_of_nonneg_right h hnn
    _ = _ := by ring

theorem interior_hullDomain_subset_smul {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) (j : κ) :
    interior (hullDomain μ V ℓ) ⊆ interior (hullDomain μ (fun x => (ℓ j x : ℂ) • V x) ℓ) :=
  interior_maximal (fun _ hr => mem_hullDomain_smul_of_mem_interior hV hℓ j hr) isOpen_interior


theorem integrable_hull_smul_ell {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ)) (j : κ) :
    Integrable (fun x => Complex.exp (hullExponent t ℓ x) • ((ℓ j x : ℂ) • V x)) μ :=
  integrable_hull_of_mem_domain
    (V := fun x => (ℓ j x : ℂ) • V x)
    ((Complex.measurable_ofReal.comp (hℓ j)).aestronglyMeasurable.smul hV) hℓ
    (mem_hullDomain_smul_of_mem_interior hV hℓ j ht)

/-- Directional derivative as a sum of coordinate moments. -/
theorem hullFDeriv_apply_eq_sum {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ)) (w : κ → ℂ) :
    hullFDeriv μ V ℓ t w =
      ∑ k, w k • hullIntegral μ (fun x => (ℓ k x : ℂ) • V x) ℓ t := by
  rw [hullFDeriv_apply hV hℓ ht]
  unfold hullIntegral
  simp only [← integral_smul]
  rw [← integral_finsetSum Finset.univ (μ := μ)
    (f := fun k a => w k • (Complex.exp (hullExponent t ℓ a) • ((ℓ k a : ℂ) • V a)))
    (fun k _ => (integrable_hull_smul_ell hV hℓ ht k).smul (w k))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have h : hullExponent w ℓ x = ∑ k, w k * (ℓ k x : ℂ) := rfl
  beta_reduce
  rw [h, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [smul_smul, smul_smul]
  congr 1
  ring


/-- Quadratic moment weights are integrable at every interior point. -/
theorem integrable_hull_path_deriv_sq {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ)) (w : κ → ℂ) :
    Integrable (fun x => (hullExponent w ℓ x ^ 2 * Complex.exp (hullExponent t ℓ x)) • V x) μ := by
  have hVkm : ∀ k, AEStronglyMeasurable (fun x => (ℓ k x : ℂ) • V x) μ := fun k =>
    (Complex.measurable_ofReal.comp (hℓ k)).aestronglyMeasurable.smul hV
  have hpt : ∀ x, ∑ k, w k • ((hullExponent w ℓ x * Complex.exp (hullExponent t ℓ x)) •
      ((ℓ k x : ℂ) • V x)) =
        (hullExponent w ℓ x ^ 2 * Complex.exp (hullExponent t ℓ x)) • V x := by
    intro x
    have h : hullExponent w ℓ x = ∑ k, w k * (ℓ k x : ℂ) := rfl
    simp only [smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    calc ∑ k, w k * ((hullExponent w ℓ x * Complex.exp (hullExponent t ℓ x)) * (ℓ k x : ℂ))
        = (hullExponent w ℓ x * Complex.exp (hullExponent t ℓ x)) *
            ∑ k, w k * (ℓ k x : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by rw [← h]; ring
  have := integrable_finsetSum Finset.univ (fun k _ =>
    (integrable_hull_path_deriv (hVkm k) hℓ
      (interior_hullDomain_subset_smul hV hℓ k ht) w).smul (w k))
  exact this.congr (Filter.Eventually.of_forall (fun x => hpt x))

/-- Second derivative along a path, under the integral sign:
`(d/dz)² ∫ e^{a·ℓ} V = ∫ ((a'·ℓ)² + a''·ℓ) e^{a·ℓ} V`. -/
theorem hasDerivAt_deriv_hullIntegral_path {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {U : Set ℂ} (hU : IsOpen U)
    {u : ℂ} (hu : u ∈ U) {a a' a'' : ℂ → κ → ℂ}
    (ha : ∀ z ∈ U, ∀ k, HasDerivAt (fun w => a w k) (a' z k) z)
    (ha' : ∀ z ∈ U, ∀ k, HasDerivAt (fun w => a' w k) (a'' z k) z)
    (hdom : ∀ z ∈ U, (fun k => (a z k).re) ∈ interior (hullDomain μ V ℓ)) :
    HasDerivAt (deriv (fun z => hullIntegral μ V ℓ (a z)))
      (∫ x, ((hullExponent (a'' u) ℓ x + hullExponent (a' u) ℓ x ^ 2) *
        Complex.exp (hullExponent (a u) ℓ x)) • V x ∂μ) u := by
  set Vk : κ → Ω → E := fun k x => (ℓ k x : ℂ) • V x with hVk
  have hVkm : ∀ k, AEStronglyMeasurable (Vk k) μ := fun k =>
    (Complex.measurable_ofReal.comp (hℓ k)).aestronglyMeasurable.smul hV
  have hdomk : ∀ z ∈ U, ∀ k, (fun j => (a z j).re) ∈ interior (hullDomain μ (Vk k) ℓ) :=
    fun z hz k => interior_hullDomain_subset_smul hV hℓ k (hdom z hz)
  have hderiv : ∀ z ∈ U, deriv (fun z => hullIntegral μ V ℓ (a z)) z =
      ∑ k, a' z k • hullIntegral μ (Vk k) ℓ (a z) := by
    intro z hz
    rw [(hasDerivAt_hullIntegral_path hV hℓ (ha z hz) (hdom z hz)).deriv,
      ← hullFDeriv_apply hV hℓ (hdom z hz), hullFDeriv_apply_eq_sum hV hℓ (hdom z hz)]
  have hN : ∀ k, HasDerivAt (fun z => hullIntegral μ (Vk k) ℓ (a z))
      (∫ x, (hullExponent (a' u) ℓ x * Complex.exp (hullExponent (a u) ℓ x)) • Vk k x ∂μ) u :=
    fun k => hasDerivAt_hullIntegral_path (hVkm k) hℓ (ha u hu) (hdomk u hu k)
  have hG : HasDerivAt (fun z => ∑ k, a' z k • hullIntegral μ (Vk k) ℓ (a z))
      (∑ k, (a' u k • ∫ x, (hullExponent (a' u) ℓ x * Complex.exp (hullExponent (a u) ℓ x)) •
        Vk k x ∂μ + a'' u k • hullIntegral μ (Vk k) ℓ (a u))) u := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    exact (HasDerivAt.smul (ha' u hu k) (hN k)).congr_deriv (by rw [add_comm])
  have hG' := hG.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hu) hderiv)
  refine hG'.congr_deriv ?_
  have hpt : ∀ x, ∑ k, a' u k • ((hullExponent (a' u) ℓ x * Complex.exp (hullExponent (a u) ℓ x)) •
      Vk k x) = (hullExponent (a' u) ℓ x ^ 2 * Complex.exp (hullExponent (a u) ℓ x)) • V x := by
    intro x
    have h : hullExponent (a' u) ℓ x = ∑ k, a' u k * (ℓ k x : ℂ) := rfl
    simp only [hVk, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    calc ∑ k, a' u k * ((hullExponent (a' u) ℓ x * Complex.exp (hullExponent (a u) ℓ x)) *
          (ℓ k x : ℂ))
        = (hullExponent (a' u) ℓ x * Complex.exp (hullExponent (a u) ℓ x)) *
            ∑ k, a' u k * (ℓ k x : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by rw [← h]; ring
  have hi : ∀ k, Integrable (fun x => a' u k • ((hullExponent (a' u) ℓ x *
      Complex.exp (hullExponent (a u) ℓ x)) • Vk k x)) μ := fun k =>
    (integrable_hull_path_deriv (hVkm k) hℓ (hdomk u hu k) (a' u)).smul (a' u k)
  have hi2 := integrable_hull_path_deriv_sq hV hℓ (hdom u hu) (a' u)
  have hi1 := integrable_hull_path_deriv hV hℓ (hdom u hu) (a'' u)
  have hA : ∑ k, a'' u k • hullIntegral μ (Vk k) ℓ (a u) =
      ∫ x, (hullExponent (a'' u) ℓ x * Complex.exp (hullExponent (a u) ℓ x)) • V x ∂μ := by
    rw [← hullFDeriv_apply_eq_sum hV hℓ (hdom u hu), hullFDeriv_apply hV hℓ (hdom u hu)]
  have hB : ∑ k, a' u k • ∫ x, (hullExponent (a' u) ℓ x * Complex.exp (hullExponent (a u) ℓ x)) •
      Vk k x ∂μ = ∫ x, (hullExponent (a' u) ℓ x ^ 2 *
        Complex.exp (hullExponent (a u) ℓ x)) • V x ∂μ := by
    simp only [← integral_smul]
    rw [← integral_finsetSum Finset.univ (fun k _ => hi k)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => hpt x))
  rw [Finset.sum_add_distrib, hA, hB, ← integral_add hi2 hi1]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only [← add_smul]
  congr 1
  ring


/-! ### Normalized quantities -/

/-- The normalized complex moment `Z(a)⁻¹ ∫ e^{a·ℓ} V dμ`, where `Z` is the partition function. -/
def normalizedHullIntegral (μ : Measure Ω) (V : Ω → E) (ℓ : κ → Ω → ℝ) (a : κ → ℂ) : E :=
  (hullIntegral μ (fun _ => (1 : ℂ)) ℓ a)⁻¹ • hullIntegral μ V ℓ a

/-- Holomorphy of normalized moments where the partition function does not vanish. -/
theorem differentiableOn_normalizedHullIntegral {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {U : Set P} (hU : IsOpen U)
    {a : P → κ → ℂ} (ha : ∀ k, DifferentiableOn ℂ (fun p => a p k) U)
    (hdom1 : ∀ p ∈ U, (fun k => (a p k).re) ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ))
    (hdomV : ∀ p ∈ U, (fun k => (a p k).re) ∈ interior (hullDomain μ V ℓ))
    (hZ : ∀ p ∈ U, hullIntegral μ (fun _ => (1 : ℂ)) ℓ (a p) ≠ 0) :
    DifferentiableOn ℂ (fun p => normalizedHullIntegral μ V ℓ (a p)) U := by
  have h1 := differentiableOn_hullIntegral (V := fun _ => (1 : ℂ)) aestronglyMeasurable_const
    hℓ hU ha hdom1
  exact (h1.inv hZ).smul (differentiableOn_hullIntegral hV hℓ hU ha hdomV)

/-- The normalized complex covariance of two scalar weights `V₁`, `V₂`. -/
def hullCovariance (μ : Measure Ω) (ℓ : κ → Ω → ℝ) (V₁ V₂ : Ω → ℂ) (a : κ → ℂ) : ℂ :=
  normalizedHullIntegral μ (fun x => V₁ x * V₂ x) ℓ a -
    normalizedHullIntegral μ V₁ ℓ a * normalizedHullIntegral μ V₂ ℓ a

/-- Holomorphy of the normalized covariance of two weights. -/
theorem differentiableOn_hullCovariance {μ : Measure Ω} {V₁ V₂ : Ω → ℂ} {ℓ : κ → Ω → ℝ}
    (hV₁ : AEStronglyMeasurable V₁ μ) (hV₂ : AEStronglyMeasurable V₂ μ)
    (hℓ : ∀ k, Measurable (ℓ k))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {U : Set P} (hU : IsOpen U)
    {a : P → κ → ℂ} (ha : ∀ k, DifferentiableOn ℂ (fun p => a p k) U)
    (hdom1 : ∀ p ∈ U, (fun k => (a p k).re) ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ))
    (hdom₁ : ∀ p ∈ U, (fun k => (a p k).re) ∈ interior (hullDomain μ V₁ ℓ))
    (hdom₂ : ∀ p ∈ U, (fun k => (a p k).re) ∈ interior (hullDomain μ V₂ ℓ))
    (hdom₁₂ : ∀ p ∈ U, (fun k => (a p k).re) ∈ interior (hullDomain μ (fun x => V₁ x * V₂ x) ℓ))
    (hZ : ∀ p ∈ U, hullIntegral μ (fun _ => (1 : ℂ)) ℓ (a p) ≠ 0) :
    DifferentiableOn ℂ (fun p => hullCovariance μ ℓ V₁ V₂ (a p)) U := by
  have h₁ := differentiableOn_normalizedHullIntegral hV₁ hℓ hU ha hdom1 hdom₁ hZ
  have h₂ := differentiableOn_normalizedHullIntegral hV₂ hℓ hU ha hdom1 hdom₂ hZ
  have h₁₂ := differentiableOn_normalizedHullIntegral (hV₁.mul hV₂) hℓ hU ha hdom1 hdom₁₂ hZ
  exact h₁₂.sub (h₁.mul h₂)


/-! ### Log-partition function: means and covariances -/

/-- Normalized complex expectation of `f` under `V e^{t·ℓ} μ / Z`. -/
def hullExpectation (μ : Measure Ω) (V : Ω → ℂ) (ℓ : κ → Ω → ℝ) (t : κ → ℂ) (f : Ω → ℂ) : ℂ :=
  (∫ x, f x * Complex.exp (hullExponent t ℓ x) * V x ∂μ) / hullIntegral μ V ℓ t

/-- First derivative of the log-partition function along a path. -/
theorem hasDerivAt_log_hullIntegral_path {μ : Measure Ω} {V : Ω → ℂ} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k))
    {a : ℂ → κ → ℂ} {a' : κ → ℂ} {u : ℂ} (ha : ∀ k, HasDerivAt (fun z => a z k) (a' k) u)
    (hdom : (fun k => (a u k).re) ∈ interior (hullDomain μ V ℓ))
    (hslit : hullIntegral μ V ℓ (a u) ∈ Complex.slitPlane) :
    HasDerivAt (fun z => Complex.log (hullIntegral μ V ℓ (a z)))
      (hullExpectation μ V ℓ (a u) (hullExponent a' ℓ)) u := by
  have h := (hasDerivAt_hullIntegral_path hV hℓ ha hdom).clog hslit
  refine h.congr_deriv ?_
  unfold hullExpectation
  congr 1

/-- Second derivative of the log-partition function along a path: the complex variance of
`a'·ℓ` plus the mean of `a''·ℓ`. -/
theorem hasDerivAt_deriv_log_hullIntegral_path {μ : Measure Ω} {V : Ω → ℂ} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {U : Set ℂ} (hU : IsOpen U)
    {u : ℂ} (hu : u ∈ U) {a a' a'' : ℂ → κ → ℂ}
    (ha : ∀ z ∈ U, ∀ k, HasDerivAt (fun w => a w k) (a' z k) z)
    (ha' : ∀ z ∈ U, ∀ k, HasDerivAt (fun w => a' w k) (a'' z k) z)
    (hdom : ∀ z ∈ U, (fun k => (a z k).re) ∈ interior (hullDomain μ V ℓ))
    (hslit : ∀ z ∈ U, hullIntegral μ V ℓ (a z) ∈ Complex.slitPlane) :
    HasDerivAt (deriv (fun z => Complex.log (hullIntegral μ V ℓ (a z))))
      (hullExpectation μ V ℓ (a u) (fun x => hullExponent (a'' u) ℓ x) +
        (hullExpectation μ V ℓ (a u) (fun x => hullExponent (a' u) ℓ x ^ 2) -
          hullExpectation μ V ℓ (a u) (hullExponent (a' u) ℓ) ^ 2)) u := by
  set F : ℂ → ℂ := fun z => hullIntegral μ V ℓ (a z) with hF
  have hF1 : ∀ z ∈ U, HasDerivAt F (∫ x, (hullExponent (a' z) ℓ x *
      Complex.exp (hullExponent (a z) ℓ x)) • V x ∂μ) z :=
    fun z hz => hasDerivAt_hullIntegral_path hV hℓ (ha z hz) (hdom z hz)
  have hlog : ∀ z ∈ U, deriv (fun z => Complex.log (F z)) z = deriv F z / F z := by
    intro z hz
    rw [((hF1 z hz).clog (hslit z hz)).deriv, (hF1 z hz).deriv]
  have h2 := hasDerivAt_deriv_hullIntegral_path hV hℓ hU hu ha ha' hdom
  have hFu : HasDerivAt F (deriv F u) u := (hF1 u hu).differentiableAt.hasDerivAt
  have hdiv := h2.div (hF1 u hu) (show F u ≠ 0 from Complex.slitPlane_ne_zero (hslit u hu))
  have hdiv' := hdiv.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hu) (fun z hz => hlog z hz))
  refine hdiv'.congr_deriv ?_
  have hFne : F u ≠ 0 := Complex.slitPlane_ne_zero (hslit u hu)
  have hi1 := integrable_hull_path_deriv hV hℓ (hdom u hu) (a'' u)
  have hi2 := integrable_hull_path_deriv_sq hV hℓ (hdom u hu) (a' u)
  have hsum : (∫ x, ((hullExponent (a'' u) ℓ x + hullExponent (a' u) ℓ x ^ 2) *
        Complex.exp (hullExponent (a u) ℓ x)) • V x ∂μ) =
      (∫ x, hullExponent (a'' u) ℓ x * Complex.exp (hullExponent (a u) ℓ x) * V x ∂μ) +
        ∫ x, hullExponent (a' u) ℓ x ^ 2 * Complex.exp (hullExponent (a u) ℓ x) * V x ∂μ := by
    have hadd := integral_add hi1 hi2
    simp only [smul_eq_mul] at hadd ⊢
    rw [← hadd]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    ring
  have hder : deriv F u = ∫ x, hullExponent (a' u) ℓ x * Complex.exp (hullExponent (a u) ℓ x) *
      V x ∂μ := (hF1 u hu).deriv
  simp only [hullExpectation]
  have hder' : deriv (fun z => hullIntegral μ V ℓ (a z)) u = deriv F u := rfl
  rw [hder', hder, hsum]
  have hF' : F u = hullIntegral μ V ℓ (a u) := rfl
  simp only [smul_eq_mul, hF'] at hFne ⊢
  field_simp
  ring


/-- The tilted mean of the statistic `ℓ_j`: `∫ ℓ_j e^{t·ℓ} V / ∫ e^{t·ℓ} V`. -/
def hullMean (μ : Measure Ω) (V : Ω → ℂ) (ℓ : κ → Ω → ℝ) (j : κ) (t : κ → ℂ) : ℂ :=
  hullIntegral μ (fun x => (ℓ j x : ℂ) • V x) ℓ t / hullIntegral μ V ℓ t

/-- The tilted covariance of the statistics `ℓ_j`, `ℓ_k`. -/
def hullCov (μ : Measure Ω) (V : Ω → ℂ) (ℓ : κ → Ω → ℝ) (j k : κ) (t : κ → ℂ) : ℂ :=
  hullIntegral μ (fun x => (ℓ k x : ℂ) • ((ℓ j x : ℂ) • V x)) ℓ t / hullIntegral μ V ℓ t -
    hullMean μ V ℓ j t * hullMean μ V ℓ k t

section Coordinates

variable [DecidableEq κ]

/-- Partial derivative in the coefficient `t_k`: the weight `V` is multiplied by `ℓ_k`. -/
theorem hasDerivAt_hullIntegral_coord {μ : Measure Ω} {V : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ)) (k : κ) :
    HasDerivAt (fun z => hullIntegral μ V ℓ (Function.update t k z))
      (hullIntegral μ (fun x => (ℓ k x : ℂ) • V x) ℓ t) (t k) := by
  have hu := (hasDerivAt_pi (E' := fun _ : κ => ℂ) (φ := Function.update t k)
      (φ' := Pi.single k (1 : ℂ))).mp (hasDerivAt_update t k (t k))
  have hdom : (fun j => (Function.update t k (t k) j).re) ∈ interior (hullDomain μ V ℓ) := by
    rwa [Function.update_eq_self]
  have h := hasDerivAt_hullIntegral_path hV hℓ hu hdom
  rw [Function.update_eq_self] at h
  refine h.congr_deriv ?_
  unfold hullIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have hx : hullExponent (Pi.single k (1 : ℂ)) ℓ x = (ℓ k x : ℂ) := by
    simp [hullExponent, Pi.single_apply]
  beta_reduce
  rw [hx, smul_smul, mul_comm]

/-- The partial derivative of the log-partition function in `t_k` is the tilted mean of `ℓ_k`. -/
theorem hasDerivAt_log_hullIntegral_coord {μ : Measure Ω} {V : Ω → ℂ} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ))
    (hslit : hullIntegral μ V ℓ t ∈ Complex.slitPlane) (k : κ) :
    HasDerivAt (fun z => Complex.log (hullIntegral μ V ℓ (Function.update t k z)))
      (hullMean μ V ℓ k t) (t k) := by
  have h := hasDerivAt_hullIntegral_coord hV hℓ ht k
  have hs : hullIntegral μ V ℓ (Function.update t k (t k)) ∈ Complex.slitPlane := by
    rwa [Function.update_eq_self]
  have h' := h.clog hs
  rw [Function.update_eq_self] at h'
  exact h'

/-- The partial derivative of the tilted mean of `ℓ_j` in `t_k` is the tilted covariance. -/
theorem hasDerivAt_hullMean_coord {μ : Measure Ω} {V : Ω → ℂ} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ))
    (hZ : hullIntegral μ V ℓ t ≠ 0) (j k : κ) :
    HasDerivAt (fun z => hullMean μ V ℓ j (Function.update t k z))
      (hullCov μ V ℓ j k t) (t k) := by
  have hVj : AEStronglyMeasurable (fun x => (ℓ j x : ℂ) • V x) μ :=
    (Complex.measurable_ofReal.comp (hℓ j)).aestronglyMeasurable.smul hV
  have hN := hasDerivAt_hullIntegral_coord hVj hℓ
    (interior_hullDomain_subset_smul hV hℓ j ht) k
  have hD := hasDerivAt_hullIntegral_coord hV hℓ ht k
  have hZ' : hullIntegral μ V ℓ (Function.update t k (t k)) ≠ 0 := by
    rwa [Function.update_eq_self]
  have h := hN.div hD hZ'
  simp only [Function.update_eq_self] at h
  refine h.congr_deriv ?_
  unfold hullCov hullMean
  field_simp

end Coordinates


/-- The expectation of the exponent `w·ℓ` is a combination of the tilted coordinate means. -/
theorem hullExpectation_hullExponent_eq {μ : Measure Ω} {V : Ω → ℂ} {ℓ : κ → Ω → ℝ}
    (hV : AEStronglyMeasurable V μ) (hℓ : ∀ k, Measurable (ℓ k)) {t : κ → ℂ}
    (ht : (fun k => (t k).re) ∈ interior (hullDomain μ V ℓ)) (w : κ → ℂ) :
    hullExpectation μ V ℓ t (hullExponent w ℓ) =
      (∑ k, w k * hullIntegral μ (fun x => (ℓ k x : ℂ) • V x) ℓ t) / hullIntegral μ V ℓ t := by
  have h := (hullFDeriv_apply hV hℓ ht w).symm.trans (hullFDeriv_apply_eq_sum hV hℓ ht w)
  unfold hullExpectation
  congr 1

/-! ### Radial variant: the log-partition function `G_u(χ) = log ∫ e^{χ Φ_u}` -/

section Radial

variable (μ : Measure Ω) (ℓ : κ → Ω → ℝ) (b : ℂ → κ → ℂ)

/-- `Z_u(χ) = ∫ exp(χ ∑ b_k(u) ℓ_k) dμ`; the exponent is `χ Φ_u` with `Φ_u = ∑ b_k(u) ℓ_k`. -/
def radialPartition (u χ : ℂ) : ℂ :=
  hullIntegral μ (fun _ => (1 : ℂ)) ℓ (fun k => χ * b u k)

/-- The log-partition function `G_u(χ) = log Z_u(χ)` (principal branch). -/
def radialLogPartition (u χ : ℂ) : ℂ := Complex.log (radialPartition μ ℓ b u χ)

/-- `G_u'(1) = ∫ Φ_u e^{Φ_u} / ∫ e^{Φ_u}`: the normalized expectation of `Φ_u`. -/
def radialJeffreys (u : ℂ) : ℂ :=
  hullExpectation μ (fun _ => (1 : ℂ)) ℓ (b u) (hullExponent (b u) ℓ)

variable {μ ℓ b}

/-- Joint holomorphy of the partition function in the time `u` and the radial parameter `χ`. -/
theorem differentiableOn_radialPartition (hℓ : ∀ k, Measurable (ℓ k)) {U X : Set ℂ}
    (hU : IsOpen U) (hX : IsOpen X) (hb : ∀ k, DifferentiableOn ℂ (fun u => b u k) U)
    (hdom : ∀ u ∈ U, ∀ χ ∈ X,
      (fun k => (χ * b u k).re) ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ)) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => radialPartition μ ℓ b p.1 p.2) (U ×ˢ X) := by
  refine differentiableOn_hullIntegral aestronglyMeasurable_const hℓ (hU.prod hX)
    (a := fun p k => p.2 * b p.1 k) (fun k => ?_) (fun p hp => hdom p.1 hp.1 p.2 hp.2)
  exact differentiableOn_snd.mul ((hb k).comp differentiableOn_fst (fun p hp => hp.1))

/-- Joint holomorphy of the log-partition function where the partition function lies in the
slit plane. -/
theorem differentiableOn_radialLogPartition (hℓ : ∀ k, Measurable (ℓ k)) {U X : Set ℂ}
    (hU : IsOpen U) (hX : IsOpen X) (hb : ∀ k, DifferentiableOn ℂ (fun u => b u k) U)
    (hdom : ∀ u ∈ U, ∀ χ ∈ X,
      (fun k => (χ * b u k).re) ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ))
    (hslit : ∀ u ∈ U, ∀ χ ∈ X, radialPartition μ ℓ b u χ ∈ Complex.slitPlane) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => radialLogPartition μ ℓ b p.1 p.2) (U ×ˢ X) :=
  (differentiableOn_radialPartition hℓ hU hX hb hdom).clog (fun p hp => hslit p.1 hp.1 p.2 hp.2)

/-- The radial derivative of the log-partition function is the normalized expectation of `Φ_u`
under the complex density `e^{χ Φ_u} / Z_u(χ)`; at `χ = 1` it is `radialJeffreys`. -/
theorem hasDerivAt_radialLogPartition (hℓ : ∀ k, Measurable (ℓ k)) {u χ : ℂ}
    (hdom : (fun k => (χ * b u k).re) ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ))
    (hslit : radialPartition μ ℓ b u χ ∈ Complex.slitPlane) :
    HasDerivAt (fun w => radialLogPartition μ ℓ b u w)
      (hullExpectation μ (fun _ => (1 : ℂ)) ℓ (fun k => χ * b u k) (hullExponent (b u) ℓ)) χ :=
  hasDerivAt_log_hullIntegral_path aestronglyMeasurable_const hℓ
    (a := fun w k => w * b u k) (a' := b u)
    (fun k => by simpa using (hasDerivAt_id χ).mul_const (b u k)) hdom hslit

theorem deriv_radialLogPartition_one (hℓ : ∀ k, Measurable (ℓ k)) {u : ℂ}
    (hdom : (fun k => (1 * b u k).re) ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ))
    (hslit : radialPartition μ ℓ b u 1 ∈ Complex.slitPlane) :
    deriv (fun w => radialLogPartition μ ℓ b u w) 1 = radialJeffreys μ ℓ b u := by
  have h := (hasDerivAt_radialLogPartition hℓ hdom hslit).deriv
  rw [h]
  simp only [radialJeffreys, one_mul]

/-- Cauchy's estimate for the radial derivative: if `|G_u| ≤ M` on the circle `|χ - 1| = ρ`,
then `|G_u'(1)| ≤ M / ρ`. -/
theorem norm_deriv_radialLogPartition_le (hℓ : ∀ k, Measurable (ℓ k)) {u : ℂ} {ρ R M : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R)
    (hdom : ∀ χ ∈ Metric.ball (1 : ℂ) R,
      (fun k => (χ * b u k).re) ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ))
    (hslit : ∀ χ ∈ Metric.ball (1 : ℂ) R, radialPartition μ ℓ b u χ ∈ Complex.slitPlane)
    (hM : ∀ χ ∈ Metric.sphere (1 : ℂ) ρ, ‖radialLogPartition μ ℓ b u χ‖ ≤ M) :
    ‖deriv (fun w => radialLogPartition μ ℓ b u w) 1‖ ≤ M / ρ := by
  have hd : DifferentiableOn ℂ (fun w => radialLogPartition μ ℓ b u w) (Metric.ball 1 R) :=
    fun χ hχ => (hasDerivAt_radialLogPartition hℓ (hdom χ hχ)
      (hslit χ hχ)).differentiableAt.differentiableWithinAt
  have hdcl := hd.diffContOnCl_ball (c := (1 : ℂ)) (R := ρ) (by
    intro θ hθ
    rw [Metric.mem_ball]
    have : dist θ 1 ≤ ρ := Metric.mem_closedBall.mp hθ
    linarith)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdcl hM

/-- `u ↦ G_u'(1)` is holomorphic in `u` (analyticity of the Jeffreys quantity on the ellipse). -/
theorem differentiableOn_radialJeffreys (hℓ : ∀ k, Measurable (ℓ k)) {U : Set ℂ}
    (hU : IsOpen U) (hb : ∀ k, DifferentiableOn ℂ (fun u => b u k) U)
    (hdom : ∀ u ∈ U, (fun k => (b u k).re) ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ))
    (hZ : ∀ u ∈ U, hullIntegral μ (fun _ => (1 : ℂ)) ℓ (b u) ≠ 0) :
    DifferentiableOn ℂ (radialJeffreys μ ℓ b) U := by
  have hVm : ∀ k, AEStronglyMeasurable (fun x => (ℓ k x : ℂ) • (fun _ : Ω => (1 : ℂ)) x) μ :=
    fun k => (Complex.measurable_ofReal.comp (hℓ k)).aestronglyMeasurable.smul
      aestronglyMeasurable_const
  have hN : ∀ k, DifferentiableOn ℂ (fun u => hullIntegral μ
      (fun x => (ℓ k x : ℂ) • (fun _ : Ω => (1 : ℂ)) x) ℓ (b u)) U := fun k =>
    differentiableOn_hullIntegral (hVm k) hℓ hU (a := b) hb
      (fun u hu => interior_hullDomain_subset_smul aestronglyMeasurable_const hℓ k (hdom u hu))
  have hZd := differentiableOn_hullIntegral (V := fun _ => (1 : ℂ)) aestronglyMeasurable_const
    hℓ hU (a := b) hb hdom
  have hsum : DifferentiableOn ℂ (fun u => ∑ k, b u k * hullIntegral μ
      (fun x => (ℓ k x : ℂ) • (fun _ : Ω => (1 : ℂ)) x) ℓ (b u)) U :=
    DifferentiableOn.fun_sum (fun k _ => (hb k).mul (hN k))
  have h := hsum.div hZd hZ
  refine h.congr (fun u hu => ?_)
  exact hullExpectation_hullExponent_eq aestronglyMeasurable_const hℓ (hdom u hu) (b u)

end Radial


/-! ### Sufficient conditions for the convergence domain -/

/-- A pointwise domination of weights shrinks the domain. -/
theorem hullDomain_mono {μ : Measure Ω} {V₁ V₂ : Ω → E} {ℓ : κ → Ω → ℝ}
    (hV₁ : AEStronglyMeasurable V₁ μ) (hℓ : ∀ k, Measurable (ℓ k)) (C : ℝ)
    (h : ∀ᵐ x ∂μ, ‖V₁ x‖ ≤ C * ‖V₂ x‖) :
    hullDomain μ V₂ ℓ ⊆ hullDomain μ V₁ ℓ := by
  intro r hr
  have hmeas : AEStronglyMeasurable (fun x => ‖V₁ x‖ * Real.exp (∑ k, r k * ℓ k x)) μ :=
    hV₁.norm.mul (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum _ (fun k _ => measurable_const.mul (hℓ k)))).aestronglyMeasurable
  refine (hr.const_mul |C|).mono' hmeas (h.mono (fun x hx => ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖V₁ x‖ * Real.exp (∑ k, r k * ℓ k x) ≤ (|C| * ‖V₂ x‖) * Real.exp (∑ k, r k * ℓ k x) :=
        mul_le_mul_of_nonneg_right (hx.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (norm_nonneg _))) (Real.exp_pos _).le
    _ = |C| * (‖V₂ x‖ * Real.exp (∑ k, r k * ℓ k x)) := by ring

/-- A convex-type criterion: if all `r` in the closed simplex `r_k ≥ 0`, `∑ r_k ≤ c` belong to
the domain, every strictly positive `r` with `∑ r_k < c` is an interior point. -/
theorem mem_interior_of_simplex {D : Set (κ → ℝ)} {c : ℝ}
    (hsub : ∀ r : κ → ℝ, (∀ k, 0 ≤ r k) → ∑ k, r k ≤ c → r ∈ D)
    {r : κ → ℝ} (hpos : ∀ k, 0 < r k) (hsum : ∑ k, r k < c) : r ∈ interior D := by
  have o1 : IsOpen {r : κ → ℝ | ∀ k, 0 < r k} := by
    have h := isOpen_set_pi (Set.finite_univ (α := κ)) (fun k _ => isOpen_Ioi (a := (0 : ℝ)))
    have e : {r : κ → ℝ | ∀ k, 0 < r k} = Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) := by
      ext r
      simp
    rw [e]
    exact h
  have o2 : IsOpen {r : κ → ℝ | ∑ k, r k < c} :=
    isOpen_lt (continuous_finsetSum _ (fun k _ => continuous_apply k)) continuous_const
  have hopen : IsOpen {r : κ → ℝ | (∀ k, 0 < r k) ∧ ∑ k, r k < c} := o1.inter o2
  exact interior_maximal (fun r' hr' => hsub r' (fun k => (hr'.1 k).le) hr'.2.le) hopen ⟨hpos, hsum⟩


/-! ### Pointwise densities and the bridge to T3's notation -/

/-- Pointwise (in the observation `x`) holomorphy of the normalized complex likelihood
`e^{a·ℓ(x)} / Z(a)`. -/
theorem differentiableOn_hullDensity {μ : Measure Ω} {ℓ : κ → Ω → ℝ} (hℓ : ∀ k, Measurable (ℓ k))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {U : Set P} (hU : IsOpen U)
    {a : P → κ → ℂ} (ha : ∀ k, DifferentiableOn ℂ (fun p => a p k) U)
    (hdom1 : ∀ p ∈ U, (fun k => (a p k).re) ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ))
    (hZ : ∀ p ∈ U, hullIntegral μ (fun _ => (1 : ℂ)) ℓ (a p) ≠ 0) (x : Ω) :
    DifferentiableOn ℂ (fun p => Complex.exp (hullExponent (a p) ℓ x) /
      hullIntegral μ (fun _ => (1 : ℂ)) ℓ (a p)) U := by
  have hE : DifferentiableOn ℂ (fun p => hullExponent (a p) ℓ x) U :=
    DifferentiableOn.fun_sum (fun k _ => (ha k).mul_const _)
  have h1 := differentiableOn_hullIntegral (V := fun _ => (1 : ℂ))
    aestronglyMeasurable_const hℓ hU ha hdom1
  simp only [div_eq_mul_inv]
  exact hE.cexp.mul (h1.inv hZ)

/-- T3's normalized interpolation (`∫ e^{ℓ_k} = 1`) places the closed simplex
`r_k ≥ 0`, `2 ∑ r_k ≤ 1` inside the convergence domain of the constant weight. -/
theorem mem_hullDomain_one_of_normalized {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℓ : κ → Ω → ℝ} (hℓ : ∀ k, Measurable (ℓ k)) (hnorm : ∀ k, ∫ x, Real.exp (ℓ k x) ∂μ = 1)
    {r : κ → ℝ} (hr : ∀ k, 0 ≤ r k) (hcap : 2 * ∑ k, r k ≤ 1) :
    r ∈ hullDomain μ (fun _ => (1 : ℂ)) ℓ := by
  have h := memLp_interpolationWeight_two (μ := μ) Finset.univ (fun k => (r k : ℂ)) ℓ
    (fun k _ => hℓ k) (fun k _ => hnorm k) (fun k _ => by simpa using hr k) (by simpa using hcap)
  have hi := h.integrable one_le_two
  refine (hi.norm).congr (Filter.Eventually.of_forall (fun x => ?_))
  have : interpolationWeight Finset.univ (fun k => (r k : ℂ)) ℓ x =
      Complex.exp (hullExponent (fun k => (r k : ℂ)) ℓ x) := rfl
  beta_reduce
  rw [this, norm_cexp_hullExponent]
  simp

/-- Interior version: strictly positive `r` with `2 ∑ r_k < 1` is an interior point. -/
theorem mem_interior_hullDomain_one_of_normalized {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℓ : κ → Ω → ℝ} (hℓ : ∀ k, Measurable (ℓ k)) (hnorm : ∀ k, ∫ x, Real.exp (ℓ k x) ∂μ = 1)
    {r : κ → ℝ} (hpos : ∀ k, 0 < r k) (hcap : 2 * ∑ k, r k < 1) :
    r ∈ interior (hullDomain μ (fun _ => (1 : ℂ)) ℓ) :=
  mem_interior_of_simplex (c := 1 / 2)
    (fun r' hr' hs => mem_hullDomain_one_of_normalized hℓ hnorm hr' (by linarith)) hpos
    (by linarith)

section Subtype

variable {ι : Type*}

/-- T3's `interpolationExponent` for a finite set `s` is the hull exponent on the subtype. -/
theorem hullExponent_subtype (s : Finset ι) (σ : ι → ℂ) (θ : ℂ) (ℓ : ι → Ω → ℝ) (x : Ω) :
    hullExponent (κ := ↥s) (fun i => θ * σ i) (fun i => ℓ i) x =
      θ * interpolationExponent s σ ℓ x := by
  unfold hullExponent interpolationExponent
  rw [Finset.mul_sum, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- T3's radial exponential integral is the hull integral of the constant weight. -/
theorem hullIntegral_subtype (μ : Measure Ω) (s : Finset ι) (σ : ι → ℂ) (θ : ℂ)
    (ℓ : ι → Ω → ℝ) :
    hullIntegral μ (fun _ => (1 : ℂ)) (fun i : ↥s => ℓ i) (fun i => θ * σ i) =
      exponentialIntegral μ (interpolationExponent s σ ℓ) θ := by
  unfold hullIntegral exponentialIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only [smul_eq_mul, mul_one]
  rw [hullExponent_subtype]

/-- T3's sector disk, with strictly positive real parts `σ_i`, puts the real parts of `θ σ_i`
in the interior of the convergence domain of the constant weight. -/
theorem mem_interior_hullDomain_of_sector_disk {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {θ : ℂ} {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hpos : ∀ i ∈ s, 0 < (σ i).re) (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀) (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    (fun i : ↥s => (θ * σ i).re) ∈
      interior (hullDomain μ (fun _ => (1 : ℂ)) (fun i : ↥s => ℓ i)) := by
  refine mem_interior_hullDomain_one_of_normalized (κ := ↥s) (ℓ := fun i => ℓ i)
    (fun i => hmeas i i.2) (fun i => hnorm i i.2) (fun i => ?_) ?_
  · have h := re_mul_ge_three_quarters hK hσ₀ (hpos i i.2).le (him i i.2) hθ
    have := hpos i i.2
    linarith
  · have h := sum_re_mul_le_enlarged_cap s σ hK hσ₀ hcap (fun i hi => (hpos i hi).le) him hmass hθ
    have h2 := interpolationSectorCap_lt_half hcap
    rw [Finset.sum_coe_sort s (fun i => (θ * σ i).re)]
    linarith

end Subtype


/-- Sanity check against T3: the radial holomorphy of the interpolation integral on the sector
disk (for strictly positive real parts) is an instance of `differentiableOn_hullIntegral`. -/
theorem differentiableOn_exponentialIntegral_of_sector_pos {ι : Type*} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ)
    (hmeas : ∀ i ∈ s, Measurable (ℓ i)) (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hpos : ∀ i ∈ s, 0 < (σ i).re) (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀) :
    DifferentiableOn ℂ (exponentialIntegral μ (interpolationExponent s σ ℓ))
      (Metric.ball 1 (interpolationSectorRadius K σ₀ / 2)) := by
  have hR := interpolationSectorRadius_pos hK hcap
  have h := differentiableOn_hullIntegral (μ := μ) (V := fun _ => (1 : ℂ))
    (ℓ := fun i : ↥s => ℓ i) aestronglyMeasurable_const (fun i => hmeas i i.2)
    (Metric.isOpen_ball (x := (1 : ℂ)) (ε := interpolationSectorRadius K σ₀ / 2))
    (a := fun θ i => θ * σ i) (fun i => differentiableOn_id.mul_const _)
    (fun θ hθ => mem_interior_hullDomain_of_sector_disk s σ ℓ hmeas hnorm hK hσ₀ hcap hpos him
      hmass (by rw [Metric.mem_ball, dist_eq_norm] at hθ; linarith))
  exact h.congr (fun θ _ => (hullIntegral_subtype μ s σ θ ℓ).symm)

end Hull
end SqrtDiffusion.Posterior
