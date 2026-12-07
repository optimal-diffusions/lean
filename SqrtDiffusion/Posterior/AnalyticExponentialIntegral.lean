import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Four-vertex domination for complex exponential integrals

Actual complex derivatives under the integral are derived from four integrable
neighboring exponential weights. No coordinate partial of a posterior family
is asserted. The coefficient geometry placing the four vertices in a valid
domain is a separate obligation.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators Topology

namespace SqrtDiffusion.Posterior

/-- The two real signs, indexed without exceptional cases. -/
def rectangleSign (ε : Bool) : ℝ := if ε then 1 else -1

/-- A corner of the rectangle centered at `θ₀`, with side half-length `2r`. -/
def exponentialRectangleVertex (θ₀ : ℂ) (r : ℝ) (ε δ : Bool) : ℂ :=
  θ₀ + (2 * r : ℂ) * ((rectangleSign ε : ℂ) + Complex.I * (rectangleSign δ : ℂ))

/-- Sum of the four positive exponential norms at the rectangle vertices. -/
def exponentialRectangleSum (θ₀ : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  ∑ ε : Bool, ∑ δ : Bool, ‖Complex.exp (exponentialRectangleVertex θ₀ r ε δ * z)‖

/-- The integrable derivative majorant obtained by spending the rectangle margin. -/
def exponentialRectangleMajorant (θ₀ : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  r⁻¹ * exponentialRectangleSum θ₀ r z

/-- One vertex realizes the absolute real/imaginary direction of the exponent. -/
theorem exponential_rectangle_vertex_max (θ₀ z : ℂ) (r : ℝ) :
    ∃ ε δ : Bool, (exponentialRectangleVertex θ₀ r ε δ * z).re =
      (θ₀ * z).re + 2 * r * (|z.re| + |z.im|) := by
  let ε : Bool := decide (0 ≤ z.re)
  let δ : Bool := decide (z.im ≤ 0)
  have hε : rectangleSign ε * z.re = |z.re| := by
    by_cases h : 0 ≤ z.re
    · simp [rectangleSign, ε, h, abs_of_nonneg h]
    · simp [rectangleSign, ε, h, abs_of_neg (lt_of_not_ge h)]
  have hδ : rectangleSign δ * z.im = -|z.im| := by
    by_cases h : z.im ≤ 0
    · simp [rectangleSign, δ, h, abs_of_nonpos h]
    · simp [rectangleSign, δ, h, abs_of_pos (lt_of_not_ge h)]
  refine ⟨ε, δ, ?_⟩
  have heq : (exponentialRectangleVertex θ₀ r ε δ * z).re =
      (θ₀ * z).re + 2 * r * (rectangleSign ε * z.re - rectangleSign δ * z.im) := by
    simp only [exponentialRectangleVertex, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
    ring
  rw [heq, hε, hδ]
  ring

/-- A single positive vertex norm is at most the sum of all four. -/
theorem exponential_rectangle_vertex_le_sum (θ₀ z : ℂ) (r : ℝ) (ε δ : Bool) :
    ‖Complex.exp (exponentialRectangleVertex θ₀ r ε δ * z)‖ ≤
      exponentialRectangleSum θ₀ r z := by
  unfold exponentialRectangleSum
  exact (Finset.single_le_sum
    (f := fun δ' : Bool => ‖Complex.exp (exponentialRectangleVertex θ₀ r ε δ' * z)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ δ)).trans
    (Finset.single_le_sum
      (f := fun ε' : Bool => ∑ δ' : Bool,
        ‖Complex.exp (exponentialRectangleVertex θ₀ r ε' δ' * z)‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (Finset.mem_univ ε))

/-- The real exponent can increase by at most the scalar radius times the signal norm. -/
theorem re_mul_le_center_add {θ θ₀ z : ℂ} {r : ℝ} (hθ : ‖θ - θ₀‖ ≤ r) :
    (θ * z).re ≤ (θ₀ * z).re + r * ‖z‖ := by
  have hdiff : ((θ - θ₀) * z).re ≤ r * ‖z‖ := by
    calc
      _ ≤ |((θ - θ₀) * z).re| := le_abs_self _
      _ ≤ ‖(θ - θ₀) * z‖ := Complex.abs_re_le_norm _
      _ = ‖θ - θ₀‖ * ‖z‖ := norm_mul _ _
      _ ≤ r * ‖z‖ := mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
  have heq : θ * z = θ₀ * z + (θ - θ₀) * z := by ring
  rw [heq, Complex.add_re]
  linarith

/-- The same four weights dominate the likelihood throughout the closed disk. -/
theorem norm_cexp_mul_le_rectangle_sum {θ θ₀ z : ℂ} {r : ℝ} (hr : 0 < r)
    (hθ : ‖θ - θ₀‖ ≤ r) :
    ‖Complex.exp (θ * z)‖ ≤ exponentialRectangleSum θ₀ r z := by
  obtain ⟨ε, δ, hv⟩ := exponential_rectangle_vertex_max θ₀ z r
  have hphase := re_mul_le_center_add (z := z) hθ
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  have hphase' : (θ * z).re ≤ (exponentialRectangleVertex θ₀ r ε δ * z).re := by
    rw [hv]
    nlinarith [norm_nonneg z]
  rw [Complex.norm_exp]
  exact (Real.exp_le_exp.mpr hphase').trans (by
    rw [← Complex.norm_exp]
    exact exponential_rectangle_vertex_le_sum θ₀ z r ε δ)

/-- The four-vertex derivative bound, valid for arbitrary complex signals. -/
theorem norm_cexp_derivative_le_rectangle_majorant {θ θ₀ z : ℂ} {r : ℝ} (hr : 0 < r)
    (hθ : ‖θ - θ₀‖ ≤ r) :
    ‖z * Complex.exp (θ * z)‖ ≤ exponentialRectangleMajorant θ₀ r z := by
  obtain ⟨ε, δ, hv⟩ := exponential_rectangle_vertex_max θ₀ z r
  have hphase := re_mul_le_center_add (z := z) hθ
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  have hphase' : (θ₀ * z).re + 2 * r * ‖z‖ ≤
      (exponentialRectangleVertex θ₀ r ε δ * z).re := by
    rw [hv]
    nlinarith
  rw [norm_mul, Complex.norm_exp]
  unfold exponentialRectangleMajorant
  calc
    ‖z‖ * Real.exp ((θ * z).re) ≤
        (r⁻¹ * Real.exp (r * ‖z‖)) * Real.exp ((θ₀ * z).re + r * ‖z‖) :=
      mul_le_mul (Real.le_inv_mul_exp ‖z‖ hr) (Real.exp_le_exp.mpr hphase)
        (Real.exp_nonneg _) (by positivity)
    _ = r⁻¹ * Real.exp ((θ₀ * z).re + 2 * r * ‖z‖) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ r⁻¹ * Real.exp ((exponentialRectangleVertex θ₀ r ε δ * z).re) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphase') (inv_nonneg.mpr hr.le)
    _ ≤ r⁻¹ * exponentialRectangleSum θ₀ r z := by
      rw [← Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (exponential_rectangle_vertex_le_sum θ₀ z r ε δ)
        (inv_nonneg.mpr hr.le)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → ℂ}

/-- The actual complex exponential integral. -/
def exponentialIntegral (μ : Measure Ω) (S : Ω → ℂ) (θ : ℂ) : ℂ :=
  ∫ x, Complex.exp (θ * S x) ∂μ

/-- Integrability of the four vertex weights supplies integrability of their positive sum. -/
theorem integrable_exponentialRectangleSum {θ₀ : ℂ} {r : ℝ}
    (hv : ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex θ₀ r ε δ * S x)) μ) :
    Integrable (fun x => exponentialRectangleSum θ₀ r (S x)) μ := by
  unfold exponentialRectangleSum
  exact integrable_finsetSum _ (fun ε _ => integrable_finsetSum _ (fun δ _ => (hv ε δ).norm))

theorem integrable_exponentialRectangleMajorant {θ₀ : ℂ} {r : ℝ}
    (hv : ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex θ₀ r ε δ * S x)) μ) :
    Integrable (fun x => exponentialRectangleMajorant θ₀ r (S x)) μ :=
  (integrable_exponentialRectangleSum hv).const_mul r⁻¹

/-- A weight inside the disk is actually integrable, rather than a zero-default integral. -/
theorem integrable_cexp_mul_of_rectangle (hS : Measurable S) {θ θ₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hθ : ‖θ - θ₀‖ ≤ r)
    (hv : ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex θ₀ r ε δ * S x)) μ) :
    Integrable (fun x => Complex.exp (θ * S x)) μ := by
  apply (integrable_exponentialRectangleSum hv).mono'
    (Complex.continuous_exp.measurable.comp (measurable_const.mul hS)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => norm_cexp_mul_le_rectangle_sum hr hθ)

/-- Four integrable vertex weights give an actual complex derivative everywhere inside the disk. -/
theorem hasDerivAt_exponentialIntegral_of_rectangle (hS : Measurable S)
    {θ θ₀ : ℂ} {r : ℝ} (hr : 0 < r) (hθ : ‖θ - θ₀‖ < r)
    (hv : ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex θ₀ r ε δ * S x)) μ) :
    Integrable (fun x => S x * Complex.exp (θ * S x)) μ ∧
      HasDerivAt (exponentialIntegral μ S)
        (∫ x, S x * Complex.exp (θ * S x) ∂μ) θ := by
  have hθball : θ ∈ Metric.ball θ₀ r := by simpa only [Metric.mem_ball, dist_eq_norm] using hθ
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a x => Complex.exp (a * S x)) (F' := fun a x => S x * Complex.exp (a * S x))
    (x₀ := θ)
    (s := Metric.ball θ₀ r) (bound := fun x => exponentialRectangleMajorant θ₀ r (S x))
    (Metric.isOpen_ball.mem_nhds hθball)
    (Filter.Eventually.of_forall (fun a =>
      (Complex.continuous_exp.measurable.comp (measurable_const.mul hS)).aestronglyMeasurable))
    (integrable_cexp_mul_of_rectangle hS hr hθ.le hv)
    (hS.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul hS))).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x a ha =>
      norm_cexp_derivative_le_rectangle_majorant hr
        (by
          have hnorm : ‖a - θ₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using ha
          exact hnorm.le)))
    (integrable_exponentialRectangleMajorant hv)
  exact Filter.Eventually.of_forall (fun x a ha => by
    have h := (Complex.hasDerivAt_exp (a * S x)).comp a ((hasDerivAt_id a).mul_const (S x))
    have h' := h
    simp only [Function.comp_def, id_eq, one_mul] at h'
    (convert h' using 1; try rfl)
    ring)

section Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The four majorants for a fixed vector observable, with genuine weighted premises. -/
def weightedExponentialRectangleSum (θ₀ : ℂ) (r : ℝ) (z : ℂ) (v : E) : ℝ :=
  ∑ ε : Bool, ∑ δ : Bool, ‖Complex.exp (exponentialRectangleVertex θ₀ r ε δ * z) • v‖

/-- The weighted rectangle sum is exactly the scalar sum times the vector norm. -/
theorem weightedExponentialRectangleSum_eq (θ₀ : ℂ) (r : ℝ) (z : ℂ) (v : E) :
    weightedExponentialRectangleSum θ₀ r z v = exponentialRectangleSum θ₀ r z * ‖v‖ := by
  simp only [weightedExponentialRectangleSum, exponentialRectangleSum, norm_smul,
    Finset.sum_mul]

/-- Pointwise likelihood domination after including the observable's norm. -/
theorem norm_cexp_smul_le_weighted_rectangle_sum {θ θ₀ z : ℂ} {r : ℝ} (hr : 0 < r)
    (hθ : ‖θ - θ₀‖ ≤ r) (v : E) :
    ‖Complex.exp (θ * z) • v‖ ≤ weightedExponentialRectangleSum θ₀ r z v := by
  rw [norm_smul, weightedExponentialRectangleSum_eq]
  exact mul_le_mul_of_nonneg_right (norm_cexp_mul_le_rectangle_sum hr hθ) (norm_nonneg _)

/-- Pointwise derivative domination using the four weighted vertex norms. -/
theorem norm_cexp_derivative_smul_le_weighted_rectangle_sum
    {θ θ₀ z : ℂ} {r : ℝ} (hr : 0 < r) (hθ : ‖θ - θ₀‖ ≤ r) (v : E) :
    ‖(z * Complex.exp (θ * z)) • v‖ ≤ r⁻¹ * weightedExponentialRectangleSum θ₀ r z v := by
  rw [norm_smul, weightedExponentialRectangleSum_eq]
  have h := mul_le_mul_of_nonneg_right
    (norm_cexp_derivative_le_rectangle_majorant (z := z) hr hθ) (norm_nonneg v)
  simpa only [exponentialRectangleMajorant, mul_assoc] using h

variable {V : Ω → E}

/-- Actual weighted-vector exponential integral. -/
def weightedExponentialIntegral [NormedSpace ℝ E]
    (μ : Measure Ω) (S : Ω → ℂ) (V : Ω → E) (θ : ℂ) : E :=
  ∫ x, Complex.exp (θ * S x) • V x ∂μ

/-- Weighted vertex integrability supplies an integrable weighted norm sum. -/
theorem integrable_weightedExponentialRectangleSum {θ₀ : ℂ} {r : ℝ}
    (hv : ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex θ₀ r ε δ * S x) • V x) μ) :
    Integrable (fun x => weightedExponentialRectangleSum θ₀ r (S x) (V x)) μ := by
  unfold weightedExponentialRectangleSum
  exact integrable_finsetSum _ (fun ε _ => integrable_finsetSum _ (fun δ _ => (hv ε δ).norm))

/-- Actual weighted-vector integrability throughout the disk. -/
theorem integrable_cexp_smul_of_rectangle (hS : Measurable S)
    (hV : AEStronglyMeasurable V μ) {θ θ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hθ : ‖θ - θ₀‖ ≤ r)
    (hv : ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex θ₀ r ε δ * S x) • V x) μ) :
    Integrable (fun x => Complex.exp (θ * S x) • V x) μ := by
  have hmeas : AEStronglyMeasurable (fun x => Complex.exp (θ * S x) • V x) μ :=
    (Complex.continuous_exp.measurable.comp (measurable_const.mul hS)).aestronglyMeasurable.smul hV
  apply (integrable_weightedExponentialRectangleSum hv).mono' hmeas
  exact Filter.Eventually.of_forall (fun x => norm_cexp_smul_le_weighted_rectangle_sum hr hθ (V x))

/-- Weighted derivative under the integral for a complete complex vector target.

The four weighted integrability premises are explicit; unweighted integrability
does not imply them. Completeness rules out a vacuous zero-default vector integral.
-/
theorem hasDerivAt_weightedExponentialIntegral_of_rectangle
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    (hS : Measurable S) (hV : AEStronglyMeasurable V μ)
    {θ θ₀ : ℂ} {r : ℝ} (hr : 0 < r) (hθ : ‖θ - θ₀‖ < r)
    (hv : ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex θ₀ r ε δ * S x) • V x) μ) :
    Integrable (fun x => (S x * Complex.exp (θ * S x)) • V x) μ ∧
      HasDerivAt (weightedExponentialIntegral μ S V)
        (∫ x, (S x * Complex.exp (θ * S x)) • V x ∂μ) θ := by
  have hθball : θ ∈ Metric.ball θ₀ r := by simpa only [Metric.mem_ball, dist_eq_norm] using hθ
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a x => Complex.exp (a * S x) • V x)
    (F' := fun a x => (S x * Complex.exp (a * S x)) • V x) (x₀ := θ)
    (s := Metric.ball θ₀ r)
    (bound := fun x => r⁻¹ * weightedExponentialRectangleSum θ₀ r (S x) (V x))
    (Metric.isOpen_ball.mem_nhds hθball)
    (Filter.Eventually.of_forall (fun a =>
      (Complex.continuous_exp.measurable.comp (measurable_const.mul hS)).aestronglyMeasurable.smul hV))
    (integrable_cexp_smul_of_rectangle hS hV hr hθ.le hv)
    ((hS.mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul hS))).aestronglyMeasurable.smul hV)
    (Filter.Eventually.of_forall (fun x a ha =>
      norm_cexp_derivative_smul_le_weighted_rectangle_sum hr
        (by
          have hnorm : ‖a - θ₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using ha
          exact hnorm.le) (V x)))
    ((integrable_weightedExponentialRectangleSum hv).const_mul r⁻¹)
  exact Filter.Eventually.of_forall (fun x a ha => by
    have h := ((Complex.hasDerivAt_exp (a * S x)).comp a
      ((hasDerivAt_id a).mul_const (S x))).smul_const (V x)
    simpa [mul_comm] using h)

end Weighted

/-- The four integrable weights give complex differentiability on the entire open disk. -/
theorem differentiableOn_exponentialIntegral_of_rectangle (hS : Measurable S)
    {θ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hv : ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex θ₀ r ε δ * S x)) μ) :
    DifferentiableOn ℂ (exponentialIntegral μ S) (Metric.ball θ₀ r) := by
  intro θ hθ
  have hnorm : ‖θ - θ₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hθ
  exact (hasDerivAt_exponentialIntegral_of_rectangle hS hr hnorm hv).2.differentiableAt.differentiableWithinAt

/-- Complex differentiability of the vector-valued weighted integral on the open disk. -/
theorem differentiableOn_weightedExponentialIntegral_of_rectangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {V : Ω → E}
    (hS : Measurable S) (hV : AEStronglyMeasurable V μ) {θ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hv : ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex θ₀ r ε δ * S x) • V x) μ) :
    DifferentiableOn ℂ (weightedExponentialIntegral μ S V) (Metric.ball θ₀ r) := by
  intro θ hθ
  have hnorm : ‖θ - θ₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hθ
  exact (hasDerivAt_weightedExponentialIntegral_of_rectangle hS hV hr hnorm hv).2.differentiableAt.differentiableWithinAt

end SqrtDiffusion.Posterior
