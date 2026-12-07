import SqrtDiffusion.Posterior.ComplexSecondMoment
import SqrtDiffusion.Posterior.GaussianParityBounds

/-!
# Positive weighted second moments

Replica comparison retains the nonnegative squared inner-product kernel.
Signed off-diagonal matrix entries are never compared coordinatewise.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ComplexConjugate

namespace SqrtDiffusion.Posterior

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

omit [Fintype ι] in
/-- Genuine integrability passes from a larger positive weight to a smaller one. -/
theorem integrable_weighted_coordinate_product_of_le (r s : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hr : Measurable r)
    (hU : ∀ i, Measurable (fun x => U x i))
    (hle : ∀ᵐ x ∂μ, 0 ≤ r x ∧ r x ≤ s x)
    (hs : ∀ i j, Integrable (fun x => s x * (U x i * U x j)) μ) (i j : ι) :
    Integrable (fun x => r x * (U x i * U x j)) μ := by
  apply (hs i j).norm.mono' (hr.mul ((hU i).mul (hU j))).aestronglyMeasurable
  filter_upwards [hle] with x hx
  change ‖r x * (U x i * U x j)‖ ≤ ‖s x * (U x i * U x j)‖
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1,
    abs_of_nonneg (hx.1.trans hx.2)]
  exact mul_le_mul_of_nonneg_right hx.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Positive weight order gives Frobenius-square order through the replica kernel. -/
theorem frobeniusSq_realWeightedSecondMoment_mono (r s : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι)
    (hr : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ)
    (hs : ∀ i j, Integrable (fun x => s x * (U x i * U x j)) μ)
    (hle : ∀ᵐ x ∂μ, 0 ≤ r x ∧ r x ≤ s x) :
    frobeniusSq (realWeightedSecondMoment μ r U) ≤
      frobeniusSq (realWeightedSecondMoment μ s U) := by
  rw [← integral_real_weighted_inner_sq r U hr, ← integral_real_weighted_inner_sq s U hs]
  apply integral_mono_ae (integrable_integral_real_weighted_inner_sq r U hr)
    (integrable_integral_real_weighted_inner_sq s U hs)
  filter_upwards [hle] with x hx
  apply integral_mono_ae (integrable_real_weighted_inner_sq_right r U hr x)
    (integrable_real_weighted_inner_sq_right s U hs x)
  filter_upwards [hle] with y hy
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)) (sq_nonneg _)

/-- Dimension-free positive-moment norm monotonicity with actual integrability. -/
theorem sqrt_frobeniusSq_realWeightedSecondMoment_mono (r s : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι)
    (hr : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ)
    (hs : ∀ i j, Integrable (fun x => s x * (U x i * U x j)) μ)
    (hle : ∀ᵐ x ∂μ, 0 ≤ r x ∧ r x ≤ s x) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) ≤
      Real.sqrt (frobeniusSq (realWeightedSecondMoment μ s U)) :=
  Real.sqrt_le_sqrt (frobeniusSq_realWeightedSecondMoment_mono r s U hr hs hle)

/-- Only the larger weight's coordinate products need be assumed integrable. -/
theorem sqrt_frobeniusSq_realWeightedSecondMoment_mono_of_le (r s : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hr : Measurable r)
    (hU : ∀ i, Measurable (fun x => U x i))
    (hs : ∀ i j, Integrable (fun x => s x * (U x i * U x j)) μ)
    (hle : ∀ᵐ x ∂μ, 0 ≤ r x ∧ r x ≤ s x) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) ≤
      Real.sqrt (frobeniusSq (realWeightedSecondMoment μ s U)) :=
  sqrt_frobeniusSq_realWeightedSecondMoment_mono r s U
    (integrable_weighted_coordinate_product_of_le r s U hr hU hle hs) hs hle

omit [MeasurableSpace Ω] in
/-- Matrix addition obeys the triangle inequality in the exact entry Euclidean norm. -/
theorem complexFrobeniusNorm_add_le (M N : ι → ι → ℂ) :
    complexFrobeniusNorm (fun i j => M i j + N i j) ≤
      complexFrobeniusNorm M + complexFrobeniusNorm N := by
  have heq : complexMatrixEuclidean (fun i j => M i j + N i j) =
      complexMatrixEuclidean M + complexMatrixEuclidean N := by ext p; rfl
  simp_rw [complexFrobeniusNorm_eq_euclideanNorm]
  rw [heq]
  exact norm_add_le _ _

omit [MeasurableSpace Ω] in
theorem complexFrobeniusNorm_zero : complexFrobeniusNorm (fun _ _ : ι => 0) = 0 := by
  simp [complexFrobeniusNorm, complexFrobeniusSq]

omit [MeasurableSpace Ω] in
/-- Exact scalar homogeneity, without a dimension factor. -/
theorem complexFrobeniusNorm_const_mul (c : ℂ) (M : ι → ι → ℂ) :
    complexFrobeniusNorm (fun i j => c * M i j) = ‖c‖ * complexFrobeniusNorm M := by
  have heq : complexMatrixEuclidean (fun i j => c * M i j) = c • complexMatrixEuclidean M := by
    ext p
    rfl
  simp_rw [complexFrobeniusNorm_eq_euclideanNorm]
  rw [heq, norm_smul]

omit [MeasurableSpace Ω] in
theorem complexFrobeniusNorm_finsetSum_le {κ : Type*} (t : Finset κ) (M : κ → ι → ι → ℂ) :
    complexFrobeniusNorm (fun i j => ∑ k ∈ t, M k i j) ≤
      ∑ k ∈ t, complexFrobeniusNorm (M k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [complexFrobeniusNorm_zero]
  | @insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (complexFrobeniusNorm_add_le (M k) (fun i j => ∑ l ∈ t, M l i j)).trans
      (add_le_add le_rfl ih)

omit [MeasurableSpace Ω] in
/-- The real Frobenius norm is exactly its complex entry embedding's norm. -/
theorem sqrt_frobeniusSq_eq_complexFrobeniusNorm (M : ι → ι → ℝ) :
    Real.sqrt (frobeniusSq M) = complexFrobeniusNorm (fun i j => (M i j : ℂ)) := by
  rw [complexFrobeniusNorm, complexFrobeniusSq_ofReal]

omit [MeasurableSpace Ω] in
theorem sqrt_frobeniusSq_add_le (M N : ι → ι → ℝ) :
    Real.sqrt (frobeniusSq (fun i j => M i j + N i j)) ≤
      Real.sqrt (frobeniusSq M) + Real.sqrt (frobeniusSq N) := by
  simp_rw [sqrt_frobeniusSq_eq_complexFrobeniusNorm]
  simp only [Complex.ofReal_add]
  exact complexFrobeniusNorm_add_le _ _

omit [MeasurableSpace Ω] in
theorem sqrt_frobeniusSq_const_mul (c : ℝ) (M : ι → ι → ℝ) :
    Real.sqrt (frobeniusSq (fun i j => c * M i j)) =
      |c| * Real.sqrt (frobeniusSq M) := by
  simp_rw [sqrt_frobeniusSq_eq_complexFrobeniusNorm]
  simp only [Complex.ofReal_mul]
  rw [complexFrobeniusNorm_const_mul, Complex.norm_real, Real.norm_eq_abs]

omit [MeasurableSpace Ω] in
theorem sqrt_frobeniusSq_finsetSum_le {κ : Type*} (t : Finset κ) (M : κ → ι → ι → ℝ) :
    Real.sqrt (frobeniusSq (fun i j => ∑ k ∈ t, M k i j)) ≤
      ∑ k ∈ t, Real.sqrt (frobeniusSq (M k)) := by
  simp_rw [sqrt_frobeniusSq_eq_complexFrobeniusNorm, Complex.ofReal_sum]
  exact complexFrobeniusNorm_finsetSum_le _ _

omit [Fintype ι] in
/-- The weighted coordinate products of a finite mixture are actually integrable. -/
theorem integrable_mixture_coordinate_product {κ : Type*} (t : Finset κ)
    (α : κ → ℝ) (ψ : κ → Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hψ : ∀ k ∈ t, ∀ i j, Integrable (fun x => ψ k x * (U x i * U x j)) μ) (i j : ι) :
    Integrable (fun x => (∑ k ∈ t, α k * ψ k x) * (U x i * U x j)) μ := by
  have h := integrable_finsetSum t (fun k hk => (hψ k hk i j).const_mul (α k))
  simpa only [Finset.sum_mul, mul_assoc] using h

omit [Fintype ι] in
/-- Exact matrix identity for a finite mixture, with genuine integral linearity. -/
theorem realWeightedSecondMoment_mixture {κ : Type*} (t : Finset κ)
    (α : κ → ℝ) (ψ : κ → Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hψ : ∀ k ∈ t, ∀ i j, Integrable (fun x => ψ k x * (U x i * U x j)) μ) :
    realWeightedSecondMoment μ (fun x => ∑ k ∈ t, α k * ψ k x) U =
      fun i j => ∑ k ∈ t, α k * realWeightedSecondMoment μ (ψ k) U i j := by
  ext i j
  unfold realWeightedSecondMoment
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum t (fun k hk => (hψ k hk i j).const_mul (α k))]
  simp only [integral_const_mul]

/-- A positive finite mixture inherits the weighted sum of Frobenius bounds. -/
theorem sqrt_frobeniusSq_realWeightedSecondMoment_mixture_le {κ : Type*} (t : Finset κ)
    (α : κ → ℝ) (ψ : κ → Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hα : ∀ k ∈ t, 0 ≤ α k)
    (hψ : ∀ k ∈ t, ∀ i j, Integrable (fun x => ψ k x * (U x i * U x j)) μ) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ∑ k ∈ t, α k * ψ k x) U)) ≤
      ∑ k ∈ t, α k * Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (ψ k) U)) := by
  rw [realWeightedSecondMoment_mixture t α ψ U hψ]
  apply (sqrt_frobeniusSq_finsetSum_le t
    (fun k i j => α k * realWeightedSecondMoment μ (ψ k) U i j)).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [sqrt_frobeniusSq_const_mul, abs_of_nonneg (hα k hk)]

omit [Fintype ι] in
/-- Weighted Cauchy--Schwarz proved directly from nonnegative quadratic integrals. -/
theorem sq_integral_weighted_le (r f : Ω → ℝ) (hr : Integrable r μ)
    (hfirst : Integrable (fun x => r x * f x) μ)
    (hsecond : Integrable (fun x => r x * f x ^ 2) μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ r x) :
    (∫ x, r x * f x ∂μ) ^ 2 ≤ (∫ x, r x ∂μ) * (∫ x, r x * f x ^ 2 ∂μ) := by
  let m := ∫ x, r x ∂μ
  let b := ∫ x, r x * f x ∂μ
  let c := ∫ x, r x * f x ^ 2 ∂μ
  have hm : 0 ≤ m := integral_nonneg_of_ae hnonneg
  have hquad (a : ℝ) : 0 ≤ c - 2 * a * b + a ^ 2 * m := by
    have hpoint : 0 ≤ ∫ x, r x * (f x - a) ^ 2 ∂μ :=
      integral_nonneg_of_ae (by filter_upwards [hnonneg] with x hx; positivity)
    have heq (x : Ω) : r x * (f x - a) ^ 2 =
        r x * f x ^ 2 - (2 * a) * (r x * f x) + a ^ 2 * r x := by ring
    simp_rw [heq] at hpoint
    rw [integral_add (f := fun x => r x * f x ^ 2 - (2 * a) * (r x * f x))
      (g := fun x => a ^ 2 * r x) (hsecond.sub (hfirst.const_mul _)) (hr.const_mul _),
      integral_sub (f := fun x => r x * f x ^ 2) (g := fun x => (2 * a) * (r x * f x))
        hsecond (hfirst.const_mul _), integral_const_mul, integral_const_mul] at hpoint
    exact hpoint
  change b ^ 2 ≤ m * c
  by_cases hmzero : m = 0
  · by_cases hbzero : b = 0
    · simp [hmzero, hbzero]
    · have h := hquad ((c + 1) / (2 * b))
      have heq : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp
      rw [hmzero, mul_zero, heq] at h
      linarith
  · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hmzero)
    have h := hquad (b / m)
    have heq : c - 2 * (b / m) * b + (b / m) ^ 2 * m = (m * c - b ^ 2) / m := by
      (field_simp; ring)
    rw [heq] at h
    have hnum := (le_div_iff₀ hmpos).mp h
    linarith

omit [MeasurableSpace Ω] in
/-- Weighted projection square expands into the signed coordinate products exactly. -/
theorem weighted_projection_sq_expansion (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ ι) (x : Ω) :
    r x * ⟪β, U x⟫ ^ 2 = ∑ i, ∑ j, (β i * β j) * (r x * (U x i * U x j)) := by
  rw [inner_sq_eq_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integrable_weighted_projection_sq (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ ι)
    (hsecond : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) :
    Integrable (fun x => r x * ⟪β, U x⟫ ^ 2) μ := by
  simp_rw [weighted_projection_sq_expansion]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (hsecond i j).const_mul _))

theorem integral_weighted_projection_sq (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ ι)
    (hsecond : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) :
    (∫ x, r x * ⟪β, U x⟫ ^ 2 ∂μ) =
      ∑ i, ∑ j, (β i * β j) * realWeightedSecondMoment μ r U i j := by
  simp_rw [weighted_projection_sq_expansion]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul, realWeightedSecondMoment]
    · intro j _
      exact (hsecond i j).const_mul _
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (hsecond i j).const_mul _)

/-- Dimension-free projection control by the positive weighted Frobenius moment. -/
theorem integral_weighted_projection_sq_le (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ ι)
    (hsecond : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) :
    (∫ x, r x * ⟪β, U x⟫ ^ 2 ∂μ) ≤
      Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) * ‖β‖ ^ 2 := by
  have hp := matrix_pairing_sq_le_frobeniusSq_mul (fun i j => β i * β j)
    (realWeightedSecondMoment μ r U)
  rw [frobeniusSq_real_rank_one, ← integral_weighted_projection_sq r U β hsecond] at hp
  have hF : 0 ≤ frobeniusSq (realWeightedSecondMoment μ r U) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hs := Real.sq_sqrt hF
  have hrhs : 0 ≤ Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) * ‖β‖ ^ 2 := by positivity
  have hp' : (∫ x, r x * ⟪β, U x⟫ ^ 2 ∂μ) ^ 2 ≤
      (Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) * ‖β‖ ^ 2) ^ 2 := by
    calc
      _ ≤ _ := hp
      _ = _ := by rw [mul_pow, hs]; ring
  exact le_of_sq_le_sq hp' hrhs

omit [Fintype ι] in
/-- Positive second moments and finite mass imply genuine weighted first-moment integrability. -/
theorem integrable_weighted_first_of_second (r f : Ω → ℝ)
    (hrmeas : Measurable r) (hfmeas : Measurable f)
    (hr : Integrable r μ) (hsecond : Integrable (fun x => r x * f x ^ 2) μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ r x) :
    Integrable (fun x => r x * f x) μ := by
  apply (hr.add hsecond).mono' (hrmeas.mul hfmeas).aestronglyMeasurable
  filter_upwards [hnonneg] with x hx
  change ‖r x * f x‖ ≤ r x + r x * f x ^ 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
  have hscalar : |f x| ≤ 1 + f x ^ 2 := by
    nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x), abs_nonneg (f x)]
  have h := mul_le_mul_of_nonneg_left hscalar hx
  nlinarith

omit [Fintype ι] in
/-- Complex first-coordinate integrability follows from absolute-weight second moments. -/
theorem integrable_complex_weighted_first_of_second (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (hw : Measurable w)
    (hU : ∀ i, Measurable (fun x => U x i)) (hwInt : Integrable (fun x => ‖w x‖) μ)
    (hsecond : ∀ i j, Integrable (fun x => ‖w x‖ * (U x i * U x j)) μ) (i : ι) :
    Integrable (fun x => w x * (U x i : ℂ)) μ := by
  have hdiag : Integrable (fun x => ‖w x‖ * (U x i) ^ 2) μ := by
    simpa only [pow_two] using hsecond i i
  have hfirst := integrable_weighted_first_of_second (fun x => ‖w x‖) (fun x => U x i)
    hw.norm (hU i) hwInt hdiag (Filter.Eventually.of_forall (fun x => norm_nonneg _))
  apply hfirst.norm.mono' (hw.mul (hU i).complex_ofReal).aestronglyMeasurable
  filter_upwards [] with x
  change ‖w x * (U x i : ℂ)‖ ≤ ‖‖w x‖ * U x i‖
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact le_rfl

omit [MeasurableSpace Ω] in
/-- Testing a complex vector against a real signal with conjugated coefficients. -/
def complexCoordinatePairing (ζ : ι → ℂ) (u : EuclideanSpace ℝ ι) : ℂ :=
  ∑ i, conj (ζ i) * (u i : ℂ)

omit [MeasurableSpace Ω] in
theorem complexCoordinatePairing_re (ζ : ι → ℂ) (u : EuclideanSpace ℝ ι) :
    (complexCoordinatePairing ζ u).re = ⟪WithLp.toLp 2 (fun i => (ζ i).re), u⟫ := by
  simp [complexCoordinatePairing, Complex.mul_re, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, mul_comm]

omit [MeasurableSpace Ω] in
theorem complexCoordinatePairing_im (ζ : ι → ℂ) (u : EuclideanSpace ℝ ι) :
    (complexCoordinatePairing ζ u).im = -⟪WithLp.toLp 2 (fun i => (ζ i).im), u⟫ := by
  simp [complexCoordinatePairing, Complex.mul_im, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Finset.sum_neg_distrib, mul_comm]

omit [MeasurableSpace Ω] in
theorem complexCoordinatePairing_norm_sq (ζ : ι → ℂ) (u : EuclideanSpace ℝ ι) :
    ‖complexCoordinatePairing ζ u‖ ^ 2 =
      ⟪WithLp.toLp 2 (fun i => (ζ i).re), u⟫ ^ 2 +
        ⟪WithLp.toLp 2 (fun i => (ζ i).im), u⟫ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, complexCoordinatePairing_re,
    complexCoordinatePairing_im]
  ring

omit [MeasurableSpace Ω] in
theorem complex_coordinate_norm_sq_re_im (ζ : ι → ℂ) :
    (∑ i, ‖ζ i‖ ^ 2) = ‖WithLp.toLp 2 (fun i => (ζ i).re)‖ ^ 2 +
      ‖WithLp.toLp 2 (fun i => (ζ i).im)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem integrable_weighted_complexCoordinatePairing_norm_sq (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (ζ : ι → ℂ)
    (hsecond : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) :
    Integrable (fun x => r x * ‖complexCoordinatePairing ζ (U x)‖ ^ 2) μ := by
  simp_rw [complexCoordinatePairing_norm_sq, mul_add]
  exact (integrable_weighted_projection_sq r U _ hsecond).add
    (integrable_weighted_projection_sq r U _ hsecond)

/-- A complex test direction is controlled by the real positive moment without dimension loss. -/
theorem integral_weighted_complexCoordinatePairing_norm_sq_le (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (ζ : ι → ℂ)
    (hsecond : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) :
    (∫ x, r x * ‖complexCoordinatePairing ζ (U x)‖ ^ 2 ∂μ) ≤
      Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) * ∑ i, ‖ζ i‖ ^ 2 := by
  simp_rw [complexCoordinatePairing_norm_sq, mul_add]
  rw [integral_add (integrable_weighted_projection_sq r U _ hsecond)
    (integrable_weighted_projection_sq r U _ hsecond), complex_coordinate_norm_sq_re_im, mul_add]
  exact add_le_add (integral_weighted_projection_sq_le r U _ hsecond)
    (integral_weighted_projection_sq_le r U _ hsecond)

theorem measurable_complexCoordinatePairing (U : Ω → EuclideanSpace ℝ ι) (ζ : ι → ℂ)
    (hU : ∀ i, Measurable (fun x => U x i)) :
    Measurable (fun x => complexCoordinatePairing ζ (U x)) := by
  exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (hU i).complex_ofReal)

theorem integrable_weighted_complexCoordinatePairing (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (ζ : ι → ℂ)
    (hfirst : ∀ i, Integrable (fun x => w x * (U x i : ℂ)) μ) :
    Integrable (fun x => w x * complexCoordinatePairing ζ (U x)) μ := by
  have heq (x : Ω) : w x * complexCoordinatePairing ζ (U x) =
      ∑ i, conj (ζ i) * (w x * (U x i : ℂ)) := by
    simp only [complexCoordinatePairing, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [heq]
  exact integrable_finsetSum _ (fun i _ => (hfirst i).const_mul _)

theorem integral_weighted_complexCoordinatePairing (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (ζ : ι → ℂ)
    (hfirst : ∀ i, Integrable (fun x => w x * (U x i : ℂ)) μ) :
    (∫ x, w x * complexCoordinatePairing ζ (U x) ∂μ) =
      ∑ i, conj (ζ i) * complexWeightedMean μ w U i := by
  have heq (x : Ω) : w x * complexCoordinatePairing ζ (U x) =
      ∑ i, conj (ζ i) * (w x * (U x i : ℂ)) := by
    simp only [complexCoordinatePairing, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => (hfirst i).const_mul _)]
  simp only [integral_const_mul, complexWeightedMean]

/-- Testing against the weighted mean yields its exact squared coordinate norm. -/
theorem integral_weighted_complexCoordinatePairing_mean (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι)
    (hfirst : ∀ i, Integrable (fun x => w x * (U x i : ℂ)) μ) :
    (∫ x, w x * complexCoordinatePairing (complexWeightedMean μ w U) (U x) ∂μ) =
      ((∑ i, ‖complexWeightedMean μ w U i‖ ^ 2 : ℝ) : ℂ) := by
  rw [integral_weighted_complexCoordinatePairing w U _ hfirst]
  simp only [Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]

/-- Dimension-free complex weighted mean bound at the positive-moment Frobenius scale. -/
theorem complexWeightedMean_sq_le_mass_mul_frobenius (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (hw : Measurable w)
    (hU : ∀ i, Measurable (fun x => U x i)) (hwInt : Integrable (fun x => ‖w x‖) μ)
    (hsecond : ∀ i j, Integrable (fun x => ‖w x‖ * (U x i * U x j)) μ) :
    (∑ i, ‖complexWeightedMean μ w U i‖ ^ 2) ≤
      (∫ x, ‖w x‖ ∂μ) *
        Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖w x‖) U)) := by
  let ζ := complexWeightedMean μ w U
  let a : ℝ := ∑ i, ‖ζ i‖ ^ 2
  let q : Ω → ℂ := fun x => complexCoordinatePairing ζ (U x)
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hm : 0 ≤ ∫ x, ‖w x‖ ∂μ := integral_nonneg (fun x => norm_nonneg _)
  have hfirst := integrable_complex_weighted_first_of_second w U hw hU hwInt hsecond
  have hqmeas : Measurable q := measurable_complexCoordinatePairing U ζ hU
  have hqsq := integrable_weighted_complexCoordinatePairing_norm_sq (fun x => ‖w x‖) U ζ hsecond
  have hqabs := integrable_weighted_first_of_second (fun x => ‖w x‖) (fun x => ‖q x‖)
    hw.norm hqmeas.norm hwInt hqsq (Filter.Eventually.of_forall (fun x => norm_nonneg _))
  have hCS := sq_integral_weighted_le (fun x => ‖w x‖) (fun x => ‖q x‖) hwInt hqabs hqsq
    (Filter.Eventually.of_forall (fun x => norm_nonneg _))
  have hnorm : a ≤ ∫ x, ‖w x‖ * ‖q x‖ ∂μ := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun x => w x * q x)
    have heq := integral_weighted_complexCoordinatePairing_mean w U hfirst
    change (∫ x, w x * q x ∂μ) = (a : ℂ) at heq
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at h
    simpa only [norm_mul] using h
  have hsq : a ^ 2 ≤ (∫ x, ‖w x‖ * ‖q x‖ ∂μ) ^ 2 := by
    exact pow_le_pow_left₀ ha hnorm 2
  have hproj := integral_weighted_complexCoordinatePairing_norm_sq_le (fun x => ‖w x‖) U ζ hsecond
  have hbound := hsq.trans (hCS.trans (mul_le_mul_of_nonneg_left hproj hm))
  change a ≤ _
  by_cases hazero : a = 0
  · rw [hazero]
    positivity
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hazero)
    have hcancel : a * a ≤
        ((∫ x, ‖w x‖ ∂μ) *
          Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖w x‖) U))) * a := by
      simpa only [a, q, pow_two, mul_assoc] using hbound
    exact (mul_le_mul_iff_left₀ hapos).mp hcancel

omit [Fintype ι] in
theorem realWeightedSecondMoment_const_mul (c : ℝ) (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) :
    realWeightedSecondMoment μ (fun x => c * r x) U =
      fun i j => c * realWeightedSecondMoment μ r U i j := by
  ext i j
  simp only [realWeightedSecondMoment, mul_assoc, integral_const_mul]

/-- Actual mass and second-moment control from finite-family likelihood domination. -/
theorem absoluteWeight_domination_control {κ : Type*} (t : Finset κ)
    (α : κ → ℝ) (ψ : κ → Ω → ℝ) (H : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (hH : Measurable H) (hU : ∀ i, Measurable (fun x => U x i))
    (hα : ∀ k ∈ t, 0 ≤ α k)
    (hnorm : ∀ k ∈ t, (∫ x, ψ k x ∂μ) = 1)
    (hψ : ∀ k ∈ t, ∀ i j, Integrable (fun x => ψ k x * (U x i * U x j)) μ)
    {C A L : ℝ} (hC : 0 ≤ C) (_hA : 0 ≤ A) (hL : 0 ≤ L)
    (hmass : ∑ k ∈ t, α k ≤ A)
    (hmom : ∀ k ∈ t, Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (ψ k) U)) ≤ L)
    (hdom : ∀ᵐ x ∂μ, ‖H x‖ ≤ C * ∑ k ∈ t, α k * ψ k x) :
    Integrable (fun x => ‖H x‖) μ ∧
      (∀ i j, Integrable (fun x => ‖H x‖ * (U x i * U x j)) μ) ∧
      (∫ x, ‖H x‖ ∂μ) ≤ C * A ∧
      Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖H x‖) U)) ≤ C * A * L := by
  let s : Ω → ℝ := fun x => C * ∑ k ∈ t, α k * ψ k x
  have hψInt (k : κ) (hk : k ∈ t) : Integrable (ψ k) μ := by
    apply Integrable.of_integral_ne_zero
    rw [hnorm k hk]
    norm_num
  have hsInt : Integrable s μ :=
    (integrable_finsetSum t (fun k hk => (hψInt k hk).const_mul (α k))).const_mul C
  have hHInt : Integrable (fun x => ‖H x‖) μ := by
    apply hsInt.mono' hH.norm.aestronglyMeasurable
    simpa only [norm_norm] using hdom
  have hssecond (i j : ι) : Integrable (fun x => s x * (U x i * U x j)) μ := by
    have h := (integrable_mixture_coordinate_product t α ψ U hψ i j).const_mul C
    simpa only [s, mul_assoc] using h
  have hle : ∀ᵐ x ∂μ, 0 ≤ ‖H x‖ ∧ ‖H x‖ ≤ s x := by
    filter_upwards [hdom] with x hx
    exact ⟨norm_nonneg _, hx⟩
  have hHsecond := integrable_weighted_coordinate_product_of_le
    (fun x => ‖H x‖) s U hH.norm hU hle hssecond
  have hSint : (∫ x, s x ∂μ) = C * ∑ k ∈ t, α k := by
    unfold s
    rw [integral_const_mul, integral_finsetSum t (fun k hk => (hψInt k hk).const_mul (α k))]
    simp only [integral_const_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hnorm k hk, mul_one]
  have hHmass : (∫ x, ‖H x‖ ∂μ) ≤ C * A := by
    exact (integral_mono_ae hHInt hsInt hdom).trans (by
      rw [hSint]
      exact mul_le_mul_of_nonneg_left hmass hC)
  have hHmoment := sqrt_frobeniusSq_realWeightedSecondMoment_mono
    (fun x => ‖H x‖) s U hHsecond hssecond hle
  have hsMoment : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ s U)) ≤ C * A * L := by
    rw [realWeightedSecondMoment_const_mul C (fun x => ∑ k ∈ t, α k * ψ k x) U,
      sqrt_frobeniusSq_const_mul, abs_of_nonneg hC]
    calc
      _ ≤ C * ∑ k ∈ t, α k * Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (ψ k) U)) :=
        mul_le_mul_of_nonneg_left (sqrt_frobeniusSq_realWeightedSecondMoment_mixture_le t α ψ U hα hψ) hC
      _ ≤ C * ∑ k ∈ t, α k * L := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hmom k hk) (hα k hk))) hC
      _ = C * (∑ k ∈ t, α k) * L := by rw [← Finset.sum_mul]; ring
      _ ≤ C * A * L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hC) hL
  exact ⟨hHInt, hHsecond, hHmass, hHmoment.trans hsMoment⟩

/-- Generic bilinear complex covariance domination, with all moments derived from the mixture. -/
theorem complex_covariance_le_of_domination {κ : Type*} (t : Finset κ)
    (α : κ → ℝ) (ψ : κ → Ω → ℝ) (H : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (hH : Measurable H) (hU : ∀ i, Measurable (fun x => U x i))
    (hα : ∀ k ∈ t, 0 ≤ α k)
    (hnorm : ∀ k ∈ t, (∫ x, ψ k x ∂μ) = 1)
    (hψ : ∀ k ∈ t, ∀ i j, Integrable (fun x => ψ k x * (U x i * U x j)) μ)
    {C A L : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hmass : ∑ k ∈ t, α k ≤ A)
    (hmom : ∀ k ∈ t, Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (ψ k) U)) ≤ L)
    (hdom : ∀ᵐ x ∂μ, ‖H x‖ ≤ C * ∑ k ∈ t, α k * ψ k x)
    (hHnorm : (∫ x, H x ∂μ) = 1) :
    complexFrobeniusNorm (complexCenteredSecondMoment μ H U) ≤
      (C * A + C ^ 2 * A ^ 2) * L := by
  obtain ⟨hHInt, hHsecond, hHmass, hHmoment⟩ :=
    absoluteWeight_domination_control t α ψ H U hH hU hα hnorm hψ hC hA hL hmass hmom hdom
  have hHint : Integrable H μ := by
    apply hHInt.mono' hH.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => le_rfl)
  have hfirst := integrable_complex_weighted_first_of_second H U hH hU hHInt hHsecond
  have hmean := complexWeightedMean_sq_le_mass_mul_frobenius H U hH hU hHInt hHsecond
  have hmeanBound : (∑ i, ‖complexWeightedMean μ H U i‖ ^ 2) ≤ C * A * (C * A * L) :=
    hmean.trans (mul_le_mul hHmass hHmoment (Real.sqrt_nonneg _) (mul_nonneg hC hA))
  have hcov := complexFrobeniusNorm_centered_le H U hH hU hHsecond hHint hfirst hHnorm
  apply (hcov.trans (add_le_add hHmoment hmeanBound)).trans
  apply le_of_eq
  ring

omit [Fintype ι] in
/-- The actual measure associated with a nonnegative real density. -/
def positiveWeightMeasure (μ : Measure Ω) (r : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (r x))

omit [Fintype ι] in
/-- Normalization and genuine density integrability give an actual probability law. -/
theorem isProbabilityMeasure_positiveWeightMeasure (r : Ω → ℝ) (hr : Integrable r μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ r x) (hnorm : (∫ x, r x ∂μ) = 1) :
    IsProbabilityMeasure (positiveWeightMeasure μ r) := by
  constructor
  rw [positiveWeightMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hr hnonneg, hnorm]
  norm_num

omit [Fintype ι] in
/-- Change of measure preserves actual weighted integrability. -/
theorem integrable_positiveWeightMeasure_of_weighted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : Ω → ℝ) (V : Ω → E)
    (hrmeas : Measurable r) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hweighted : Integrable (fun x => r x • V x) μ) :
    Integrable V (positiveWeightMeasure μ r) := by
  apply (integrable_withDensity_iff_integrable_smul' hrmeas.ennreal_ofReal
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))).mpr
  exact hweighted.congr (by
    filter_upwards [hnonneg] with x hx
    simp only [ENNReal.toReal_ofReal hx])

omit [Fintype ι] in
/-- Exact integral change of measure; complete targets rule out vacuous vector integrals. -/
theorem integral_positiveWeightMeasure_eq_weighted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : Ω → ℝ) (V : Ω → E) (hrmeas : Measurable r)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ r x) :
    (∫ x, V x ∂positiveWeightMeasure μ r) = ∫ x, r x • V x ∂μ := by
  rw [positiveWeightMeasure, integral_withDensity_eq_integral_toReal_smul hrmeas.ennreal_ofReal
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (by
    filter_upwards [hnonneg] with x hx
    simp only [ENNReal.toReal_ofReal hx])

omit [Fintype ι] in
/-- Weighted moments are the actual second moments of the corresponding law. -/
theorem realWeightedSecondMoment_eq_secondMomentMatrix (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hrmeas : Measurable r)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ r x) :
    realWeightedSecondMoment μ r U = secondMomentMatrix (μ := positiveWeightMeasure μ r) U := by
  ext i j
  rw [secondMomentMatrix, integral_positiveWeightMeasure_eq_weighted r
    (fun x => U x i * U x j) hrmeas hnonneg]
  rfl

/-- The real coordinate mean under the actual measure. -/
def realCoordinateMean (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => ∫ x, U x i ∂μ)

/-- Actual centered real second moment under the measure, with no weight normalization hidden. -/
def realCenteredSecondMoment (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) : ι → ι → ℝ :=
  secondMomentMatrix (μ := μ) (fun x => U x - realCoordinateMean μ U)

omit [Fintype ι] in
theorem integrable_coordinate_of_second [IsProbabilityMeasure μ]
    (U : Ω → EuclideanSpace ℝ ι) (hU : ∀ i, Measurable (fun x => U x i))
    (hsecond : ∀ i j, Integrable (fun x => U x i * U x j) μ) (i : ι) :
    Integrable (fun x => U x i) μ := by
  have hdiag : Integrable (fun x => (1 : ℝ) * (U x i) ^ 2) μ := by
    simpa only [one_mul, pow_two] using hsecond i i
  simpa only [one_mul] using integrable_weighted_first_of_second (fun _ => 1) (fun x => U x i)
    measurable_const (hU i) (integrable_const 1) hdiag
    (Filter.Eventually.of_forall (fun _ => by norm_num))

omit [Fintype ι] in
/-- Exact real centering identity under an actual probability measure. -/
theorem realCenteredSecondMoment_eq_sub_rank_one [IsProbabilityMeasure μ]
    (U : Ω → EuclideanSpace ℝ ι)
    (hfirst : ∀ i, Integrable (fun x => U x i) μ)
    (hsecond : ∀ i j, Integrable (fun x => U x i * U x j) μ) :
    realCenteredSecondMoment μ U = fun i j => secondMomentMatrix (μ := μ) U i j -
      realCoordinateMean μ U i * realCoordinateMean μ U j := by
  ext i j
  let mi := realCoordinateMean μ U i
  let mj := realCoordinateMean μ U j
  have hexpand (x : Ω) : (U x i - mi) * (U x j - mj) =
      (U x i * U x j - mi * U x j) - mj * U x i + mi * mj := by ring
  change (∫ x, (U x i - mi) * (U x j - mj) ∂μ) = _
  simp_rw [hexpand]
  rw [integral_add (f := fun x => (U x i * U x j - mi * U x j) - mj * U x i)
      (g := fun _ => mi * mj) ((hsecond i j).sub ((hfirst j).const_mul mi) |>.sub
        ((hfirst i).const_mul mj)) (integrable_const _),
    integral_sub (f := fun x => U x i * U x j - mi * U x j)
      (g := fun x => mj * U x i) ((hsecond i j).sub ((hfirst j).const_mul mi))
        ((hfirst i).const_mul mj),
    integral_sub (f := fun x => U x i * U x j) (g := fun x => mi * U x j)
      (hsecond i j) ((hfirst j).const_mul mi), integral_const_mul, integral_const_mul]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul]
  change secondMomentMatrix (μ := μ) U i j - mi * mj - mj * mi + mi * mj =
    secondMomentMatrix (μ := μ) U i j - mi * mj
  ring

/-- Raw real moments are bounded by the covariance and the exact rank-one mean term. -/
theorem sqrt_secondMoment_le_centered_add_mean_sq [IsProbabilityMeasure μ]
    (U : Ω → EuclideanSpace ℝ ι)
    (hfirst : ∀ i, Integrable (fun x => U x i) μ)
    (hsecond : ∀ i j, Integrable (fun x => U x i * U x j) μ) :
    Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤
      Real.sqrt (frobeniusSq (realCenteredSecondMoment μ U)) + ‖realCoordinateMean μ U‖ ^ 2 := by
  have heq : secondMomentMatrix (μ := μ) U = fun i j => realCenteredSecondMoment μ U i j +
      realCoordinateMean μ U i * realCoordinateMean μ U j := by
    rw [realCenteredSecondMoment_eq_sub_rank_one U hfirst hsecond]
    ext i j
    ring
  rw [heq]
  have h := sqrt_frobeniusSq_add_le (realCenteredSecondMoment μ U)
    (fun i j => realCoordinateMean μ U i * realCoordinateMean μ U j)
  rw [frobeniusSq_real_rank_one] at h
  have hs : Real.sqrt (‖realCoordinateMean μ U‖ ^ 4) = ‖realCoordinateMean μ U‖ ^ 2 := by
    rw [show ‖realCoordinateMean μ U‖ ^ 4 = (‖realCoordinateMean μ U‖ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  rw [hs] at h
  exact h

omit [Fintype ι] in
theorem realCoordinateMean_sub_const [IsProbabilityMeasure μ]
    (Y : Ω → EuclideanSpace ℝ ι) (m₀ : EuclideanSpace ℝ ι)
    (hfirst : ∀ i, Integrable (fun x => Y x i) μ) :
    realCoordinateMean μ (fun x => Y x - m₀) = realCoordinateMean μ Y - m₀ := by
  ext i
  change (∫ x, Y x i - m₀ i ∂μ) = (∫ x, Y x i ∂μ) - m₀ i
  rw [integral_sub (hfirst i) (integrable_const _)]
  simp

omit [Fintype ι] in
/-- Covariance is invariant under translating the reference mean. -/
theorem realCenteredSecondMoment_sub_const [IsProbabilityMeasure μ]
    (Y : Ω → EuclideanSpace ℝ ι) (m₀ : EuclideanSpace ℝ ι)
    (hfirst : ∀ i, Integrable (fun x => Y x i) μ) :
    realCenteredSecondMoment μ (fun x => Y x - m₀) = realCenteredSecondMoment μ Y := by
  unfold realCenteredSecondMoment
  rw [realCoordinateMean_sub_const Y m₀ hfirst]
  have heq : (fun x => Y x - m₀ - (realCoordinateMean μ Y - m₀)) =
      fun x => Y x - realCoordinateMean μ Y := by
    funext x
    abel
  rw [heq]

omit [Fintype ι] in
/-- Exact reference-centered weighted moment: covariance plus the rank-one mean shift. -/
theorem realWeightedSecondMoment_reference_eq_centered_add_rank_one (r : Ω → ℝ)
    (Y : Ω → EuclideanSpace ℝ ι) (m₀ : EuclideanSpace ℝ ι)
    (hrmeas : Measurable r) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hr : Integrable r μ) (hnorm : (∫ x, r x ∂μ) = 1)
    (hY : ∀ i, Measurable (fun x => Y x i))
    (hsecond : ∀ i j, Integrable (fun x => r x * ((Y x i - m₀ i) * (Y x j - m₀ j))) μ) :
    realWeightedSecondMoment μ r (fun x => Y x - m₀) = fun i j =>
      realCenteredSecondMoment (positiveWeightMeasure μ r) Y i j +
        (realCoordinateMean (positiveWeightMeasure μ r) Y - m₀) i *
          (realCoordinateMean (positiveWeightMeasure μ r) Y - m₀) j := by
  let ν := positiveWeightMeasure μ r
  let : IsProbabilityMeasure ν := isProbabilityMeasure_positiveWeightMeasure r hr hnonneg hnorm
  let U : Ω → EuclideanSpace ℝ ι := fun x => Y x - m₀
  have hUsecond (i j : ι) : Integrable (fun x => U x i * U x j) ν := by
    apply integrable_positiveWeightMeasure_of_weighted r _ hrmeas hnonneg
    exact hsecond i j
  have hUmeas (i : ι) : Measurable (fun x => U x i) := (hY i).sub measurable_const
  have hUfirst := integrable_coordinate_of_second U hUmeas hUsecond
  have hYfirst (i : ι) : Integrable (fun x => Y x i) ν := by
    have h := (hUfirst i).add (integrable_const (m₀ i))
    exact h.congr (Filter.Eventually.of_forall (fun x => by
      change Y x i - m₀ i + m₀ i = Y x i
      ring))
  have heq : secondMomentMatrix (μ := ν) U = fun i j => realCenteredSecondMoment ν U i j +
      realCoordinateMean ν U i * realCoordinateMean ν U j := by
    rw [realCenteredSecondMoment_eq_sub_rank_one U hUfirst hUsecond]
    ext i j
    ring
  rw [show U = fun x => Y x - m₀ from rfl, realCenteredSecondMoment_sub_const Y m₀ hYfirst,
    realCoordinateMean_sub_const Y m₀ hYfirst] at heq
  rw [realWeightedSecondMoment_eq_secondMomentMatrix r (fun x => Y x - m₀) hrmeas hnonneg]
  exact heq

/-- Component moments around a reference mean are bounded by actual covariance and mean shift.

The weighted coordinate second moments imply first moments under the actual
probability law, and the change-of-measure identity is explicit.
-/
theorem sqrt_weighted_secondMoment_reference_le (r : Ω → ℝ)
    (Y : Ω → EuclideanSpace ℝ ι) (m₀ : EuclideanSpace ℝ ι)
    (hrmeas : Measurable r) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hr : Integrable r μ) (hnorm : (∫ x, r x ∂μ) = 1)
    (hY : ∀ i, Measurable (fun x => Y x i))
    (hsecond : ∀ i j, Integrable (fun x => r x * ((Y x i - m₀ i) * (Y x j - m₀ j))) μ) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r (fun x => Y x - m₀))) ≤
      Real.sqrt (frobeniusSq (realCenteredSecondMoment (positiveWeightMeasure μ r) Y)) +
        ‖realCoordinateMean (positiveWeightMeasure μ r) Y - m₀‖ ^ 2 := by
  let ν := positiveWeightMeasure μ r
  let : IsProbabilityMeasure ν := isProbabilityMeasure_positiveWeightMeasure r hr hnonneg hnorm
  let U : Ω → EuclideanSpace ℝ ι := fun x => Y x - m₀
  have hUsecond (i j : ι) : Integrable (fun x => U x i * U x j) ν := by
    apply integrable_positiveWeightMeasure_of_weighted r _ hrmeas hnonneg
    exact hsecond i j
  have hUmeas (i : ι) : Measurable (fun x => U x i) := (hY i).sub measurable_const
  have hUfirst := integrable_coordinate_of_second U hUmeas hUsecond
  have hYfirst (i : ι) : Integrable (fun x => Y x i) ν := by
    have h := (hUfirst i).add (integrable_const (m₀ i))
    exact h.congr (Filter.Eventually.of_forall (fun x => by
      change Y x i - m₀ i + m₀ i = Y x i
      ring))
  have h := sqrt_secondMoment_le_centered_add_mean_sq U hUfirst hUsecond
  rw [show U = fun x => Y x - m₀ from rfl, realCenteredSecondMoment_sub_const Y m₀ hYfirst,
    realCoordinateMean_sub_const Y m₀ hYfirst] at h
  rw [realWeightedSecondMoment_eq_secondMomentMatrix r (fun x => Y x - m₀) hrmeas hnonneg]
  exact h

end SqrtDiffusion.Posterior
