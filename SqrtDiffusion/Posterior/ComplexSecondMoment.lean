import SqrtDiffusion.Posterior.GaussianKernel
import SqrtDiffusion.Posterior.NormalizedTilt

/-!
# Complex weighted bilinear second moments

The signal is real; the weight is complex. Squared inner products are retained
through the iterated-integral calculation, avoiding any dimension factor.
The matrix below is bilinear, not a Hermitian covariance matrix.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

/-- The bilinear second-moment matrix of a real signal and complex weight. -/
def complexSecondMoment (μ : Measure Ω) (w : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (i j : ι) : ℂ := ∫ x, w x * ((U x i * U x j : ℝ) : ℂ) ∂μ

/-- The real weighted second-moment matrix; weights may have either sign. -/
def realWeightedSecondMoment (μ : Measure Ω) (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (i j : ι) : ℝ := ∫ x, r x * (U x i * U x j) ∂μ

/-- Squared complex Frobenius norm, without normalization by the number of entries. -/
def complexFrobeniusSq (M : ι → ι → ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

private theorem integrable_complex_conj {f : Ω → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => conj (f x)) μ := by
  have h := Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  exact h.congr (Filter.Eventually.of_forall (fun x => Complex.conjCLE_apply (f x)))

omit [MeasurableSpace Ω] in
/-- Exact finite-coordinate expansion of the complex replica integrand. -/
theorem complex_weighted_inner_sq_expansion (w : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (x y : Ω) :
    w x * conj (w y) * ((⟪U x, U y⟫ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (w x * ((U x i * U x j : ℝ) : ℂ)) *
        conj (w y * ((U y i * U y j : ℝ) : ℂ)) := by
  rw [inner_sq_eq_sum]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- Coordinate weighted-product integrability supplies every replica slice. -/
theorem integrable_complex_weighted_inner_sq_right (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ) (x : Ω) :
    Integrable (fun y => w x * conj (w y) * ((⟪U x, U y⟫ ^ 2 : ℝ) : ℂ)) μ := by
  simp_rw [complex_weighted_inner_sq_expansion]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (integrable_complex_conj (h i j)).const_mul _))

/-- The inner replica integral is the exact finite contraction with the moment matrix. -/
theorem integral_complex_weighted_inner_sq_right (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ) (x : Ω) :
    (∫ y, w x * conj (w y) * ((⟪U x, U y⟫ ^ 2 : ℝ) : ℂ) ∂μ) =
      ∑ i, ∑ j, (w x * ((U x i * U x j : ℝ) : ℂ)) *
        conj (complexSecondMoment μ w U i j) := by
  simp_rw [complex_weighted_inner_sq_expansion]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul, integral_conj, complexSecondMoment]
    · intro j _
      exact (integrable_complex_conj (h i j)).const_mul _
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (integrable_complex_conj (h i j)).const_mul _)

/-- Integrability of the outer replica integral is also derived from coordinate products. -/
theorem integrable_integral_complex_weighted_inner_sq (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ) :
    Integrable
      (fun x => ∫ y, w x * conj (w y) * ((⟪U x, U y⟫ ^ 2 : ℝ) : ℂ) ∂μ) μ := by
  simp_rw [integral_complex_weighted_inner_sq_right w U h]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (h i j).mul_const _))

/-- Complex second-moment replica identity, with exact cancellation and no dimension factor. -/
theorem integral_complex_weighted_inner_sq (w : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ) :
    (∫ x, ∫ y, w x * conj (w y) * ((⟪U x, U y⟫ ^ 2 : ℝ) : ℂ) ∂μ ∂μ) =
      (complexFrobeniusSq (complexSecondMoment μ w U) : ℂ) := by
  simp_rw [integral_complex_weighted_inner_sq_right w U h]
  rw [integral_finsetSum]
  · unfold complexFrobeniusSq
    simp only [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_mul_const]
      change (∑ j, complexSecondMoment μ w U i j * conj (complexSecondMoment μ w U i j)) = _
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.mul_conj']
      norm_cast
    · intro j _
      exact (h i j).mul_const _
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (h i j).mul_const _)

omit [Fintype ι] in
/-- The real-weight matrix embeds into the complex bilinear matrix exactly. -/
theorem complexSecondMoment_ofReal_weight (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (i j : ι) :
    complexSecondMoment μ (fun x => (r x : ℂ)) U i j =
      (realWeightedSecondMoment μ r U i j : ℂ) := by
  unfold complexSecondMoment realWeightedSecondMoment
  simp only [← Complex.ofReal_mul, integral_complex_ofReal]

/-- The squared Frobenius norm agrees with the existing real convention. -/
theorem complexFrobeniusSq_ofReal (M : ι → ι → ℝ) :
    complexFrobeniusSq (fun i j => (M i j : ℂ)) = frobeniusSq M := by
  simp [complexFrobeniusSq, frobeniusSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Real weighted replica identity; neither the weight nor the law has to be normalized. -/
theorem integral_real_weighted_inner_sq (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) :
    (∫ x, ∫ y, r x * r y * ⟪U x, U y⟫ ^ 2 ∂μ ∂μ) =
      frobeniusSq (realWeightedSecondMoment μ r U) := by
  have hc (i j : ι) :
      Integrable (fun x => (r x : ℂ) * ((U x i * U x j : ℝ) : ℂ)) μ := by
    have hi := (h i j).ofReal (𝕜 := ℂ)
    change Integrable (fun x => ((r x * (U x i * U x j) : ℝ) : ℂ)) μ at hi
    simpa only [Complex.ofReal_mul] using hi
  have hi := integral_complex_weighted_inner_sq (fun x => (r x : ℂ)) U hc
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal] at hi
  have heq : complexSecondMoment μ (fun x => (r x : ℂ)) U =
      fun i j => (realWeightedSecondMoment μ r U i j : ℂ) := by
    ext i j
    exact complexSecondMoment_ofReal_weight r U i j
  rw [heq, complexFrobeniusSq_ofReal] at hi
  exact Complex.ofReal_inj.mp hi

omit [Fintype ι] in
/-- A measurable complex coordinate product inherits integrability from its absolute weight. -/
theorem integrable_complex_coordinate_product_of_abs (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (i j : ι) (hw : Measurable w)
    (hU : ∀ k, Measurable (fun x => U x k))
    (habs : Integrable (fun x => ‖w x‖ * (U x i * U x j)) μ) :
    Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ := by
  apply habs.mono (hw.mul ((hU i).mul (hU j)).complex_ofReal).aestronglyMeasurable
  filter_upwards [] with x
  simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The real-part kernel has integrable slices under the complex coordinate hypotheses. -/
theorem integrable_re_weighted_inner_sq_right (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ) (x : Ω) :
    Integrable (fun y => (w x * conj (w y)).re * ⟪U x, U y⟫ ^ 2) μ := by
  have hi := (integrable_complex_weighted_inner_sq_right w U h x).re
  simpa only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using hi

/-- The outer integrated real-part kernel is integrable as well. -/
theorem integrable_integral_re_weighted_inner_sq (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ) :
    Integrable (fun x => ∫ y, (w x * conj (w y)).re * ⟪U x, U y⟫ ^ 2 ∂μ) μ := by
  have hi := (integrable_integral_complex_weighted_inner_sq w U h).re
  have heq (x : Ω) :
      (∫ y, (w x * conj (w y)).re * ⟪U x, U y⟫ ^ 2 ∂μ) =
        (∫ y, w x * conj (w y) * ((⟪U x, U y⟫ ^ 2 : ℝ) : ℂ) ∂μ).re := by
    simpa only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using
      integral_re (integrable_complex_weighted_inner_sq_right w U h x)
  simp_rw [heq]
  exact hi

/-- The scalar real part of the replica identity equals the complex Frobenius square. -/
theorem integral_re_weighted_inner_sq (w : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ) :
    (∫ x, ∫ y, (w x * conj (w y)).re * ⟪U x, U y⟫ ^ 2 ∂μ ∂μ) =
      complexFrobeniusSq (complexSecondMoment μ w U) := by
  have heq (x : Ω) :
      (∫ y, (w x * conj (w y)).re * ⟪U x, U y⟫ ^ 2 ∂μ) =
        (∫ y, w x * conj (w y) * ((⟪U x, U y⟫ ^ 2 : ℝ) : ℂ) ∂μ).re := by
    simpa only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using
      integral_re (integrable_complex_weighted_inner_sq_right w U h x)
  simp_rw [heq]
  have ho := integral_re (integrable_integral_complex_weighted_inner_sq w U h)
  rw [RCLike.re_eq_complex_re] at ho
  rw [ho, integral_complex_weighted_inner_sq w U h, Complex.ofReal_re]

/-- Every real-weight replica slice is integrable. -/
theorem integrable_real_weighted_inner_sq_right (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) (x : Ω) :
    Integrable (fun y => r x * r y * ⟪U x, U y⟫ ^ 2) μ := by
  have hc (i j : ι) :
      Integrable (fun x => (r x : ℂ) * ((U x i * U x j : ℝ) : ℂ)) μ := by
    have hi := (h i j).ofReal (𝕜 := ℂ)
    change Integrable (fun x => ((r x * (U x i * U x j) : ℝ) : ℂ)) μ at hi
    simpa only [Complex.ofReal_mul] using hi
  have hi := (integrable_complex_weighted_inner_sq_right (fun x => (r x : ℂ)) U hc x).re
  simpa only [RCLike.re_eq_complex_re, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hi

/-- The outer real-weight replica integral is integrable as well. -/
theorem integrable_integral_real_weighted_inner_sq (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) :
    Integrable (fun x => ∫ y, r x * r y * ⟪U x, U y⟫ ^ 2 ∂μ) μ := by
  have hc (i j : ι) :
      Integrable (fun x => (r x : ℂ) * ((U x i * U x j : ℝ) : ℂ)) μ := by
    have hi := (h i j).ofReal (𝕜 := ℂ)
    change Integrable (fun x => ((r x * (U x i * U x j) : ℝ) : ℂ)) μ at hi
    simpa only [Complex.ofReal_mul] using hi
  have hi := (integrable_integral_complex_weighted_inner_sq (fun x => (r x : ℂ)) U hc).re
  simpa only [RCLike.re_eq_complex_re, Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.ofReal_re] using hi

/-- Absolute-weight comparison retaining the nonnegative squared inner-product kernel.

Only the absolute-weight coordinate products are assumed integrable; complex
coordinate integrability is derived using measurability and exact norm equality.
-/
theorem complexFrobeniusSq_le_absolute_weighted_frobeniusSq (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (hw : Measurable w)
    (hU : ∀ i, Measurable (fun x => U x i))
    (habs : ∀ i j, Integrable (fun x => ‖w x‖ * (U x i * U x j)) μ) :
    complexFrobeniusSq (complexSecondMoment μ w U) ≤
      frobeniusSq (realWeightedSecondMoment μ (fun x => ‖w x‖) U) := by
  have hc (i j : ι) := integrable_complex_coordinate_product_of_abs w U i j hw hU (habs i j)
  have hpoint (x y : Ω) :
      (w x * conj (w y)).re * ⟪U x, U y⟫ ^ 2 ≤
        ‖w x‖ * ‖w y‖ * ⟪U x, U y⟫ ^ 2 := by
    have hphase := (le_abs_self (w x * conj (w y)).re).trans
      (Complex.abs_re_le_norm (w x * conj (w y)))
    rw [norm_mul, Complex.norm_conj] at hphase
    exact mul_le_mul_of_nonneg_right hphase (sq_nonneg _)
  have hinner (x : Ω) :
      (∫ y, (w x * conj (w y)).re * ⟪U x, U y⟫ ^ 2 ∂μ) ≤
        ∫ y, ‖w x‖ * ‖w y‖ * ⟪U x, U y⟫ ^ 2 ∂μ :=
    integral_mono (integrable_re_weighted_inner_sq_right w U hc x)
      (integrable_real_weighted_inner_sq_right (fun x => ‖w x‖) U habs x) (hpoint x)
  have houter := integral_mono (integrable_integral_re_weighted_inner_sq w U hc)
    (integrable_integral_real_weighted_inner_sq (fun x => ‖w x‖) U habs) hinner
  rw [integral_re_weighted_inner_sq w U hc,
    integral_real_weighted_inner_sq (fun x => ‖w x‖) U habs] at houter
  exact houter

/-- Complex Frobenius norm in the same unnormalized convention as its square. -/
def complexFrobeniusNorm (M : ι → ι → ℂ) : ℝ := Real.sqrt (complexFrobeniusSq M)

/-- Taking square roots gives the source's norm comparison with constant one. -/
theorem complexFrobeniusNorm_le_absolute_weighted (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (hw : Measurable w)
    (hU : ∀ i, Measurable (fun x => U x i))
    (habs : ∀ i j, Integrable (fun x => ‖w x‖ * (U x i * U x j)) μ) :
    complexFrobeniusNorm (complexSecondMoment μ w U) ≤
      Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖w x‖) U)) :=
  Real.sqrt_le_sqrt (complexFrobeniusSq_le_absolute_weighted_frobeniusSq w U hw hU habs)

section Product

variable [SFinite μ]

/-- Coordinate hypotheses imply actual product-measure integrability of the replica kernel. -/
theorem integrable_prod_complex_weighted_inner_sq (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ) :
    Integrable (fun p : Ω × Ω =>
      w p.1 * conj (w p.2) * ((⟪U p.1, U p.2⟫ ^ 2 : ℝ) : ℂ)) (μ.prod μ) := by
  simp_rw [complex_weighted_inner_sq_expansion]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (h i j).mul_prod (integrable_complex_conj (h i j))))

/-- The product-measure version of the complex replica identity, justified by Fubini. -/
theorem integral_prod_complex_weighted_inner_sq (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ) :
    (∫ p : Ω × Ω, w p.1 * conj (w p.2) *
      ((⟪U p.1, U p.2⟫ ^ 2 : ℝ) : ℂ) ∂μ.prod μ) =
        (complexFrobeniusSq (complexSecondMoment μ w U) : ℂ) := by
  rw [integral_prod _ (integrable_prod_complex_weighted_inner_sq w U h)]
  exact integral_complex_weighted_inner_sq w U h

/-- The real-weight product identity has the same unnormalized Frobenius convention. -/
theorem integral_prod_real_weighted_inner_sq (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι)
    (h : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) :
    (∫ p : Ω × Ω, r p.1 * r p.2 * ⟪U p.1, U p.2⟫ ^ 2 ∂μ.prod μ) =
      frobeniusSq (realWeightedSecondMoment μ r U) := by
  have hc (i j : ι) :
      Integrable (fun x => (r x : ℂ) * ((U x i * U x j : ℝ) : ℂ)) μ := by
    have hi := (h i j).ofReal (𝕜 := ℂ)
    change Integrable (fun x => ((r x * (U x i * U x j) : ℝ) : ℂ)) μ at hi
    simpa only [Complex.ofReal_mul] using hi
  have hp := integrable_prod_complex_weighted_inner_sq (fun x => (r x : ℂ)) U hc
  have hr : Integrable
      (fun p : Ω × Ω => r p.1 * r p.2 * ⟪U p.1, U p.2⟫ ^ 2) (μ.prod μ) := by
    simpa only [RCLike.re_eq_complex_re, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hp.re
  rw [integral_prod _ hr]
  exact integral_real_weighted_inner_sq r U h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthonormal-basis adapter covers arbitrary real finite-dimensional signals isometrically. -/
theorem integral_prod_complex_weighted_inner_sq_basis (b : OrthonormalBasis ι ℝ E)
    (w : Ω → ℂ) (U : Ω → E)
    (h : ∀ i j, Integrable
      (fun x => w x * (((b.repr (U x) i) * (b.repr (U x) j) : ℝ) : ℂ)) μ) :
    (∫ p : Ω × Ω, w p.1 * conj (w p.2) *
      ((⟪U p.1, U p.2⟫ ^ 2 : ℝ) : ℂ) ∂μ.prod μ) =
        (complexFrobeniusSq (complexSecondMoment μ w (fun x => b.repr (U x))) : ℂ) := by
  have hrep := integral_prod_complex_weighted_inner_sq w (fun x => b.repr (U x)) h
  simpa only [b.repr.inner_map_map] using hrep

end Product

/-- Flattening a finite matrix into its Euclidean entry space. -/
def complexMatrixEuclidean (M : ι → ι → ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p => M p.1 p.2)

/-- The flattening preserves the Frobenius norm exactly; no norm equivalence is used. -/
theorem complexFrobeniusNorm_eq_euclideanNorm (M : ι → ι → ℂ) :
    complexFrobeniusNorm M = ‖complexMatrixEuclidean M‖ := by
  rw [complexFrobeniusNorm, EuclideanSpace.norm_eq]
  simp [complexFrobeniusSq, complexMatrixEuclidean, Fintype.sum_prod_type]

/-- Triangle inequality in the exact complex Frobenius norm. -/
theorem complexFrobeniusNorm_sub_le (M N : ι → ι → ℂ) :
    complexFrobeniusNorm (fun i j => M i j - N i j) ≤
      complexFrobeniusNorm M + complexFrobeniusNorm N := by
  have heq : complexMatrixEuclidean (fun i j => M i j - N i j) =
      complexMatrixEuclidean M - complexMatrixEuclidean N := by
    ext p
    rfl
  simp_rw [complexFrobeniusNorm_eq_euclideanNorm]
  rw [heq]
  exact norm_sub_le _ _

/-- Exact rank-one Frobenius square for a complex bilinear outer product. -/
theorem complexFrobeniusSq_rank_one (ζ : ι → ℂ) :
    complexFrobeniusSq (fun i j => ζ i * ζ j) = (∑ i, ‖ζ i‖ ^ 2) ^ 2 := by
  unfold complexFrobeniusSq
  simp only [norm_mul, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A complex bilinear rank-one matrix has Frobenius norm equal to the vector norm squared. -/
theorem complexFrobeniusNorm_rank_one (ζ : ι → ℂ) :
    complexFrobeniusNorm (fun i j => ζ i * ζ j) = ∑ i, ‖ζ i‖ ^ 2 := by
  rw [complexFrobeniusNorm, complexFrobeniusSq_rank_one, Real.sqrt_sq_eq_abs]
  exact abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Splitting the complex rank-one norm into its real and imaginary squared parts is exact. -/
theorem complexFrobeniusNorm_rank_one_re_im (ζ : ι → ℂ) :
    complexFrobeniusNorm (fun i j => ζ i * ζ j) =
      (∑ i, (ζ i).re ^ 2) + ∑ i, (ζ i).im ^ 2 := by
  rw [complexFrobeniusNorm_rank_one, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The normalized complex weighted mean, in the fixed real coordinates. -/
def complexWeightedMean (μ : Measure Ω) (w : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (i : ι) : ℂ := ∫ x, w x * (U x i : ℂ) ∂μ

/-- The centered bilinear second moment, using the actual weighted mean. -/
def complexCenteredSecondMoment (μ : Measure Ω) (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (i j : ι) : ℂ :=
  ∫ x, w x * ((U x i : ℂ) - complexWeightedMean μ w U i) *
    ((U x j : ℂ) - complexWeightedMean μ w U j) ∂μ

omit [Fintype ι] in
/-- Normalization and integrable weighted coordinates justify the bilinear centering identity. -/
theorem complexCenteredSecondMoment_eq_sub_rank_one (w : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (hw : Integrable w μ)
    (hfirst : ∀ i, Integrable (fun x => w x * (U x i : ℂ)) μ)
    (hsecond : ∀ i j, Integrable (fun x => w x * ((U x i * U x j : ℝ) : ℂ)) μ)
    (hnorm : (∫ x, w x ∂μ) = 1) (i j : ι) :
    complexCenteredSecondMoment μ w U i j = complexSecondMoment μ w U i j -
      complexWeightedMean μ w U i * complexWeightedMean μ w U j := by
  let mi := complexWeightedMean μ w U i
  let mj := complexWeightedMean μ w U j
  have hexpand (x : Ω) :
      w x * ((U x i : ℂ) - mi) * ((U x j : ℂ) - mj) =
        ((w x * ((U x i * U x j : ℝ) : ℂ) - mi * (w x * (U x j : ℂ))) -
          mj * (w x * (U x i : ℂ))) + (mi * mj) * w x := by
    simp only [Complex.ofReal_mul]
    ring
  unfold complexCenteredSecondMoment
  change (∫ x, w x * ((U x i : ℂ) - mi) * ((U x j : ℂ) - mj) ∂μ) = _
  simp_rw [hexpand]
  rw [integral_add (f := fun x =>
      (w x * ((U x i * U x j : ℝ) : ℂ) - mi * (w x * (U x j : ℂ))) -
        mj * (w x * (U x i : ℂ))) (g := fun x => (mi * mj) * w x)
      ((hsecond i j).sub ((hfirst j).const_mul mi) |>.sub ((hfirst i).const_mul mj))
      (hw.const_mul (mi * mj)),
    integral_sub (f := fun x => w x * ((U x i * U x j : ℝ) : ℂ) -
      mi * (w x * (U x j : ℂ))) (g := fun x => mj * (w x * (U x i : ℂ)))
      ((hsecond i j).sub ((hfirst j).const_mul mi)) ((hfirst i).const_mul mj),
    integral_sub (f := fun x => w x * ((U x i * U x j : ℝ) : ℂ))
      (g := fun x => mi * (w x * (U x j : ℂ))) (hsecond i j) ((hfirst j).const_mul mi)]
  simp only [integral_const_mul, hnorm, mul_one]
  change complexSecondMoment μ w U i j - mi * mj - mj * mi + mi * mj =
    complexSecondMoment μ w U i j - mi * mj
  ring

/-- A covariance reduction with the mean-shift term explicit and no dimension factor. -/
theorem complexFrobeniusNorm_centered_le (w : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (hw : Measurable w) (hU : ∀ i, Measurable (fun x => U x i))
    (habs : ∀ i j, Integrable (fun x => ‖w x‖ * (U x i * U x j)) μ)
    (hwInt : Integrable w μ)
    (hfirst : ∀ i, Integrable (fun x => w x * (U x i : ℂ)) μ)
    (hnorm : (∫ x, w x ∂μ) = 1) :
    complexFrobeniusNorm (complexCenteredSecondMoment μ w U) ≤
      Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖w x‖) U)) +
        ∑ i, ‖complexWeightedMean μ w U i‖ ^ 2 := by
  have hsecond (i j : ι) := integrable_complex_coordinate_product_of_abs w U i j hw hU (habs i j)
  have heq : complexCenteredSecondMoment μ w U =
      fun i j => complexSecondMoment μ w U i j -
        complexWeightedMean μ w U i * complexWeightedMean μ w U j := by
    ext i j
    exact complexCenteredSecondMoment_eq_sub_rank_one w U hwInt hfirst hsecond hnorm i j
  rw [heq]
  have htri := complexFrobeniusNorm_sub_le (complexSecondMoment μ w U)
    (fun i j => complexWeightedMean μ w U i * complexWeightedMean μ w U j)
  rw [complexFrobeniusNorm_rank_one] at htri
  exact htri.trans (add_le_add (complexFrobeniusNorm_le_absolute_weighted w U hw hU habs) le_rfl)

end SqrtDiffusion.Posterior
