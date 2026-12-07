import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian exponential kernels

Coordinate-free Gaussian integration foundations for posterior likelihoods.
The parameter `t` is the square root of the manuscript's tilt strength.
No posterior regularity or hypercontractivity assertion is assumed here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exponential moment of a linear functional of an actual standard Gaussian. -/
theorem integral_exp_inner_stdGaussian (u : E) (t : ℝ) :
    ∫ g, Real.exp (t * ⟪u, g⟫) ∂stdGaussian E =
      Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2) := by
  have hlaw : HasLaw (innerSL ℝ u) (gaussianReal 0 (‖u‖ ^ 2).toNNReal)
      (stdGaussian E) := by
    refine ⟨(by fun_prop), ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have h := mgf_gaussianReal hlaw t
  simpa [mgf, innerSL_apply_apply, Real.toNNReal_of_nonneg (sq_nonneg ‖u‖), mul_comm]
    using h

/-- Linear exponential integrability, with no restrictions on tilt strength. -/
theorem integrable_exp_inner_stdGaussian (u : E) (t : ℝ) :
    Integrable (fun g => Real.exp (t * ⟪u, g⟫)) (stdGaussian E) := by
  have hmap : (stdGaussian E).map (innerSL ℝ u) =
      gaussianReal 0 (‖u‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖u‖ ^ 2).toNNReal) t
  rw [← hmap] at hi
  exact (integrable_map_measure (f := innerSL ℝ u)
    (g := fun x : ℝ => Real.exp (t * x)) (by fun_prop) (by fun_prop)).mp hi

/-- Gaussian likelihood with amplitude `t` (tilt strength `t²`). -/
def gaussianExponential (t : ℝ) (g u : E) : ℝ :=
  Real.exp (t * ⟪u, g⟫ - t ^ 2 * ‖u‖ ^ 2 / 2)

theorem integrable_gaussianExponential (t : ℝ) (u : E) :
    Integrable (fun g => gaussianExponential t g u) (stdGaussian E) := by
  simpa only [gaussianExponential, Real.exp_sub] using
    (integrable_exp_inner_stdGaussian u t).div_const
      (Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2))

/-- The squared norm cancels exactly in the Gaussian likelihood expectation. -/
theorem integral_gaussianExponential (t : ℝ) (u : E) :
    ∫ g, gaussianExponential t g u ∂stdGaussian E = 1 := by
  simp only [gaussianExponential, Real.exp_sub, integral_div,
    integral_exp_inner_stdGaussian, div_self (Real.exp_ne_zero _)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Multiplication leaves only the cross term after renormalization. -/
theorem gaussianExponential_mul (t : ℝ) (g u v : E) :
    gaussianExponential t g u * gaussianExponential t g v =
      gaussianExponential t g (u + v) * Real.exp (t ^ 2 * ⟪u, v⟫) := by
  simp only [gaussianExponential, ← Real.exp_add, inner_add_left, norm_add_sq_real]
  congr 1
  ring

theorem integrable_gaussianExponential_mul (t : ℝ) (u v : E) :
    Integrable (fun g => gaussianExponential t g u * gaussianExponential t g v)
      (stdGaussian E) := by
  simpa only [gaussianExponential_mul] using
    (integrable_gaussianExponential t (u + v)).mul_const
      (Real.exp (t ^ 2 * ⟪u, v⟫))

/-- Gaussian integration cancels the two individual squared norms exactly. -/
theorem integral_gaussianExponential_mul (t : ℝ) (u v : E) :
    ∫ g, gaussianExponential t g u * gaussianExponential t g v ∂stdGaussian E =
      Real.exp (t ^ 2 * ⟪u, v⟫) := by
  simp only [gaussianExponential_mul, integral_mul_const,
    integral_gaussianExponential, one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Reflection can be moved from the fresh Gaussian to the signal. -/
theorem gaussianExponential_neg (t : ℝ) (g u : E) :
    gaussianExponential t (-g) u = gaussianExponential t g (-u) := by
  simp [gaussianExponential]

/-- Mehler averaging, with a general noise coefficient satisfying the rotation identity. -/
theorem integral_gaussianExponential_mehler (t ρ σ : ℝ)
    (hrotation : ρ ^ 2 + σ ^ 2 = 1) (g u : E) :
    ∫ h, gaussianExponential t (ρ • g + σ • h) u ∂stdGaussian E =
      gaussianExponential (t * ρ) g u := by
  have heq : (fun h => gaussianExponential t (ρ • g + σ • h) u) =
      fun h => Real.exp (t * ρ * ⟪u, g⟫ - t ^ 2 * ‖u‖ ^ 2 / 2) *
        Real.exp ((t * σ) * ⟪u, h⟫) := by
    funext h
    simp only [gaussianExponential, inner_add_right, real_inner_smul_right,
      ← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul, integral_exp_inner_stdGaussian, ← Real.exp_add]
  unfold gaussianExponential
  congr 1
  have hσ : σ ^ 2 = 1 - ρ ^ 2 := by linarith
  simp only [mul_pow, hσ]
  ring

/-- Even part of the likelihood in the Gaussian variable. -/
def gaussianExponentialEven (t : ℝ) (g u : E) : ℝ :=
  (gaussianExponential t g u + gaussianExponential t (-g) u) / 2

/-- Odd part of the likelihood in the Gaussian variable. -/
def gaussianExponentialOdd (t : ℝ) (g u : E) : ℝ :=
  (gaussianExponential t g u - gaussianExponential t (-g) u) / 2

/-- Pairwise even replica kernel, integrated over the actual Gaussian law. -/
theorem integral_gaussianExponentialEven_mul (t : ℝ) (u v : E) :
    ∫ g, gaussianExponentialEven t g u * gaussianExponentialEven t g v
      ∂stdGaussian E = Real.cosh (t ^ 2 * ⟪u, v⟫) := by
  have heq : (fun g => gaussianExponentialEven t g u * gaussianExponentialEven t g v) =
      fun g => ((gaussianExponential t g u * gaussianExponential t g v +
        gaussianExponential t g u * gaussianExponential t g (-v)) +
        (gaussianExponential t g (-u) * gaussianExponential t g v +
        gaussianExponential t g (-u) * gaussianExponential t g (-v))) / 4 := by
    funext g
    simp only [gaussianExponentialEven, gaussianExponential_neg]
    ring
  rw [heq, integral_div,
    integral_add (f := fun g => gaussianExponential t g u * gaussianExponential t g v +
      gaussianExponential t g u * gaussianExponential t g (-v))
      (g := fun g => gaussianExponential t g (-u) * gaussianExponential t g v +
      gaussianExponential t g (-u) * gaussianExponential t g (-v))
      ((integrable_gaussianExponential_mul t u v).add
      (integrable_gaussianExponential_mul t u (-v)))
      ((integrable_gaussianExponential_mul t (-u) v).add
      (integrable_gaussianExponential_mul t (-u) (-v))),
    integral_add (integrable_gaussianExponential_mul t u v)
      (integrable_gaussianExponential_mul t u (-v)),
    integral_add (integrable_gaussianExponential_mul t (-u) v)
      (integrable_gaussianExponential_mul t (-u) (-v))]
  simp only [integral_gaussianExponential_mul, inner_neg_left, inner_neg_right,
    neg_neg, mul_neg, Real.cosh_eq]
  ring

/-- Pairwise odd replica kernel, integrated over the actual Gaussian law. -/
theorem integral_gaussianExponentialOdd_mul (t : ℝ) (u v : E) :
    ∫ g, gaussianExponentialOdd t g u * gaussianExponentialOdd t g v
      ∂stdGaussian E = Real.sinh (t ^ 2 * ⟪u, v⟫) := by
  have heq : (fun g => gaussianExponentialOdd t g u * gaussianExponentialOdd t g v) =
      fun g => ((gaussianExponential t g u * gaussianExponential t g v -
        gaussianExponential t g u * gaussianExponential t g (-v)) -
        (gaussianExponential t g (-u) * gaussianExponential t g v -
        gaussianExponential t g (-u) * gaussianExponential t g (-v))) / 4 := by
    funext g
    simp only [gaussianExponentialOdd, gaussianExponential_neg]
    ring
  rw [heq, integral_div,
    integral_sub (f := fun g => gaussianExponential t g u * gaussianExponential t g v -
      gaussianExponential t g u * gaussianExponential t g (-v))
      (g := fun g => gaussianExponential t g (-u) * gaussianExponential t g v -
      gaussianExponential t g (-u) * gaussianExponential t g (-v))
      ((integrable_gaussianExponential_mul t u v).sub
      (integrable_gaussianExponential_mul t u (-v)))
      ((integrable_gaussianExponential_mul t (-u) v).sub
      (integrable_gaussianExponential_mul t (-u) (-v))),
    integral_sub (integrable_gaussianExponential_mul t u v)
      (integrable_gaussianExponential_mul t u (-v)),
    integral_sub (integrable_gaussianExponential_mul t (-u) v)
      (integrable_gaussianExponential_mul t (-u) (-v))]
  simp only [integral_gaussianExponential_mul, inner_neg_left, inner_neg_right,
    neg_neg, mul_neg, Real.sinh_eq]
  ring

section SecondMoments

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} (U : Ω → EuclideanSpace ℝ ι)

/-- The uncentered second-moment matrix; for a centered vector this is its covariance. -/
def secondMomentMatrix (i j : ι) : ℝ := ∫ ω, U ω i * U ω j ∂μ

/-- Squared Frobenius norm with no normalization or dimension factor. -/
def frobeniusSq (A : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

omit [MeasurableSpace Ω] in
/-- Exact coordinate expansion of the squared inner product. -/
theorem inner_sq_eq_sum (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ ^ 2 = ∑ i, ∑ j, (x i * x j) * (y i * y j) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, pow_two,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Gaussian-replica second moment as a squared covariance/Frobenius quantity.

This identity holds for any law with integrable coordinate products; no Gaussian
assumption is placed on the signal, and no dimension-dependent inequality is used.
-/
theorem integral_inner_sq_eq_frobeniusSq
    (hU : ∀ i j, Integrable (fun ω => U ω i * U ω j) μ) :
    ∫ ω, ∫ ω', ⟪U ω, U ω'⟫ ^ 2 ∂μ ∂μ = frobeniusSq (secondMomentMatrix (μ := μ) U) := by
  have hinner (x : EuclideanSpace ℝ ι) :
      ∫ ω, ⟪x, U ω⟫ ^ 2 ∂μ = ∑ i, ∑ j,
        (x i * x j) * secondMomentMatrix (μ := μ) U i j := by
    simp_rw [inner_sq_eq_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · simp only [integral_const_mul, secondMomentMatrix]
      · intro j _
        exact (hU i j).const_mul (x i * x j)
    · intro i _
      exact integrable_finsetSum _ fun j _ => (hU i j).const_mul (x i * x j)
  simp_rw [hinner]
  rw [integral_finsetSum]
  · unfold frobeniusSq
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_mul_const, secondMomentMatrix, pow_two]
    · intro j _
      exact (hU i j).mul_const _
  · intro i _
    exact integrable_finsetSum _ fun j _ => (hU i j).mul_const _

end SecondMoments

section FiniteReplicas

variable {κ F : Type*} [Fintype κ] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Finite signed vector-valued likelihood numerator. -/
def gaussianReplicaNumerator (t : ℝ) (w : κ → ℝ) (U : κ → E) (V : κ → F) (g : E) : F :=
  ∑ i, (w i * gaussianExponential t g (U i)) • V i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Finite expansion of a squared norm using pairwise inner products. -/
theorem norm_sq_sum_smul (a : κ → ℝ) (V : κ → F) :
    ‖∑ i, a i • V i‖ ^ 2 = ∑ i, ∑ j, (a i * a j) * ⟪V i, V j⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (V j) (V i)]
  ring

/-- The vector-valued replica identity for arbitrary finite signed weights. -/
theorem integral_norm_sq_gaussianReplicaNumerator (t : ℝ) (w : κ → ℝ)
    (U : κ → E) (V : κ → F) :
    ∫ g, ‖gaussianReplicaNumerator t w U V g‖ ^ 2 ∂stdGaussian E =
      ∑ i, ∑ j, (w i * w j) * ⟪V i, V j⟫ *
        Real.exp (t ^ 2 * ⟪U i, U j⟫) := by
  have heq (g : E) : ‖gaussianReplicaNumerator t w U V g‖ ^ 2 =
      ∑ i, ∑ j, ((w i * w j) * ⟪V i, V j⟫) *
        (gaussianExponential t g (U i) * gaussianExponential t g (U j)) := by
    rw [gaussianReplicaNumerator, norm_sq_sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [heq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul, integral_gaussianExponential_mul]
    · intro j _
      exact (integrable_gaussianExponential_mul t (U i) (U j)).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ =>
      (integrable_gaussianExponential_mul t (U i) (U j)).const_mul _

end FiniteReplicas

end SqrtDiffusion.Posterior
