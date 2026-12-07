import SqrtDiffusion.Posterior.EulerTiltExponent
import SqrtDiffusion.Posterior.WeightedCovarianceControl
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Complex covariance acting on a vector

The matrix action is bilinear, with no conjugation of the input vector.
Coordinate moment integrability justifies all vector integrals, and the exact
Frobenius bound introduces no dimension factor. This file makes no derivative claim.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- The bilinear action of a complex matrix on a complex Euclidean vector. -/
def complexMatrixAction (M : ι → ι → ℂ) (A : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => ∑ j, M i j * A j)

@[simp] theorem complexMatrixAction_apply (M : ι → ι → ℂ)
    (A : EuclideanSpace ℂ ι) (i : ι) :
    complexMatrixAction M A i = ∑ j, M i j * A j := rfl

theorem complexMatrixAction_add (M : ι → ι → ℂ) (A B : EuclideanSpace ℂ ι) :
    complexMatrixAction M (A + B) = complexMatrixAction M A + complexMatrixAction M B := by
  ext i
  simp [complexMatrixAction, mul_add, Finset.sum_add_distrib]

theorem complexMatrixAction_smul (M : ι → ι → ℂ) (a : ℂ) (A : EuclideanSpace ℂ ι) :
    complexMatrixAction M (a • A) = a • complexMatrixAction M A := by
  ext i
  simp [complexMatrixAction, Finset.mul_sum, mul_left_comm]

/-- Exact Frobenius operator control, without a dimension factor. -/
theorem norm_complexMatrixAction_le (M : ι → ι → ℂ) (A : EuclideanSpace ℂ ι) :
    ‖complexMatrixAction M A‖ ≤ complexFrobeniusNorm M * ‖A‖ := by
  have hrow (i : ι) : ‖∑ j, M i j * A j‖ ≤ ‖WithLp.toLp 2 (M i)‖ * ‖A‖ := by
    have heq : (∑ j, M i j * A j) =
        inner ℂ (conjugateEuclideanVector (WithLp.toLp 2 (M i))) A := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, conjugateEuclideanVector,
        dotProduct, mul_comm]
    rw [heq]
    simpa only [norm_conjugateEuclideanVector] using
      norm_inner_le_norm (conjugateEuclideanVector (WithLp.toLp 2 (M i))) A
  have hn : 0 ≤ complexFrobeniusSq M := by unfold complexFrobeniusSq; positivity
  have hsq : ‖complexMatrixAction M A‖ ^ 2 ≤ complexFrobeniusSq M * ‖A‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [complexMatrixAction_apply]
    calc
      _ ≤ ∑ i, ‖WithLp.toLp 2 (M i)‖ ^ 2 * ‖A‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := sq_le_sq₀ (norm_nonneg (∑ j, M i j * A j))
          (show 0 ≤ ‖WithLp.toLp 2 (M i)‖ * ‖A‖ by positivity)
        simpa only [mul_pow] using h.mpr (hrow i)
      _ = _ := by simp only [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]; rfl
  have hs : (complexFrobeniusNorm M * ‖A‖) ^ 2 = complexFrobeniusSq M * ‖A‖ ^ 2 := by
    rw [mul_pow, complexFrobeniusNorm, Real.sq_sqrt hn]
  nlinarith [norm_nonneg (complexMatrixAction M A),
    show 0 ≤ complexFrobeniusNorm M * ‖A‖ by unfold complexFrobeniusNorm; positivity]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {H : Ω → ℂ} {U : Ω → EuclideanSpace ℝ ι} {M C : ℝ}

/-- Coordinate first moments give genuine integrability of the weighted vector. -/
theorem WeightedCovarianceControl.integrable_complexified_signal
    (hc : WeightedCovarianceControl μ H U M C) :
    Integrable (fun x => H x • realEuclideanComplexification (U x)) μ := by
  apply integrable_piLp_iff.mpr
  intro i
  simpa [realEuclideanComplexification] using hc.first i

/-- The directional scalar weight is integrable by the first moments. -/
theorem WeightedCovarianceControl.integrable_bilinearRealDot_mul
    (hc : WeightedCovarianceControl μ H U M C) (A : EuclideanSpace ℂ ι) :
    Integrable (fun x => complexBilinearRealDot A (U x) * H x) μ := by
  have heq (x : Ω) : complexBilinearRealDot A (U x) * H x =
      ∑ j, A j * (H x * (U x j : ℂ)) := by
    simp [complexBilinearRealDot, Finset.mul_sum, mul_comm, mul_left_comm]
  simp_rw [heq]
  exact integrable_finsetSum _ (fun j _ => (hc.first j).const_mul (A j))

/-- Second moments give genuine integrability of the directionally weighted vector. -/
theorem WeightedCovarianceControl.integrable_bilinearRealDot_smul
    (hc : WeightedCovarianceControl μ H U M C) (A : EuclideanSpace ℂ ι) :
    Integrable (fun x => complexBilinearRealDot A (U x) •
      (H x • realEuclideanComplexification (U x))) μ := by
  apply integrable_piLp_iff.mpr
  intro i
  have heq (x : Ω) :
      (complexBilinearRealDot A (U x) • (H x • realEuclideanComplexification (U x))) i =
        ∑ j, A j * (H x * ((U x i * U x j : ℝ) : ℂ)) := by
    change (∑ j, A j * (U x j : ℂ)) * (H x * (U x i : ℂ)) = _
    simp only [Finset.sum_mul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [heq]
  exact integrable_finsetSum _ (fun j _ => (hc.second i j).const_mul (A j))

/-- Projection of the genuine vector integral is the coordinate weighted mean. -/
theorem WeightedCovarianceControl.integral_complexified_signal_apply
    (hc : WeightedCovarianceControl μ H U M C) (i : ι) :
    (∫ x, H x • realEuclideanComplexification (U x) ∂μ) i = complexWeightedMean μ H U i := by
  rw [eval_integral_piLp hc.integrable_complexified_signal.eval_piLp]
  rfl

/-- Finite contraction of the scalar first moments. -/
theorem WeightedCovarianceControl.integral_bilinearRealDot_mul
    (hc : WeightedCovarianceControl μ H U M C) (A : EuclideanSpace ℂ ι) :
    (∫ x, complexBilinearRealDot A (U x) * H x ∂μ) =
      ∑ j, A j * complexWeightedMean μ H U j := by
  have heq (x : Ω) : complexBilinearRealDot A (U x) * H x =
      ∑ j, A j * (H x * (U x j : ℂ)) := by
    simp [complexBilinearRealDot, Finset.mul_sum, mul_comm, mul_left_comm]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun j _ => (hc.first j).const_mul (A j))]
  simp only [integral_const_mul, complexWeightedMean]

/-- Finite contraction of the genuine second-moment vector integral. -/
theorem WeightedCovarianceControl.integral_bilinearRealDot_smul_apply
    (hc : WeightedCovarianceControl μ H U M C) (A : EuclideanSpace ℂ ι) (i : ι) :
    (∫ x, complexBilinearRealDot A (U x) •
      (H x • realEuclideanComplexification (U x)) ∂μ) i =
        ∑ j, complexSecondMoment μ H U i j * A j := by
  rw [eval_integral_piLp (hc.integrable_bilinearRealDot_smul A).eval_piLp]
  have heq (x : Ω) :
      (complexBilinearRealDot A (U x) • (H x • realEuclideanComplexification (U x))) i =
        ∑ j, (H x * ((U x i * U x j : ℝ) : ℂ)) * A j := by
    change (∑ j, A j * (U x j : ℂ)) * (H x * (U x i : ℂ)) = _
    simp only [Finset.sum_mul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun j _ => (hc.second i j).mul_const (A j))]
  simp only [integral_mul_const, complexSecondMoment]

/-- The integral covariance expression is exactly the bilinear covariance matrix action. -/
theorem WeightedCovarianceControl.integral_covariance_eq_matrixAction
    (hc : WeightedCovarianceControl μ H U M C) (A : EuclideanSpace ℂ ι) :
    (∫ x, complexBilinearRealDot A (U x) •
        (H x • realEuclideanComplexification (U x)) ∂μ) -
      (∫ x, complexBilinearRealDot A (U x) * H x ∂μ) •
        (∫ x, H x • realEuclideanComplexification (U x) ∂μ) =
      complexMatrixAction (complexCenteredSecondMoment μ H U) A := by
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    hc.integral_complexified_signal_apply, hc.integral_bilinearRealDot_mul,
    hc.integral_bilinearRealDot_smul_apply, complexMatrixAction_apply]
  simp_rw [complexCenteredSecondMoment_eq_sub_rank_one H U hc.integrable hc.first
    hc.second hc.normalized, sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The covariance certificate controls its vector action with the same constant. -/
theorem WeightedCovarianceControl.norm_integral_covariance_le
    (hc : WeightedCovarianceControl μ H U M C) (A : EuclideanSpace ℂ ι) :
    ‖(∫ x, complexBilinearRealDot A (U x) •
        (H x • realEuclideanComplexification (U x)) ∂μ) -
      (∫ x, complexBilinearRealDot A (U x) * H x ∂μ) •
        (∫ x, H x • realEuclideanComplexification (U x) ∂μ)‖ ≤ C * ‖A‖ := by
  rw [hc.integral_covariance_eq_matrixAction]
  exact (norm_complexMatrixAction_le _ A).trans
    (mul_le_mul_of_nonneg_right hc.covariance (norm_nonneg A))

end SqrtDiffusion.Posterior
