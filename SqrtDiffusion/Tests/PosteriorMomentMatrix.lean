import SqrtDiffusion.Tests.CovarianceIdealEvent
import SqrtDiffusion.Posterior.PositiveSecondMoment

/-! # Actual fixed-base posterior second-moment certificates

The matrix is the actual covariance plus the actual mean-offset outer product.
Its source moments and positivity are proved from the Gaussian posterior.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def meanOffsetMatrix (ζ : E) : Matrix ι ι ℝ := fun i j => ζ i * ζ j

theorem meanOffsetMatrix_posSemidef (ζ : E) : (meanOffsetMatrix ζ).PosSemidef := by
  change (Matrix.vecMulVec (ζ : ι → ℝ) (ζ : ι → ℝ)).PosSemidef
  simpa only [Pi.star_apply, star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (ζ : ι → ℝ)

theorem frobenius_meanOffsetMatrix (ζ : E) :
    Real.sqrt (Posterior.frobeniusSq (meanOffsetMatrix ζ)) = ‖ζ‖ ^ 2 := by
  unfold meanOffsetMatrix
  rw [Posterior.frobeniusSq_real_rank_one]
  rw [show ‖ζ‖ ^ 4 = (‖ζ‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

theorem frobeniusSq_add_meanOffsetMatrix (sigma : Matrix ι ι ℝ) (ζ : E) :
    Posterior.frobeniusSq (sigma + meanOffsetMatrix ζ) =
      Posterior.frobeniusSq sigma + 2 * (∑ i, ∑ j, sigma i j * (ζ i * ζ j)) + ‖ζ‖ ^ 4 := by
  have he : Posterior.frobeniusSq (sigma + meanOffsetMatrix ζ) =
      Posterior.frobeniusSq sigma + 2 * (∑ i, ∑ j, sigma i j * (ζ i * ζ j)) +
        Posterior.frobeniusSq (meanOffsetMatrix ζ) := by
    change (∑ i, ∑ j, (sigma i j + ζ i * ζ j) ^ 2) =
      (∑ i, ∑ j, sigma i j ^ 2) + 2 * (∑ i, ∑ j, sigma i j * (ζ i * ζ j)) +
        ∑ i, ∑ j, (ζ i * ζ j) ^ 2
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [he]
  unfold meanOffsetMatrix
  rw [Posterior.frobeniusSq_real_rank_one]

theorem psd_pairing_meanOffsetMatrix_nonneg (sigma : Matrix ι ι ℝ) (hsigma : sigma.PosSemidef) (ζ : E) :
    0 ≤ ∑ i, ∑ j, sigma i j * (ζ i * ζ j) := by
  have h := hsigma.dotProduct_mulVec_nonneg (ζ : ι → ℝ)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem psd_frobenius_meanOffset_bounds (sigma : Matrix ι ι ℝ) (hsigma : sigma.PosSemidef) (ζ : E) :
    Real.sqrt (Posterior.frobeniusSq sigma) ≤ Real.sqrt (Posterior.frobeniusSq (sigma + meanOffsetMatrix ζ)) ∧
      ‖ζ‖ ^ 2 ≤ Real.sqrt (Posterior.frobeniusSq (sigma + meanOffsetMatrix ζ)) ∧
      Real.sqrt (Posterior.frobeniusSq (sigma + meanOffsetMatrix ζ)) ≤
        Real.sqrt (Posterior.frobeniusSq sigma) + ‖ζ‖ ^ 2 := by
  have hp := psd_pairing_meanOffsetMatrix_nonneg sigma hsigma ζ
  have hsigma0 : 0 ≤ Posterior.frobeniusSq sigma := by unfold Posterior.frobeniusSq; positivity
  have hζ0 : 0 ≤ ‖ζ‖ ^ 4 := by positivity
  have hcov : Posterior.frobeniusSq sigma ≤ Posterior.frobeniusSq (sigma + meanOffsetMatrix ζ) := by
    rw [frobeniusSq_add_meanOffsetMatrix]
    linarith
  have hmean : ‖ζ‖ ^ 4 ≤ Posterior.frobeniusSq (sigma + meanOffsetMatrix ζ) := by
    rw [frobeniusSq_add_meanOffsetMatrix]
    linarith
  refine ⟨Real.sqrt_le_sqrt hcov, ?_, ?_⟩
  · have h := Real.sqrt_le_sqrt hmean
    rw [show ‖ζ‖ ^ 4 = (‖ζ‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] at h
    exact h
  · change Real.sqrt (Posterior.frobeniusSq (fun i j => sigma i j + meanOffsetMatrix ζ i j)) ≤ _
    simpa only [frobenius_meanOffsetMatrix] using Posterior.sqrt_frobeniusSq_add_le sigma (meanOffsetMatrix ζ)

def testedBaseMean (prior : Measure E) [IsProbabilityMeasure prior] (s v : ℝ) (x : E) : E :=
  v⁻¹ • Channel.posteriorMean prior (s + Real.log v) x

def testedMeanOffset (prior : Measure E) [IsProbabilityMeasure prior] (s v : ℝ) (z x : E) : E :=
  testedBaseMean prior s v x - Channel.posteriorMean prior s z

def testedBaseCovariance (prior : Measure E) [IsProbabilityMeasure prior] (s v : ℝ) (x : E) : Matrix ι ι ℝ :=
  (v⁻¹) ^ 2 • Posterior.channelCovarianceMatrix prior (s + Real.log v) x

def testedSecondMomentMatrix (prior : Measure E) [IsProbabilityMeasure prior] (s v : ℝ) (z x : E) : Matrix ι ι ℝ :=
  testedBaseCovariance prior s v x + meanOffsetMatrix (testedMeanOffset prior s v z x)

theorem testedSecondMomentMatrix_posSemidef (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z x : E) : (testedSecondMomentMatrix prior s v z x).PosSemidef :=
  ((channelCovarianceMatrix_posSemidef prior _ x).smul (sq_nonneg v⁻¹)).add (meanOffsetMatrix_posSemidef _)

theorem testedSecondMomentMatrix_certificates (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z x : E) :
    Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) ≤
      Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z x)) ∧
    ‖testedMeanOffset prior s v z x‖ ^ 2 ≤
      Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z x)) ∧
    Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z x)) ≤
      Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) + ‖testedMeanOffset prior s v z x‖ ^ 2 :=
  psd_frobenius_meanOffset_bounds _ ((channelCovarianceMatrix_posSemidef prior _ x).smul (sq_nonneg v⁻¹)) _

theorem gaussianMatrixLinearMap_add (A B : Matrix ι ι ℝ) (g : E) :
    Posterior.gaussianMatrixLinearMap (A + B) g =
      Posterior.gaussianMatrixLinearMap A g + Posterior.gaussianMatrixLinearMap B g := by
  ext i
  simp only [PiLp.add_apply]
  rw [Posterior.gaussianMatrixLinearMap_apply (A + B) g i,
    Posterior.gaussianMatrixLinearMap_apply A g i, Posterior.gaussianMatrixLinearMap_apply B g i]
  have he : WithLp.toLp 2 ((A + B) i) = WithLp.toLp 2 (A i) + WithLp.toLp 2 (B i) := rfl
  rw [he, inner_add_left]

theorem gaussianMatrixLinearMap_smul (r : ℝ) (A : Matrix ι ι ℝ) (g : E) :
    Posterior.gaussianMatrixLinearMap (r • A) g = r • Posterior.gaussianMatrixLinearMap A g := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [Posterior.gaussianMatrixLinearMap_apply (r • A) g i, Posterior.gaussianMatrixLinearMap_apply A g i]
  have he : WithLp.toLp 2 ((r • A) i) = r • WithLp.toLp 2 (A i) := rfl
  rw [he, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]

theorem gaussianMatrixLinearMap_meanOffsetMatrix (ζ g : E) :
    Posterior.gaussianMatrixLinearMap (meanOffsetMatrix ζ) g = ⟪ζ, g⟫ • ζ := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [Posterior.gaussianMatrixLinearMap_apply (meanOffsetMatrix ζ) g i]
  have he : WithLp.toLp 2 (meanOffsetMatrix ζ i) = ζ i • ζ := rfl
  rw [he, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- Actual second-moment map, with exactly the source scale and offset. -/
theorem testedSecondMomentMatrix_apply (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z x g : E) :
    Posterior.gaussianMatrixLinearMap (testedSecondMomentMatrix prior s v z x) g =
      (v⁻¹) ^ 2 • Channel.posteriorCovariance prior (s + Real.log v) x g +
        ⟪testedMeanOffset prior s v z x, g⟫ • testedMeanOffset prior s v z x := by
  let C : Matrix ι ι ℝ := Posterior.channelCovarianceMatrix prior (s + Real.log v) x
  let ζ := testedMeanOffset prior s v z x
  calc
    _ = Posterior.gaussianMatrixLinearMap ((v⁻¹) ^ 2 • C : Matrix ι ι ℝ) g +
        Posterior.gaussianMatrixLinearMap (meanOffsetMatrix ζ) g :=
      gaussianMatrixLinearMap_add _ _ g
    _ = (v⁻¹) ^ 2 • Posterior.gaussianMatrixLinearMap C g + ⟪ζ, g⟫ • ζ :=
      congrArg₂ (fun x y : E => x + y) (gaussianMatrixLinearMap_smul _ C g)
        (gaussianMatrixLinearMap_meanOffsetMatrix ζ g)
    _ = _ := by rw [gaussianMatrixLinearMap_channelCovariance prior _ x g]

set_option maxHeartbeats 1000000 in
theorem frobenius_testedBaseCovariance (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (x : E) :
    Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) =
      (v⁻¹) ^ 2 * Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) := by
  change Real.sqrt (Posterior.frobeniusSq (fun i j => (v⁻¹) ^ 2 *
    Posterior.channelCovarianceMatrix prior (s + Real.log v) x i j)) = _
  rw [Posterior.sqrt_frobeniusSq_const_mul, abs_of_nonneg (sq_nonneg _)]

/-- Source scale range turns a second-moment certificate into an actual covariance certificate. -/
theorem channelCovariance_frobenius_le_four_testedSecondMoment (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (z x : E) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) ≤
      4 * Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z x)) := by
  have hv : v ≠ 0 := by linarith
  have heq : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) =
      v ^ 2 * Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) := by
    rw [frobenius_testedBaseCovariance, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, one_mul]
  rw [heq]
  exact mul_le_mul (by nlinarith : v ^ 2 ≤ 4)
    (testedSecondMomentMatrix_certificates prior s v z x).1 (Real.sqrt_nonneg _) (by norm_num)

end SqrtDiffusion.Tests
