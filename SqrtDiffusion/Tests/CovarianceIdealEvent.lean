import SqrtDiffusion.Tests.GaussianProbeJoint
import SqrtDiffusion.Tests.CovarianceProbe

/-! # Moment-only ideal covariance-probe event

This uses the actual PSD matrix-square concentration, rather than the joint
moment-and-trace union. The exponent count constant is exactly sixteen.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

omit [DecidableEq ι] in
/-- The actual normalized posterior covariance matrix is positive semidefinite. -/
theorem channelCovarianceMatrix_posSemidef (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x : E) : Matrix.PosSemidef (Posterior.channelCovarianceMatrix prior u x) := by
  let A : Matrix ι ι ℝ := Posterior.channelCovarianceMatrix prior u x
  change A.PosSemidef
  have hsym : A.IsHermitian := by
    change A.conjTranspose = A
    ext i j
    change A j i = A i j
    dsimp [A]
    rw [Posterior.channelCovarianceMatrix_eq_secondMomentMatrix]
    unfold Posterior.secondMomentMatrix
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym
  intro v
  have hn := Channel.posteriorCovariance_nonneg prior u x (WithLp.toLp 2 v)
  have hmap : Posterior.gaussianMatrixLinearMap (ι := ι) A (WithLp.toLp 2 v) =
      Channel.posteriorCovariance prior u x (WithLp.toLp 2 v) :=
    gaussianMatrixLinearMap_channelCovariance prior u x (WithLp.toLp 2 v)
  rw [← hmap, gaussianMatrixLinearMap_eq_mulVec A, EuclideanSpace.inner_eq_star_dotProduct] at hn
  simpa only [WithLp.ofLp_toLp, Pi.star_apply, star_trivial] using hn

/-- Moment-only empirical half/double bound, including zero covariance. -/
theorem gaussian_probe_moment_half_double (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (J : ℕ) (hJ : 0 < J) :
    (Measure.pi (fun _ : Fin J => stdGaussian E)) {g |
      gaussianProbeMomentSq A J g < Posterior.frobeniusSq (ι := ι) A / 2 ∨
      2 * Posterior.frobeniusSq (ι := ι) A < gaussianProbeMomentSq A J g} ≤
      ENNReal.ofReal (2 * Real.exp (-(J : ℝ) / 16)) := by
  have hn : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hs : Real.sqrt ((J : ℝ) / 16 / J) = 1 / 4 := by
    rw [show (J : ℝ) / 16 / J = 1 / 16 by field_simp]
    rw [show (1 : ℝ) / 16 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hterm (B : Matrix ι ι ℝ) : 2 * ‖Posterior.gaussianMatrixLinearMap (ι := ι) B‖ * ((J : ℝ) / 16) / J =
      ‖Posterior.gaussianMatrixLinearMap (ι := ι) B‖ / 8 := by field_simp; ring
  have h := gaussian_psd_quadratic_concentration (A ^ 2 : Matrix ι ι ℝ) (hA.pow 2)
    J hJ ((J : ℝ) / 16) (by positivity)
  rw [hs, hterm] at h
  have hF := psd_square_frobenius_le A hA
  have hOp := psd_square_operatorNorm_le A hA
  have hnonneg : 0 ≤ Posterior.frobeniusSq (ι := ι) A := by unfold Posterior.frobeniusSq; positivity
  have hinc : {g | gaussianProbeMomentSq A J g < Posterior.frobeniusSq (ι := ι) A / 2 ∨
      2 * Posterior.frobeniusSq (ι := ι) A < gaussianProbeMomentSq A J g} ⊆
      {g | gaussianArrayQuadratic (A ^ 2 : Matrix ι ι ℝ) J g - Matrix.trace (A ^ 2 : Matrix ι ι ℝ) <
          -2 * Real.sqrt (Posterior.frobeniusSq (ι := ι) (A ^ 2 : Matrix ι ι ℝ)) * (1 / 4) ∨
        2 * Real.sqrt (Posterior.frobeniusSq (ι := ι) (A ^ 2 : Matrix ι ι ℝ)) * (1 / 4) +
          ‖Posterior.gaussianMatrixLinearMap (ι := ι) (A ^ 2 : Matrix ι ι ℝ)‖ / 8 <
          gaussianArrayQuadratic (A ^ 2 : Matrix ι ι ℝ) J g - Matrix.trace (A ^ 2 : Matrix ι ι ℝ)} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [gaussianArrayQuadratic_square_eq_momentSq A hA.isHermitian,
      trace_matrix_square_eq_frobeniusSq A hA.isHermitian]
    rcases hg with hl | hu
    · left
      nlinarith
    · right
      nlinarith
  simpa only [neg_div] using (measure_mono hinc).trans h

end SqrtDiffusion.Tests
