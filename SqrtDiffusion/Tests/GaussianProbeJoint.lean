import SqrtDiffusion.Tests.GaussianProbeGeometry

/-! # Source joint Gaussian moment and trace accuracy on one actual probe array -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

def gaussianProbeMomentSq (A : Matrix ι ι ℝ) (N : ℕ) (g : Fin N → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, ‖Posterior.gaussianMatrixLinearMap (ι := ι) A (g j)‖ ^ 2

omit [DecidableEq ι] in
theorem gaussianProbeMomentSq_nonneg (A : Matrix ι ι ℝ) (N : ℕ) (g : Fin N → E) :
    0 ≤ gaussianProbeMomentSq A N g := by
  unfold gaussianProbeMomentSq
  positivity

theorem gaussianArrayQuadratic_square_eq_momentSq (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (N : ℕ) (g : Fin N → E) :
    gaussianArrayQuadratic (A ^ 2 : Matrix ι ι ℝ) N g = gaussianProbeMomentSq A N g := by
  unfold gaussianArrayQuadratic gaussianProbeMomentSq
  simp_rw [gaussianMatrix_square_quadratic A hA]

/-- The source's two exact Gaussian estimates hold jointly before any test decision. -/
theorem gaussian_probe_joint_accuracy (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (N : ℕ) (hN : 0 < N) :
    (Measure.pi (fun _ : Fin N => stdGaussian E)) {g |
      gaussianProbeMomentSq A N g < Posterior.frobeniusSq (ι := ι) A / 2 ∨
      13 * Posterior.frobeniusSq (ι := ι) A / 8 < gaussianProbeMomentSq A N g ∨
      4 * Real.sqrt (Posterior.frobeniusSq (ι := ι) A) <
        |gaussianArrayQuadratic A N g - Matrix.trace A|} ≤
      ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / 16)) := by
  let F := Real.sqrt (Posterior.frobeniusSq (ι := ι) A)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hFrob : 0 ≤ Posterior.frobeniusSq (ι := ι) A :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hF2 : F ^ 2 = Posterior.frobeniusSq (ι := ι) A := Real.sq_sqrt hFrob
  have hs : Real.sqrt ((N : ℝ) / 16 / N) = 1 / 4 := by
    rw [show (N : ℝ) / 16 / N = 1 / 16 by field_simp]
    rw [show (1 : ℝ) / 16 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have ht : Real.sqrt ((N : ℝ) / N) = 1 := by rw [div_self hn.ne', Real.sqrt_one]
  have hterm (B : Matrix ι ι ℝ) : 2 * ‖Posterior.gaussianMatrixLinearMap (ι := ι) B‖ * ((N : ℝ) / 16) / N =
      ‖Posterior.gaussianMatrixLinearMap (ι := ι) B‖ / 8 := by field_simp; ring
  have hterm1 : 2 * ‖Posterior.gaussianMatrixLinearMap (ι := ι) A‖ * (N : ℝ) / N =
      2 * ‖Posterior.gaussianMatrixLinearMap (ι := ι) A‖ := by field_simp
  let Bnorm : Set (Fin N → E) := {g |
    gaussianArrayQuadratic (A ^ 2 : Matrix ι ι ℝ) N g - Matrix.trace (A ^ 2 : Matrix ι ι ℝ) <
      -2 * Real.sqrt (Posterior.frobeniusSq (ι := ι) (A ^ 2 : Matrix ι ι ℝ)) / 4 ∨
    2 * Real.sqrt (Posterior.frobeniusSq (ι := ι) (A ^ 2 : Matrix ι ι ℝ)) / 4 +
      ‖Posterior.gaussianMatrixLinearMap (ι := ι) (A ^ 2 : Matrix ι ι ℝ)‖ / 8 <
        gaussianArrayQuadratic (A ^ 2 : Matrix ι ι ℝ) N g - Matrix.trace (A ^ 2 : Matrix ι ι ℝ)}
  let Btrace : Set (Fin N → E) := {g |
    gaussianArrayQuadratic A N g - Matrix.trace A < -2 * F ∨
    2 * F + 2 * ‖Posterior.gaussianMatrixLinearMap (ι := ι) A‖ <
      gaussianArrayQuadratic A N g - Matrix.trace A}
  have hnorm : (Measure.pi (fun _ : Fin N => stdGaussian E)) Bnorm ≤
      ENNReal.ofReal (2 * Real.exp (-(N : ℝ) / 16)) := by
    have h := gaussian_psd_quadratic_concentration (A ^ 2 : Matrix ι ι ℝ) (hA.pow 2) N hN ((N : ℝ) / 16) (by positivity)
    rw [hs, hterm] at h
    simpa only [Bnorm, mul_one_div, neg_div, mul_div_assoc] using h
  have htrace : (Measure.pi (fun _ : Fin N => stdGaussian E)) Btrace ≤
      ENNReal.ofReal (2 * Real.exp (-(N : ℝ))) := by
    have h := gaussian_psd_quadratic_concentration A hA N hN (N : ℝ) hn.le
    rw [ht, hterm1] at h
    simpa only [Btrace, mul_one, F] using h
  have hOp := gaussianMatrix_operatorNorm_le_frobenius A
  have hSqF := psd_square_frobenius_le A hA
  have hSqOp := psd_square_operatorNorm_le A hA
  have hinc : {g | gaussianProbeMomentSq A N g < Posterior.frobeniusSq (ι := ι) A / 2 ∨
      13 * Posterior.frobeniusSq (ι := ι) A / 8 < gaussianProbeMomentSq A N g ∨
      4 * F < |gaussianArrayQuadratic A N g - Matrix.trace A|} ⊆ Bnorm ∪ Btrace := by
    intro g hg
    rcases hg with hl | hu | htr
    · left; left
      rw [gaussianArrayQuadratic_square_eq_momentSq A hA.isHermitian,
        trace_matrix_square_eq_frobeniusSq A hA.isHermitian]
      nlinarith
    · left; right
      rw [gaussianArrayQuadratic_square_eq_momentSq A hA.isHermitian,
        trace_matrix_square_eq_frobeniusSq A hA.isHermitian]
      nlinarith
    · right
      dsimp [Btrace]
      rcases lt_abs.mp htr with hh | hh
      · right
        dsimp [F] at *
        linarith
      · left
        linarith
  apply (measure_mono hinc).trans ((measure_union_le _ _).trans ((add_le_add hnorm htrace).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-(N : ℝ)) ≤ Real.exp (-(N : ℝ) / 16) := Real.exp_le_exp.mpr (by linarith)
  linarith

omit [DecidableEq ι] in
/-- The weaker source square-root sandwich follows from the same exact moment event. -/
theorem gaussian_probe_moment_sqrt_bounds (A : Matrix ι ι ℝ) (N : ℕ) (g : Fin N → E)
    (hlo : Posterior.frobeniusSq (ι := ι) A / 2 ≤ gaussianProbeMomentSq A N g)
    (hup : gaussianProbeMomentSq A N g ≤ 13 * Posterior.frobeniusSq (ι := ι) A / 8) :
    Real.sqrt (Posterior.frobeniusSq (ι := ι) A) / 2 ≤ Real.sqrt (gaussianProbeMomentSq A N g) ∧
      Real.sqrt (gaussianProbeMomentSq A N g) ≤ 2 * Real.sqrt (Posterior.frobeniusSq (ι := ι) A) := by
  have hfrob : 0 ≤ Posterior.frobeniusSq (ι := ι) A :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hF := Real.sqrt_nonneg (Posterior.frobeniusSq (ι := ι) A)
  have hF2 := Real.sq_sqrt hfrob
  have hM := Real.sqrt_nonneg (gaussianProbeMomentSq A N g)
  have hM2 := Real.sq_sqrt (gaussianProbeMomentSq_nonneg A N g)
  constructor <;> nlinarith

end SqrtDiffusion.Tests
