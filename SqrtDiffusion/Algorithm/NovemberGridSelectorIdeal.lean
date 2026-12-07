import SqrtDiffusion.Algorithm.NovemberGridSelectorRMS
import SqrtDiffusion.Tests.GaussianProbeJoint

/-! The one-sided selector needs a tighter Gaussian RMS bracket than the older
half/double probe test. Use the checked quadratic concentration for C². -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

open SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

theorem idealBank_tight_tail (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (q : ℕ) (hq : 0 < q) :
    let F := Real.sqrt (Posterior.frobeniusSq A)
    probeLaw (ι := ι) q {g | F / 8 < |Real.sqrt (gaussianProbeMomentSq A q g) - F|} ≤
      ENNReal.ofReal (2 * Real.exp (-(q : ℝ) / 256)) := by
  dsimp only
  let C := Posterior.frobeniusSq A
  let F := Real.sqrt C
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hF2 : F ^ 2 = C := Real.sq_sqrt hC
  have hs : Real.sqrt ((q : ℝ) / 256 / q) = 1 / 16 := by
    rw [show (q : ℝ) / 256 / q = 1 / 256 by field_simp]
    rw [show (1 : ℝ) / 256 = (1 / 16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]
  have hterm (B : Matrix ι ι ℝ) : 2 * ‖Posterior.gaussianMatrixLinearMap B‖ * ((q : ℝ) / 256) / q =
      ‖Posterior.gaussianMatrixLinearMap B‖ / 128 := by field_simp; ring
  let Bad : Set (Fin q → E) := {g |
    gaussianArrayQuadratic (A ^ 2 : Matrix ι ι ℝ) q g - Matrix.trace (A ^ 2 : Matrix ι ι ℝ) <
      -2 * Real.sqrt (Posterior.frobeniusSq (A ^ 2 : Matrix ι ι ℝ)) / 16 ∨
    2 * Real.sqrt (Posterior.frobeniusSq (A ^ 2 : Matrix ι ι ℝ)) / 16 +
      ‖Posterior.gaussianMatrixLinearMap (A ^ 2 : Matrix ι ι ℝ)‖ / 128 <
        gaussianArrayQuadratic (A ^ 2 : Matrix ι ι ℝ) q g - Matrix.trace (A ^ 2 : Matrix ι ι ℝ)}
  have hb : probeLaw (ι := ι) q Bad ≤ ENNReal.ofReal (2 * Real.exp (-(q : ℝ) / 256)) := by
    have h := gaussian_psd_quadratic_concentration (A ^ 2 : Matrix ι ι ℝ)
      (hA.pow 2) q hq ((q : ℝ) / 256) (by positivity)
    rw [hs, hterm] at h
    simpa only [probeLaw, Bad, mul_one_div, neg_div, mul_div_assoc] using h
  have hSqF := psd_square_frobenius_le A hA
  have hSqOp := psd_square_operatorNorm_le A hA
  refine (measure_mono ?_).trans hb
  intro g hg
  let M := gaussianProbeMomentSq A q g
  let H := Real.sqrt M
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hH2 : H ^ 2 = M := Real.sq_sqrt (gaussianProbeMomentSq_nonneg A q g)
  change F / 8 < |H - F| at hg
  rcases lt_abs.mp hg with hup | hlo
  · right
    rw [gaussianArrayQuadratic_square_eq_momentSq A hA.isHermitian,
      trace_matrix_square_eq_frobeniusSq A hA.isHermitian]
    change _ < M - C
    have hquad : (9 * F / 8) ^ 2 < H ^ 2 := pow_lt_pow_left₀ (by linarith) (by positivity) (by decide : 2 ≠ 0)
    nlinarith
  · left
    rw [gaussianArrayQuadratic_square_eq_momentSq A hA.isHermitian,
      trace_matrix_square_eq_frobeniusSq A hA.isHermitian]
    change M - C < _
    have hquad : H ^ 2 < (7 * F / 8) ^ 2 := pow_lt_pow_left₀ (by linarith) hH (by decide : 2 ≠ 0)
    nlinarith

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
