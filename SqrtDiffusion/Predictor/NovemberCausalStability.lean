import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Deterministic interpolation perturbation and prefix absorption for the November
causal predictor. The square-node operator bound and the local polynomial fit
are inputs, not re-proved; the path estimate must come from integration of the
actual cellwise trajectory. No posterior or stochastic uniformity is assumed
to follow from these algebraic lemmas.
-/
open scoped BigOperators
noncomputable section

namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine-rescaled interpolation fit transfers the exact nodal-data fit
to the noisy fit without amplifying the perturbation by the number of nodes. -/
theorem cell_velocity_error {r : ℕ}
    (b : Fin (r + 1) → ℝ) (data exactData : Fin (r + 1) → E)
    (exactVelocity : E) {B D fit : ℝ} (hD : 0 ≤ D)
    (hweight : (∑ j, |b j|) ≤ B)
    (hdata : ∀ j, ‖data j - exactData j‖ ≤ D)
    (hfit : ‖(∑ j, b j • exactData j) - exactVelocity‖ ≤ fit) :
    ‖(∑ j, b j • data j) - exactVelocity‖ ≤ B * D + fit := by
  have hdiff :
      (∑ j, b j • (data j - exactData j)) =
        (∑ j, b j • data j) - ∑ j, b j • exactData j := by
    simp only [smul_sub, Finset.sum_sub_distrib]
  have hnorm : ‖∑ j, b j • (data j - exactData j)‖ ≤ B * D := by
    calc
      _ ≤ ∑ j, ‖b j • (data j - exactData j)‖ :=
        norm_sum_le Finset.univ _
      _ ≤ ∑ j, |b j| * D := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [norm_smul, Real.norm_eq_abs] using
          mul_le_mul_of_nonneg_left (hdata j) (abs_nonneg (b j))
      _ = (∑ j, |b j|) * D := by rw [Finset.sum_mul]
      _ ≤ B * D := mul_le_mul_of_nonneg_right hweight hD
  have hsplit :
      (∑ j, b j • data j) - exactVelocity =
        (∑ j, b j • (data j - exactData j)) +
          ((∑ j, b j • exactData j) - exactVelocity) := by
    rw [hdiff]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hnorm hfit)

/-- Uniform prefix absorption. The inequality `hintegrated` is the result
of integrating the startup estimate and the completed cells for this prefix.
The statement makes no use of later query answers. -/
theorem absorb_prefix_error
    {t H tStart L C A ν err : ℝ}
    (htH : t ≤ H)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (herr : 0 ≤ err)
    (hshort : C * L * H ≤ 1 / 2)
    (hintegrated : err ≤ C * (min t tStart * A + t * ν) + (C * L * t) * err) :
    err ≤ 2 * C * (min t tStart * A + t * ν) := by
  have hp : C * L * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left htH (mul_nonneg hC hL)).trans hshort
  have hp' : (C * L * t) * err ≤ (1 / 2) * err :=
    mul_le_mul_of_nonneg_right hp herr
  linarith

/-- Convert the abstract integrated inequality into explicit position and
post-startup velocity tolerances. The analytic bounds are taken as inputs. -/
theorem prefix_position_and_velocity
    {t H tStart L C A ν err velocity : ℝ}
    (htH : t ≤ H)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (herr : 0 ≤ err)
    (hshort : C * L * H ≤ 1 / 2)
    (hintegrated : err ≤ C * (min t tStart * A + t * ν) + (C * L * t) * err)
    (hvelocity : velocity ≤ C * L * err + C * ν) :
    err ≤ 2 * C * (min t tStart * A + t * ν) ∧
      velocity ≤ C * L * (2 * C * (min t tStart * A + t * ν)) + C * ν := by
  have he := absorb_prefix_error htH hL hC herr hshort hintegrated
  exact ⟨he, hvelocity.trans (add_le_add
    (mul_le_mul_of_nonneg_left he (mul_nonneg hC hL)) le_rfl)⟩

end SqrtDiffusion.Predictor.NovemberCausal
