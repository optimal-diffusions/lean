import SqrtDiffusion.Parameters.RetainedCalibrationMargins
import SqrtDiffusion.Predictor.ResidualValidation

/-! # The retained calibration discharges the numerical hypotheses of residual validation

`Predictor/ResidualValidation.lean` proves `lem:residual-validation` for an abstract candidate, with
the numerical hypotheses `hgrid` and `hest` (`eq:val-grid`) and the explicit constants
`0 < c_ρ ≤ 1`, `C_grid ≥ 48/c_ρ`, `C_est ≥ 16 C_L`.  Here they are *derived* for the retained
`ReferenceSchedule`, with `V = Ω_h`, `ε = ε_h`, `ε_est = K_est E_h`, `J_val = ⌈C₀𝔏₁²⌉` (so
`N = J_val - 1`), `J = ⌈C₀𝔏₁⌉`, the Bernstein-ellipse parameter `ρ_J = 1 + c_ρ/J`.

The analytic hypotheses (analytic extension of the residual to `E_{ρ_J}(I_ι)` bounded by `Ω_h`,
nodal estimate errors, one-sided derivatives, acceptance) stay hypotheses: they come from
`lem:propagation`, `lem:approx-estimates`, `lem:trajectory-neighborhood` (not in Lean yet).
The statement `retainedCal_residual_validation_sound` is the manuscript's use of
`lem:residual-validation` in the proof of `lem:coarse-residual` (line 5403).
-/
noncomputable section
namespace SqrtDiffusion.Parameters

namespace ReferenceSchedule
open SqrtDiffusion.Predictor Set
variable {c : Constants} {data : ProblemData}

theorem retainedCal_Jval_cast (p : ReferenceSchedule c data) :
    (((p.common.retainedCalJval - 1 : ℕ) : ℝ) + 1) = (p.common.retainedCalJval : ℝ) := by
  have h : 1 ≤ p.common.retainedCalJval := by have := p.common.retainedCal_two_le_Jval; omega
  have : (p.common.retainedCalJval - 1) + 1 = p.common.retainedCalJval := Nat.sub_add_cancel h
  exact_mod_cast this

/-- `1 ≤ C_L log J_val` for `C_L ≥ 1` (the manuscript's use of `eq:val-lebesgue`;
`C_L = 11` is admissible by `lagrangeFactor_lobatto_le_eleven_mul_log`). -/
theorem retainedCal_one_le_CL_mul_log (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) (hCL : 1 ≤ A.CL) :
    1 ≤ A.CL * Real.log (p.common.retainedCalJval : ℝ) := by
  have h1 := p.common.retainedCal_one_le_log_Jval A hc
  nlinarith

/-- The numerical hypotheses of `residual_validation_sound` (`N = J_val - 1`). -/
theorem retainedCal_residual_validation_numerics (p : ReferenceSchedule c data)
    (A : RetainedAnalysis) (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h)
    (hhi : h ≤ p.hC) :
    0 < p.common.retainedCalJval - 1 ∧ 0 < p.common.J ∧
      A.Cgrid * (p.common.J : ℝ) * Real.log (2 + A.Cgrid * (p.common.J : ℝ) *
        p.retainedCalOmega A.COmega h / p.epsilon h) ≤
        (((p.common.retainedCalJval - 1 : ℕ) : ℝ) + 1) ∧
      A.Kest * p.retainedCalE h ≤
        p.epsilon h / (A.Cest * Real.log (((p.common.retainedCalJval - 1 : ℕ) : ℝ) + 1)) := by
  rw [p.retainedCal_Jval_cast]
  refine ⟨by have := p.common.retainedCal_two_le_Jval; omega, p.common.J_pos,
    p.retainedCal_validation_node_margin A hc hh hhi, p.retainedCal_estimate_margin_div A hc h⟩

/-- **Soundness of the residual test for the retained schedule** (`lem:residual-validation`(a), used
in `lem:coarse-residual`): with `ρ_J = 1 + c_ρ/J`, `V = Ω_h`, `ε = ε_h`, the estimates
`|m̂_j - m_{u_j}(Z^P(u_j))| ≤ K_est E_h` at the validation nodes of the `J_val = ⌈C₀𝔏₁²⌉`
Chebyshev--Lobatto nodes of every interpolation subinterval, and acceptance at tolerance `ε_h`,
give `‖d - m(Z^P)‖ ≤ (5/8) ε_h` for every one-sided derivative `d`.  The numerical hypotheses are
discharged by `retainedCal_residual_validation_numerics`; the others are the analytic inputs. -/
theorem retainedCal_residual_validation_sound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] {ι : Type*} (p : ReferenceSchedule c data)
    (A : RetainedAnalysis) (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC)
    (hCL : 1 ≤ A.CL * Real.log (p.common.retainedCalJval : ℝ))
    (a b : ι → ℝ) (hab : ∀ i, a i < b i) (Zp : ℝ → V) (mfield : ℝ → V → V)
    (hanal : ∀ i, ∃ g : ℂ → V,
      (∀ t ∈ Icc (a i) (b i), ∀ d : V, HasDerivWithinAt Zp d (Icc (a i) (b i)) t →
        g (t : ℂ) = d - mfield t (Zp t)) ∧
      AnalyticOnBernsteinEllipse (a i) (b i) (rhoJ A.cRho p.common.J)
        (p.retainedCalOmega A.COmega h) g)
    (dZ mhat : ι → Fin ((p.common.retainedCalJval - 1) + 1) → V)
    (hdZ : ∀ i j, HasDerivWithinAt Zp (dZ i j) (Icc (a i) (b i))
      (lobattoNode ((p.common.retainedCalJval - 1) + 1)
        (by have := p.common.retainedCal_two_le_Jval; omega) (a i) (b i) j))
    (hmhat : ∀ i j, ‖mhat i j - mfield (lobattoNode ((p.common.retainedCalJval - 1) + 1)
        (by have := p.common.retainedCal_two_le_Jval; omega) (a i) (b i) j)
      (Zp (lobattoNode ((p.common.retainedCalJval - 1) + 1)
        (by have := p.common.retainedCal_two_le_Jval; omega) (a i) (b i) j))‖ ≤
          A.Kest * p.retainedCalE h)
    (haccept : ResidualTestAccepts A.CL (p.epsilon h) (p.common.retainedCalJval - 1) dZ mhat) :
    ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ d : V, HasDerivWithinAt Zp d (Icc (a i) (b i)) t →
      ‖d - mfield t (Zp t)‖ ≤ 5 / 8 * p.epsilon h := by
  obtain ⟨hN, hJ, hgrid, hest⟩ := p.retainedCal_residual_validation_numerics A hc hh hhi
  have hCL' : 1 ≤ A.CL * Real.log (((p.common.retainedCalJval - 1 : ℕ) : ℝ) + 1) := by
    rw [p.retainedCal_Jval_cast]; exact hCL
  exact residual_validation_sound (N := p.common.retainedCalJval - 1) (J := p.common.J) hN hJ
    A.cRho_pos A.cRho_le_one (p.epsilon_pos h) (p.retainedCal_Omega_nonneg A.COmega h) A.Cgrid_ge
    hCL' A.Cest_ge hgrid hest a b hab Zp mfield hanal dZ mhat hdZ hmhat haccept

/-- The interpolation error of the grid condition is at most `ε_h/12`
(`validationInterpolationError_le` with the retained data). -/
theorem retainedCal_validationInterpolationError_le (p : ReferenceSchedule c data)
    (A : RetainedAnalysis) (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    validationInterpolationError (rhoJ A.cRho p.common.J) (p.retainedCalOmega A.COmega h)
        (validationDegree (p.common.retainedCalJval - 1)) ≤ p.epsilon h / 12 := by
  obtain ⟨-, hJ, hgrid, -⟩ := p.retainedCal_residual_validation_numerics A hc hh hhi
  exact validationInterpolationError_le (N := p.common.retainedCalJval - 1) (J := p.common.J) hJ
    A.cRho_pos A.cRho_le_one (p.epsilon_pos h) (p.retainedCal_Omega_nonneg A.COmega h) A.Cgrid_ge
    hgrid

end ReferenceSchedule
end SqrtDiffusion.Parameters
