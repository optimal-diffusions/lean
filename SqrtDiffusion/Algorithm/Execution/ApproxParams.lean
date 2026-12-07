import SqrtDiffusion.Algorithm.Execution.ApproxRecords
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Constants of one approximate-score local step

The explicit numbers read by the local-step program of Appendix `sec:approximate-score-details`:
the precision `a = a_h`, the probe count `J_cov`, the number `K = K_Pic` of Picard iterations,
the validation count `J_val = Nval + 1`, the auxiliary-point constants `C_*` and `ρ_J`, and the
tolerances and test factors of Table `tab:approximate-local-tests` with the acceptance rule
`S ≤ κ ℓ` (`eq:acceptance-rule`).  Their values are fixed by the schedule `eq:schedule` and the
order of choice of Appendix `app:parameters`; the program does not read any other schedule symbol.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution

/-- The numbers of one coarse local step.  The critical values are `κcov L` (covariance),
`κmd √L` (mean displacement), `κmix ℓmix` (mixed-time Jeffreys), `κeq ℓeq` (equal-time Jeffreys) and
`κres ε` (residual validation, with `κres = 1 / (8 C_L log J_val)`). -/
structure ApproxStepParams where
  /-- precision `a_h` of every posterior mean estimate and probe -/
  a : ℝ
  /-- number `J_cov` of covariance probe pairs -/
  Jcov : ℕ
  /-- number `K_Pic` of Picard iterations -/
  K : ℕ
  /-- `J_val = Nval + 1` validation nodes per interpolation subinterval -/
  Nval : ℕ
  /-- auxiliary-point constant `C_*` -/
  Cstar : ℝ
  /-- auxiliary-point ellipse parameter `ρ_J = 1 + c_ρ / J` -/
  ρ : ℝ
  /-- covariance tolerance `L_h` -/
  L : ℝ
  κcov : ℝ
  κmd : ℝ
  /-- tolerance `𝔏₂⁻¹` of the mixed-time Jeffreys test -/
  ℓmix : ℝ
  κmix : ℝ
  /-- tolerance `𝔏₂⁻¹` of the equal-time Jeffreys test -/
  ℓeq : ℝ
  κeq : ℝ
  /-- residual tolerance `ε_h` -/
  ε : ℝ
  κres : ℝ

namespace ApproxStepParams

/-- Critical value of the covariance test. -/
def covCritical (P : ApproxStepParams) : ℝ := P.κcov * P.L
/-- Critical value of the mean displacement test, at tolerance `√L_h`. -/
def mdCritical (P : ApproxStepParams) : ℝ := P.κmd * Real.sqrt P.L
def mixCritical (P : ApproxStepParams) : ℝ := P.κmix * P.ℓmix
def eqCritical (P : ApproxStepParams) : ℝ := P.κeq * P.ℓeq
def resCritical (P : ApproxStepParams) : ℝ := P.κres * P.ε

end ApproxStepParams

/-- An auxiliary point `(ι, r, ±)` of a Picard update: subinterval, Chebyshev coefficient index
and sign (`0` for `+`, `1` for `-`). -/
abbrev ApproxAuxIndex (M N : ℕ) := Fin M × Fin (N + 1) × Fin 2

/-- The number `2 M J` of auxiliary points of one update. -/
def approxAuxCount (M N : ℕ) : ℕ := M * ((N + 1) * 2)

/-- The order in which the auxiliary points are tested: subinterval, then coefficient index,
then sign. -/
def approxAuxOrdinal (M N : ℕ) : ApproxAuxIndex M N ≃ Fin (approxAuxCount M N) :=
  (Equiv.prodCongr (Equiv.refl (Fin M)) finProdFinEquiv).trans finProdFinEquiv

/-- The sign `σ = ±1` of the auxiliary point. -/
def approxAuxSign (e : Fin 2) : ℝ := if e = 0 then 1 else -1

end SqrtDiffusion.Algorithm.Execution
