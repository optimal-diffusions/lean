import SqrtDiffusion.Posterior.RetainedTrajectory.LinearForms
import SqrtDiffusion.Predictor.Retained.Jacobian
import SqrtDiffusion.Posterior.PairJeffreys
import SqrtDiffusion.Channel.CovarianceDerivative

/-!
# The canonical retained exact-score iterates and their starting-point derivatives (Track B)

The exact-score comparison construction of `sec:approximate-exact-comparison` replaces
`m̂^{est}(Z_u^{[k]})` by `m_u(Z_u^{[k]})` and `m̂_s^{cache}` by `m_s(z)` in the retained Picard update
(`retainedPicard` with the exact posterior mean `Channel.posteriorMean` as field and cache
`m_s(z)`).  The iterates `Z^{[k],⋆}` depend only on the starting point `z`.  This module defines

* `retainedCmpPicard`, `retainedCmpJacobian`: the iterates and their Jacobians (`D_zZ^{[k]}`), with
  the genuine Fréchet derivative (`hasFDerivAt_retainedCmpPicard`);
* `retainedCmpField`, `retainedCmpFieldDeriv`: the mean offset
  `ζ_u = m_u(Z_u^{[k]}) − e^{u−s} m_s` and `D_zζ_u = C_u(Z_u^{[k]}) D_zZ_u^{[k]} − e^{u−s} C_s`;
* `retainedCmpNodalField(Deriv)`: their values at the nodes `u_{ι,j}` (the centered nodal data of the
  update `Z^{[k+1]}`: `retainedNodalData … = retainedCmpNodalField …`);
* `retainedCmpPerturbation(Deriv)`: `Z^{[k]}_u − Z^E(u)` and its derivative; for `k+1` they are
  `𝒰` applied to the nodal field (resp. its derivative);
* `retainedCmpNodalOperator`: the retained scheme as a `NodalOperator` with the **log-free**
  constant `4 Λ e^h`, and the log-free operator-norm Jacobian bound.
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace SqrtDiffusion.RetainedComparison

open SqrtDiffusion.Predictor SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)

/-- The exact-score retained iterate `Z^{[k],⋆}_u(z)` (cache `m_s(z)`, field `m_u`). -/
def retainedCmpPicard (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  retainedPicard hN s x z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k u

/-- The Jacobian `D_zZ^{[k],⋆}_u(z)` (recurrence `eq:picard-jacobian-update`). -/
def retainedCmpJacobian (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  retainedJacobian hN s x z (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) k u

theorem hasFDerivAt_retainedCmpPicard (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ)
    (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (retainedCmpPicard prior hN s x k u) (retainedCmpJacobian prior hN s x k u z) z :=
  hasFDerivAt_retainedPicard hN s x z _ _ (Channel.hasFDerivAt_posteriorMean prior hp s z)
    (fun _ _ => Channel.hasFDerivAt_posteriorMean prior hp _ _) k u

theorem continuous_retainedCmpPicard (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ) :
    Continuous (retainedCmpPicard prior hN s x k u) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hasFDerivAt_retainedCmpPicard prior hN s x hp k u z).continuousAt

theorem measurable_retainedCmpPicard (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ) :
    Measurable (retainedCmpPicard prior hN s x k u) :=
  (continuous_retainedCmpPicard prior hN s x hp k u).measurable

theorem retainedCmpPicard_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    retainedCmpPicard prior hN s x 0 u z = eulerMap prior s (u - s) z := rfl

theorem retainedCmpJacobian_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    retainedCmpJacobian prior hN s x 0 u z = eulerJacobian prior s (u - s) z := rfl

/-- The mean offset `ζ_u^{[k]}(z) = m_u(Z_u^{[k],⋆}(z)) − e^{u−s} m_s(z)`. -/
def retainedCmpField (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  channelMeanOffset prior s t (retainedCmpPicard prior hN s x k t) z

/-- Its Fréchet derivative `D_zζ_u = C_u(Z_u^{[k]}) D_zZ_u^{[k]} − e^{u−s} C_s`. -/
def retainedCmpFieldDeriv (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Channel.posteriorCovariance prior t (retainedCmpPicard prior hN s x k t z)).comp
      (retainedCmpJacobian prior hN s x k t z) -
    Real.exp (t - s) • Channel.posteriorCovariance prior s z

theorem hasFDerivAt_retainedCmpField (hp : MemLp id 2 prior) (k : ℕ) (t : ℝ)
    (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (retainedCmpField prior hN s x k t) (retainedCmpFieldDeriv prior hN s x k t z) z :=
  hasFDerivAt_channelMeanOffset prior hp s t (hasFDerivAt_retainedCmpPicard prior hN s x hp k t z)

/-- The centered nodal data of the update `Z^{[k+1]}` at the starting point `z`:
`f(u_{ι,j}) = m_{u_{ι,j}}(Z^{[k]}_{u_{ι,j}}) − e^{u_{ι,j}−s} m_s(z)`. -/
def retainedCmpNodalField (k : ℕ) (z : EuclideanSpace ℝ ι) :
    Fin M → Fin (N + 1) → EuclideanSpace ℝ ι :=
  fun i j => retainedCmpField prior hN s x k (retainedNode hN x i j) z

/-- The derivatives of the centered nodal data. -/
def retainedCmpNodalFieldDeriv (k : ℕ) (z : EuclideanSpace ℝ ι) :
    Fin M → Fin (N + 1) → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  fun i j => retainedCmpFieldDeriv prior hN s x k (retainedNode hN x i j) z

/-- The centered nodal data of the stored retained iteration with exact scores
(`retainedNodalData`) is the nodal field `retainedCmpNodalField`. -/
theorem retainedNodalData_eq_retainedCmpNodalField (k : ℕ) (z : EuclideanSpace ℝ ι) :
    retainedNodalData hN s x (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
        (retainedPicard hN s x z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k) =
      retainedCmpNodalField prior hN s x k z := rfl

/-- `Z^{[k]}_u − Z^E(u)`. -/
def retainedCmpPerturbation (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  retainedCmpPicard prior hN s x k u z - eulerMap prior s (u - s) z

/-- `D_zZ^{[k]}_u − D_zZ^E(u)`. -/
def retainedCmpPerturbationDeriv (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  retainedCmpJacobian prior hN s x k u z - eulerJacobian prior s (u - s) z

theorem retainedCmpPicard_eq_euler_add (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    retainedCmpPicard prior hN s x k u z =
      eulerMap prior s (u - s) z + retainedCmpPerturbation prior hN s x k u z := by
  unfold retainedCmpPerturbation; abel

theorem hasFDerivAt_retainedCmpPerturbation (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ)
    (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (retainedCmpPerturbation prior hN s x k u)
      (retainedCmpPerturbationDeriv prior hN s x k u z) z :=
  (hasFDerivAt_retainedCmpPicard prior hN s x hp k u z).sub
    (hasFDerivAt_eulerMap prior hp s (u - s) z)

theorem retainedCmpPerturbation_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    retainedCmpPerturbation prior hN s x 0 u z = 0 := sub_self _

theorem retainedCmpPerturbationDeriv_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    retainedCmpPerturbationDeriv prior hN s x 0 u z = 0 := sub_self _

/-- **The next perturbation is `𝒰` of the nodal field**: `Z^{[k+1]}_u − Z^E(u) = (𝒰 ζ^{[k]})(u)`. -/
theorem retainedCmpPerturbation_succ (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    retainedCmpPerturbation prior hN s x (k + 1) u z =
      retainedCorrection hN s x (retainedCmpNodalField prior hN s x k z) u := by
  unfold retainedCmpPerturbation retainedCmpPicard eulerMap
  rw [retainedPicard_succ]
  simp only [directEulerCurve]
  rw [add_sub_cancel_left]
  rfl

/-- **The next Jacobian perturbation is `𝒰` of the derivative of the nodal field**
(`eq:picard-jacobian-update`). -/
theorem retainedCmpPerturbationDeriv_succ (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    retainedCmpPerturbationDeriv prior hN s x (k + 1) u z =
      retainedCorrection hN s x (retainedCmpNodalFieldDeriv prior hN s x k z) u := by
  have h := retainedJacobian_succ hN s x z (Channel.posteriorMean prior)
    (Channel.posteriorCovariance prior) k u
  unfold retainedCmpPerturbationDeriv retainedCmpJacobian eulerJacobian
  rw [show retainedJacobian hN s x z (Channel.posteriorMean prior)
      (Channel.posteriorCovariance prior) (k + 1) u -
      (ContinuousLinearMap.id ℝ _ + (Real.exp (u - s) - 1) • Channel.posteriorCovariance prior s z) =
      (retainedJacobian hN s x z (Channel.posteriorMean prior)
        (Channel.posteriorCovariance prior) (k + 1) u - 1) -
      (Real.exp (u - s) - 1) • Channel.posteriorCovariance prior s z by
    rw [sub_add_eq_sub_sub]; rfl, h, add_sub_cancel_left]
  rfl

end SqrtDiffusion.RetainedComparison
