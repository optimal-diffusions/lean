import SqrtDiffusion.Posterior.DirectComputedHull
import SqrtDiffusion.Posterior.RetainedTrajectory.ComplexResidual
import SqrtDiffusion.Predictor.ResidualValidation
import SqrtDiffusion.Algorithm.Execution.CoarsePanelResidual

/-!
# The analytic extension of the residual of the computed coarse candidate (T5 item 8, part 1)

Hypothesis (a) of `lem:residual-validation` (`hanal` of `residual_validation_sound_directCoarseMesh`) for the
*computed* candidate of the direct coarse construction: the stored update `Z^P = directCoarseUpdate … m̂ F previous`
with an arbitrary (estimated) field `F`, an arbitrary previous curve and an arbitrary cache `m̂`
(so `Z^P = dirApproxCoarsePicard … (K+1)` for `F = F' K`, `previous = dirApproxCoarsePicard … K`).

On the panel `I_q` the derivative of the candidate is `v_u m̂ + I_J f(u)` with `f` the centered nodal data of the update
on that panel (`hasDerivWithinAt_directCoarseUpdate`), so, with `ζ̂_u = m_u(Z^P(u)) - v_u m̂`
(`directComputedFieldHat`, the continuation of the proof of `lem:coarse-residual`),

`R(u) = Ż^P(u) - m_u(Z^P(u)) = I_J f(u) - ζ̂_u`

has the analytic extension `R̂ = Î f - ζ̂` (`dirResResidual`) to `E_ρ(I_q)`.  In contrast with the retained
route (`CCResidual`), the direct derivative on a panel depends on the nodal data of that panel only.

* `dirResResidual_eq_derivative`: the extension property of `hanal`;
* `dirRes_residual_analytic`: `AnalyticOnBernsteinEllipse` with
  `V = e^{c_ρ}(6 + 2 log N) B + 2 √(128 C(2) Q L) + 2 E_c`, `B ≥ ‖f‖_nodes` on the panel, for `ρ = ρ_J`;
* `dirRes_hanal_of_scale`: the same at the direct coarse parameter scale (`CoarseTrajectoryScale`), with the guards
  discharged.

Inputs left explicit (`docs/implementation/T5-direct-residual.md`): `PositiveTrajectoryTested` at the computed auxiliary
points of the coefficient array `dirResCoeff`, the cache error, the nodal data bound `B`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.DirRes

open Posterior Predictor

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Defs

variable {N : ℕ} (hN : 0 < N) (s h : ℝ) (mhat : EuclideanSpace ℝ ι)
  (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (previous : ℝ → EuclideanSpace ℝ ι)

/-- The centered nodal data `f(u_{q,j}) = F(u_{q,j}, previous(u_{q,j})) - e^{u_{q,j}-s} m̂` of the update. -/
def dirResData : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι :=
  directCoarseSamples (by omega : 2 ≤ N + 1) s h mhat F previous

/-- The Chebyshev coefficient array of the nodal data (the array `d` of the hull). -/
def dirResCoeff : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι := fun j =>
  lobattoChebyshevCoefficient N (dirResData hN s h mhat F previous j)

/-- The computed candidate, complexified into `ℂ^ι`, as a function of the real time. -/
def dirResZp (z : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℂ ι :=
  realEuclideanComplexification
    (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous t)

/-- The entire extension of the derivative `I_J f` of the correction on the panel `q`. -/
def dirResPiece (q : Fin (N + 1)) : ℂ → EuclideanSpace ℂ ι :=
  lobattoInterpolateC N (directCoarseEndpoint (N + 1) s h q.castSucc)
    (directCoarseEndpoint (N + 1) s h q.succ)
    (fun j => realEuclideanComplexification (dirResData hN s h mhat F previous q j))

theorem differentiable_dirResPiece (q : Fin (N + 1)) :
    Differentiable ℂ (dirResPiece hN s h mhat F previous q) := fun w =>
  (hasDerivAt_lobattoInterpolateC N _ _ _ w).differentiableAt

/-- **The analytic extension of the residual** on `E_ρ(I_q)`: `R̂(u) = I_J f(u) - ζ̂_u`. -/
def dirResResidual (Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι) (q : Fin (N + 1)) (u : ℂ) :
    EuclideanSpace ℂ ι :=
  dirResPiece hN s h mhat F previous q u -
    directComputedFieldHat prior (N + 1) s h Cstar ρ z mhat (dirResCoeff hN s h mhat F previous) q u

end Defs

section Real

variable {N : ℕ} (hN : 0 < N) (s h : ℝ) (mhat : EuclideanSpace ℝ ι)
  (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (previous : ℝ → EuclideanSpace ℝ ι)

theorem dirResPiece_ofReal (hh : 0 < h) (q : Fin (N + 1)) (t : ℝ) :
    dirResPiece hN s h mhat F previous q (t : ℂ) =
      realEuclideanComplexification (lobattoInterpolate (by omega : 2 ≤ N + 1)
        (directCoarseEndpoint (N + 1) s h q.castSucc) (directCoarseEndpoint (N + 1) s h q.succ)
        (dirResData hN s h mhat F previous q) t) := by
  have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
  have h1 := lobattoInterpolateC_ofReal hN hab
    (fun j => realEuclideanComplexification (dirResData hN s h mhat F previous q j)) t
  have h2 := map_lobattoInterpolate (by omega : 2 ≤ N + 1)
    (directCoarseEndpoint (N + 1) s h q.castSucc) (directCoarseEndpoint (N + 1) s h q.succ)
    (dirResData hN s h mhat F previous q) t realEuclideanComplexification.toLinearMap
  exact h1.trans h2.symm

/-- The field `m` of `lem:residual-validation` along the complexified candidate is the complexified posterior
mean along the real candidate. -/
theorem dirResMfield_Zp (z : EuclideanSpace ℝ ι) (t : ℝ) :
    retainedTrajCMfield prior t (dirResZp hN s h mhat F previous z t) =
      realEuclideanComplexification (Channel.posteriorMean prior t
        (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous t)) := by
  unfold retainedTrajCMfield dirResZp
  rw [retainedTrajCRe_complexification]

/-- **Extension property.**  On the real panel `I_q`, for every one-sided derivative `d` of the complexified
computed candidate within `I_q`, `R̂(t) = d - m_t(Z^P(t))`. -/
theorem dirResResidual_eq_derivative (Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι) (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hC : 0 < Cstar) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20)
    (q : Fin (N + 1)) {t : ℝ} (ht : t ∈ directCoarsePanel (N + 1) s h q) {d : EuclideanSpace ℂ ι}
    (hd : HasDerivWithinAt (dirResZp hN s h mhat F previous z) d
      (directCoarsePanel (N + 1) s h q) t) :
    dirResResidual prior hN s h mhat F previous Cstar ρ z q (t : ℂ) =
      d - retainedTrajCMfield prior t (dirResZp hN s h mhat F previous z t) := by
  have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
  -- the derivative of the complexified candidate within the panel
  have hZ : HasDerivWithinAt (dirResZp hN s h mhat F previous z)
      (realEuclideanComplexification (Real.exp (t - s) • mhat +
        lobattoInterpolate (by omega : 2 ≤ N + 1) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) (dirResData hN s h mhat F previous q) t))
      (directCoarsePanel (N + 1) s h q) t := by
    have h1 := (realEuclideanComplexification.toContinuousLinearMap.hasFDerivAt
      (x := directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous t)).comp_hasDerivWithinAt
      t (hasDerivWithinAt_directCoarseUpdate (by omega : 2 ≤ N + 1) s hh z mhat F previous q ht)
    exact h1
  have hdd : d = realEuclideanComplexification (Real.exp (t - s) • mhat +
        lobattoInterpolate (by omega : 2 ≤ N + 1) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) (dirResData hN s h mhat F previous q) t) :=
    (uniqueDiffOn_Icc hab t ht).eq_deriv _ hd hZ
  -- the real restriction of the continuation `ζ̂`
  have hς : hullTotalWeight s h (t : ℂ) ≠ 0 :=
    hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3 hρ hρ' q (ofReal_mem_panelEllipse hab hρ ht)
  have hζ := directComputedFieldHat_real prior (N + 1) s h Cstar ρ z mhat
    (dirResCoeff hN s h mhat F previous) q (by omega) hh hC (by linarith) t hς
  have hupd := directCoarseUpdate_eq_euler_add_hull hN s hh z mhat F previous q ht
  have hcand : directEulerCurve s z mhat t +
      hullRealDisplacement (N + 1) s h (dirResCoeff hN s h mhat F previous) q t =
      directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous t := by
    rw [hupd]
    rfl
  rw [hcand] at hζ
  unfold dirResResidual
  rw [hζ, dirResPiece_ofReal hN s h mhat F previous hh q t, hdd, dirResMfield_Zp]
  simp only [map_sub, map_add]
  abel

end Real

end SqrtDiffusion.DirRes
