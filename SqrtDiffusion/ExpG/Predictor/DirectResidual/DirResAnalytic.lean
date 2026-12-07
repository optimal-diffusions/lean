import SqrtDiffusion.Predictor.DirectResidual.DirResAnalytic
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Bounds
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Covariance
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Guards
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Package
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Startup
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-!
# `hanal` of `lem:residual-validation` for the computed coarse candidate (T5 item 8, part 2)

The extension `R̂ = Î f - ζ̂` of `DirResExtension` is complex differentiable on a neighbourhood of `E_{ρ_J}(I_q)` and
bounded there by `V = e^{c_ρ}(6 + 2 log N) B + 2 √(128 C(2) Q L) + 2 E_c`.

* `dirRes_residual_analytic`: `AnalyticOnBernsteinEllipse` with guards `hc`, `heps` as explicit hypotheses;
* `dirRes_hanal`: the packaged `hanal` (extension property and analyticity);
* `dirRes_hanal_of_scale`: the packaged `hanal` at the direct coarse parameter scale (`CoarseTrajectoryScale`),
  `(L, D, Q, δ) = (12 L, 16 d₁, coarseTrajectoryQ, δ)`, with `hc`, `heps` discharged from `h² E_c² ≤ b^{-3}`.

No acceptance statement, no cache or test accuracy and no nodal bound is proved here: `PositiveTrajectoryTested`,
the cache error and `B` are hypotheses.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.DirRes
variable {ϑ : ℝ}
open Posterior Predictor

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Main

variable {N : ℕ} (hN : 0 < N) {s h Cstar cρ : ℝ} {z mhat : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}
  {L D Q δ Ec B : ℝ}

/-- **Analyticity and explicit bound of the residual of the computed candidate on `E_{ρ_J}(I_q)`.**
`ρ_J = 1 + c_ρ/(N+1)` with `0 ≤ c_ρ ≤ (N+1)/20`, `C_* ≥ 32`, `3h ≤ log 2`.  Assume the genuine posterior tests of
the `2J²` computed auxiliary points of the update (`hT`), the cache error (`hmhat`), the guards `hc`, `heps`, and a
bound `B` for the centered nodal data of the update on the panel `q` (`hB`).  Then `R̂` is complex differentiable on an
open neighbourhood of `E_{ρ_J}(I_q)` and `‖R̂‖ ≤ e^{c_ρ}(6 + 2 log N) B + 2 √(128 C(2) Q L) + 2 E_c` there. -/
theorem dirRes_residual_analytic (q : Fin (N + 1)) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ) (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat
        (dirResCoeff hN s h mhat F previous)) L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15))
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget ϑ L D Q δ Ec / ((4*ϑ/15))) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q)
    (hB : ∀ j : Fin (N + 1), ‖dirResData hN s h mhat F previous q j‖ ≤ B) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h q.castSucc)
      (directCoarseEndpoint (N + 1) s h q.succ) (rhoJ cρ (N + 1))
      (Real.exp cρ * ((6 + 2 * Real.log N) * B) +
        2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) + 2 * Ec)
      (dirResResidual prior hN s h mhat F previous Cstar (rhoJ cρ (N + 1)) z q) := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hBc : ‖fun j => realEuclideanComplexification (dirResData hN s h mhat F previous q j)‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hB0).mpr fun j => by
      simpa using hB j
  have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
  apply AnalyticOnBernsteinEllipse.of_filled_bound hr.1
    (isOpen_directComputedOpen prior (N + 1) s h Cstar _ z mhat
      (dirResCoeff hN s h mhat F previous) q hT.theta_pos.le hT.exp_start)
    (((differentiable_dirResPiece hN s h mhat F previous q).differentiableOn).sub
      (differentiableOn_directComputedFieldHat prior (N + 1) s h Cstar _ z mhat
        (dirResCoeff hN s h mhat F previous) q hT.theta_pos.le hT.exp_start))
  · rw [joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_directComputedOpen prior (N + 1) s h Cstar _ z mhat
      (dirResCoeff hN s h mhat F previous) q (by omega) hh h3 hC hr.1 hr.2 hT hmhat hc
  · intro u hu
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
    have hpiece : ‖dirResPiece hN s h mhat F previous q u‖ ≤
        Real.exp cρ * ((6 + 2 * Real.log N) * B) := by
      refine (norm_lobattoInterpolateC_rhoJ_le_log hN hab hc0 hu _).trans ?_
      have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
      gcongr
    have hfield := directComputedFieldHat_norm_le prior (by omega : N + 1 ≠ 0) q hh h3 hr.1 hr.2 hC
      hT hmhat hc heps hu
    exact (norm_sub_le _ _).trans (add_le_add hpiece hfield) |>.trans_eq (by ring)

/-- **`hanal` of `residual_validation_sound_directCoarseMesh` for the computed candidate.**  There is
`g : ℂ → ℂ^ι` with `g(t) = d - m_t(Z^P(t))` for every one-sided derivative `d` of the complexified computed
candidate within `I_q` at `t ∈ I_q`, which is `AnalyticOnBernsteinEllipse` on `E_{ρ_J}(I_q)` with bound `V`. -/
theorem dirRes_hanal (q : Fin (N + 1)) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ) (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat
        (dirResCoeff hN s h mhat F previous)) L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15))
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget ϑ L D Q δ Ec / ((4*ϑ/15))) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q)
    (hB : ∀ j : Fin (N + 1), ‖dirResData hN s h mhat F previous q j‖ ≤ B) :
    ∃ g : ℂ → EuclideanSpace ℂ ι,
      (∀ t ∈ directCoarsePanel (N + 1) s h q, ∀ d : EuclideanSpace ℂ ι,
        HasDerivWithinAt (dirResZp hN s h mhat F previous z) d (directCoarsePanel (N + 1) s h q) t →
        g (t : ℂ) = d - retainedTrajCMfield prior t (dirResZp hN s h mhat F previous z t)) ∧
      AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) (rhoJ cρ (N + 1))
        (Real.exp cρ * ((6 + 2 * Real.log N) * B) +
          2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) + 2 * Ec) g := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  exact ⟨dirResResidual prior hN s h mhat F previous Cstar (rhoJ cρ (N + 1)) z q,
    fun t ht d hd => dirResResidual_eq_derivative prior hN s h mhat F previous Cstar _ z hh h3
      (by linarith) hr.1 hr.2 q ht hd,
    dirRes_residual_analytic prior hN q hh h3 hC hc0 hc1 hT hmhat hc heps hB⟩

end Main

section Scale

variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
  (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)
  {z mhat : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}
  {δ Ec B : ℝ}

include p in
/-- **`hanal` at the direct coarse parameter scale**: the guards are discharged from the constants-only structure
`CoarseTrajectoryScale` and the cache margin `h² E_c² ≤ b^{-3}`.  The tests are
`PositiveTrajectoryTested` with `(12 L, 16 d₁, coarseTrajectoryQ, δ)` and `δ ≤ coarseTrajectoryDelta`, as in
`directComputed_neighborhood_of_scale`. -/
theorem dirRes_hanal_of_scale (q : Fin (N + 1)) (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ Parameters.coarseTrajectoryDelta (N + 1) b h L Cstar)
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat
        (dirResCoeff hN s h mhat F previous)) (12 * L) (16 * d1)
      (Parameters.coarseTrajectoryQ (N + 1) b) δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hB : ∀ j : Fin (N + 1), ‖dirResData hN s h mhat F previous q j‖ ≤ B) :
    ∃ g : ℂ → EuclideanSpace ℂ ι,
      (∀ t ∈ directCoarsePanel (N + 1) s h q, ∀ d : EuclideanSpace ℂ ι,
        HasDerivWithinAt (dirResZp hN s h mhat F previous z) d (directCoarsePanel (N + 1) s h q) t →
        g (t : ℂ) = d - retainedTrajCMfield prior t (dirResZp hN s h mhat F previous z t)) ∧
      AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) (rhoJ cρ (N + 1))
        (Real.exp cρ * ((6 + 2 * Real.log N) * B) +
          2 * Real.sqrt (128 * interpolationRemainderConstant 2 *
            Parameters.coarseTrajectoryQ (N + 1) b * (12 * L)) + 2 * Ec) g :=
  dirRes_hanal prior hN q p.step_pos p.computed_three_h_le_log_two hC hc0 hc1 hT hmhat
    (p.computed_tilt_guard hδ0 hδ hEc) (p.computed_epsilon_sq_guard hδ0 hδ hEc) hB

end Scale

end SqrtDiffusion.RhoJ.ExpG

