import SqrtDiffusion.Predictor.DirectResidual.DirResCoarse
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseStartupResidual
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
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResAnalytic
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResStartup

/-!
# Residual validation for the computed coarse candidate (T5 item 8, part 4): soundness

`lem:coarse-residual`, direct construction: an accepted residual validation of the computed candidate
`U = directCoarseUpdate … m̂ F previous` (for `F = F' K`, `previous = dirApproxCoarsePicard … K` this is
`dirApproxCoarsePicard … (K+1)`) at tolerance `ε` gives `‖Ż^P(t) - m_t(Z^P(t))‖ ≤ ε` for every panel `I_q`, every
one-sided derivative within `I_q`, and every two-sided derivative on `[s, s+h]`.

* `dirRes_coarse_sound_of_hanal`: from `hanal` (the analytic extension on each `E_{ρ_J}(I_q)`) and `hstart`
  (the startup bound) as hypotheses, in terms of the *real* candidate and *real* stored arrays (the complexification
  into `ℂ^ι` of `residual_validation_sound_directCoarseMesh` is carried out inside);
* `dirRes_coarse_sound`: the same with `hanal` supplied by `dirRes_hanal_of_scale` and `hstart` by
  `dirRes_startup_hstart`.

Inputs that stay explicit: `PositiveTrajectoryTested` at the computed auxiliary points, the cache error `E_c` and the
margin `h² E_c² ≤ b^{-3}`, the nodal data bound `B`, the startup radius conditions, the nodal estimate errors at the
validation nodes, and acceptance.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.DirRes
variable {ϑ : ℝ}
open Posterior Predictor Algorithm.Execution

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Transport

variable {N : ℕ} (hN : 0 < N) (s h : ℝ) (mhat : EuclideanSpace ℝ ι)
  (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (previous : ℝ → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι)

end Transport

section Sound

variable {N Nv : ℕ} (hN : 0 < N) (hNv : 0 < Nv) {s h : ℝ} {mhat z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}
  {cρ Cgrid CL Cest ε Vb εest : ℝ}

end Sound

section Scale

variable {N Nv : ℕ} (hN : 0 < N) (hNv : 0 < Nv) {b d1 h L Cstar s : ℝ}
  (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)
  {mhat z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}
  {cρ Cgrid CL Cest ε Vb εest δ Ec B D : ℝ}

include p in
/-- **Lemma `lem:coarse-residual`, soundness, at the direct coarse parameter scale.**

Let `U = directCoarseUpdate … m̂ F previous` be the computed final update of the direct coarse step.  Assume

* the genuine posterior tests of its `2J²` computed auxiliary points (`PositiveTrajectoryTested` with
  `(12 L, 16 d₁, coarseTrajectoryQ, δ)`, `δ ≤ coarseTrajectoryDelta`), the cache error `‖m̂ - m_s(z)‖ ≤ E_c` with the
  margin `h² E_c² ≤ b^{-3}`, and the bound `B` on the centered nodal data of the update;
* the startup conditions: the exponential moment at the starting point and the radius conditions (as in
  `dirRes_startup_hstart`), with the startup bound at most `ε`;
* `V ≥ e^{c_ρ}(6 + 2 log N) B + 2 √(128 C(2) Q 12 L) + 2 E_c`, `J_val = Nv + 1` large enough
  (`hgrid`, `eq:val-grid`), nodal estimate errors `ε_est ≤ ε/(C_est log J_val)` at the validation nodes of the
  candidate, and acceptance of the residual test.

Then `‖Ż^P(t) - m_t(Z^P(t))‖ ≤ ε` on every panel (every derivative within the panel, so both one-sided values at
shared endpoints) and `‖R‖ ≤ ε` at every point of `[s, s+h]` where `Z^P` is differentiable. -/
theorem dirRes_coarse_sound (hh : 0 < h) (hC : 32 ≤ Cstar) (hcρ : 0 < cρ) (hcρ1 : cρ ≤ 1)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hε : 0 < ε)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Parameters.coarseTrajectoryDelta (N + 1) b h L Cstar)
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat
        (dirResCoeff hN s h mhat F previous)) (12 * L) (16 * d1)
      (Parameters.coarseTrajectoryQ (N + 1) b) δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hB : ∀ q j, ‖dirResData hN s h mhat F previous q j‖ ≤ B)
    -- startup
    (hD : 1 ≤ D) (hDmom : PosteriorExpMoment prior s z (ϑ) D)
    (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (ϑ) / D)
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤
      eulerTiltCommonRadius (ϑ) / Real.sqrt D)
    (hεstart : Real.exp (directCoarseStartup (N + 1) h) * Ec +
      coarseStartupMeanConstant ϑ * directCoarseStartup (N + 1) h * D * Real.sqrt D +
        (1152/ϑ) * ((Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec) * D ≤ ε)
    -- validation
    (hVb : Real.exp cρ * ((6 + 2 * Real.log N) * B) +
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 *
        Parameters.coarseTrajectoryQ (N + 1) b * (12 * L)) + 2 * Ec ≤ Vb)
    (hCg : 48 / cρ ≤ Cgrid) (hCL : 1 ≤ CL * Real.log ((Nv : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hgrid : Cgrid * ((N + 1 : ℕ) : ℝ) * Real.log (2 + Cgrid * ((N + 1 : ℕ) : ℝ) * Vb / ε) ≤
      (Nv : ℝ) + 1)
    (hest : εest ≤ ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (dZ mval : Fin (N + 1) → Fin (Nv + 1) → EuclideanSpace ℝ ι)
    (hdZ : ∀ q j, HasDerivWithinAt
      (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous) (dZ q j)
      (directCoarsePanel (N + 1) s h q)
      (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j))
    (hmval : ∀ q j, ‖mval q j - Channel.posteriorMean prior
        (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
        (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous
          (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εest)
    (haccept : ResidualTestAccepts CL ε Nv dZ mval) :
    (∀ q : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h q, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous) d
        (directCoarsePanel (N + 1) s h q) t →
      ‖d - Channel.posteriorMean prior t
        (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous t)‖ ≤ ε) ∧
    (∀ t ∈ Icc s (s + h), ∀ d : EuclideanSpace ℝ ι,
      HasDerivAt (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous) d t →
      ‖d - Channel.posteriorMean prior t
        (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous t)‖ ≤ ε) := by
  have hVb0 : 0 ≤ Vb := by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
    have hE0 : 0 ≤ Ec := (norm_nonneg _).trans hmhat
    have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    refine le_trans ?_ hVb
    positivity
  refine dirRes_coarse_sound_of_hanal prior hN hNv hh hcρ hcρ1 hε hVb0 hCg hCL hCest hgrid hest
    (fun q => ?_) ?_ dZ mval hdZ hmval haccept
  · obtain ⟨g, hg, hA⟩ := dirRes_hanal_of_scale prior hN p q hC hcρ.le hc1 hδ0 hδ hT hmhat hEc
      (fun j => hB q j)
    refine ⟨g, hg, ?_⟩
    obtain ⟨U, hU, hd, hs, hb⟩ := hA
    exact ⟨U, hU, hd, hs, fun z hz => (hb z hz).trans hVb⟩
  · exact dirRes_startup_hstart prior hN s h mhat F previous z hh p.theta_pos hD ht hΔ hmhat hDmom hεstart

end Scale

end SqrtDiffusion.RhoJ.ExpG

