import SqrtDiffusion.Predictor.DirectResidual.DirResNodal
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
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResCoarse
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResStartup

/-!
# Nodal data bound and completeness transfer for the computed coarse candidate (T5 item 8, part 5)

* `dirRes_data_norm_le`, `dirRes_previous_centered_bound`, `dirRes_data_bound_of_previous`: the bound `B` of the
  centered nodal data `f = F(u_j, previous(u_j)) - e^{u_j-s} m̂` used by `dirRes_coarse_sound`
  (`lem:propagation(b)`: `‖f‖_nodes ≲ √(L_h/L_2) + E_h`).  It is the sum of the estimate error at the nodes and the
  bound `2 √(128 C(2) Q L) + 2 E_c` for `ζ̂ = m_u(previous(u)) - v_u m̂` along the *previous* iterate, which is the
  continuation `directComputedFieldHat` of the previous round's hull (its own tests are hypotheses).
* `dirRes_coarse_nodal_residual_transfer`: the transfer of the exact-score residual to the computed residual through
  `eq:picard-error-stability` (completeness argument of `lem:propagation`/`prop:predictor-certificate`(iii)):
  `‖R̂‖ ≤ r* + [e^h ε + Λ_I((1+e^h) ε + L D*)] + L D*` at every point of every panel, for every one-sided derivative.
* `dirRes_coarse_accepts`: completeness of the residual test for the computed candidate
  (`residual_validation_complete` in the real form).

The exact-score residual `r*` of the comparison candidate (`ρ_J`/`ρ_*` exact chain) is a hypothesis.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.DirRes
variable {ϑ : ℝ}
open Posterior Predictor Algorithm.Execution Algorithm.DirectApprox

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

end Data

section Previous

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} {s h Cstar ρ : ℝ} {z mhat : EuclideanSpace ℝ ι}
  {d' : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι} {L D Q δ Ec : ℝ}

/-- **Exact centered posterior mean along the previous iterate.**  If the previous iterate is, on the real panel
`I_q`, the computed Euler curve plus the hull displacement of a coefficient array `d'` whose computed auxiliary
points pass the genuine posterior tests, then `‖m_t(previous(t)) - e^{t-s} m̂‖ ≤ 2 √(128 C(2) Q L) + 2 E_c`
(`directComputedFieldHat_norm_le` on the real points of `E_ρ(I_q)`). -/
theorem dirRes_previous_centered_bound (q : Fin (N + 1)) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20)
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar ρ z mhat d') L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15))
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget ϑ L D Q δ Ec / ((4*ϑ/15))) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q)
    (previous : ℝ → EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ directCoarsePanel (N + 1) s h q)
    (hprev : previous t = directEulerCurve s z mhat t +
      hullRealDisplacement (N + 1) s h d' q t) :
    ‖Channel.posteriorMean prior t (previous t) - Real.exp (t - s) • mhat‖ ≤
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) + 2 * Ec := by
  have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
  have hell := ofReal_mem_panelEllipse hab hρ ht
  have hς : hullTotalWeight s h (t : ℂ) ≠ 0 :=
    hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3 hρ hρ' q hell
  have hζ := directComputedFieldHat_real prior (N + 1) s h Cstar ρ z mhat d' q (by omega) hh
    (by linarith) (by linarith) t hς
  have hb := directComputedFieldHat_norm_le prior (by omega : N + 1 ≠ 0) q hh h3 hρ hρ' hC hT hmhat hc
    heps hell
  rw [hζ, LinearIsometry.norm_map] at hb
  rw [hprev]
  exact hb

end Previous

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

end Transfer

section Bound

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {s h Cstar ρ : ℝ} {z mhat : EuclideanSpace ℝ ι}
  {d' : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι} {L D Q δ Ec εn : ℝ}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}

/-- **The bound `B` of the centered nodal data** of the final update (`lem:propagation(b)`):
`‖f(u_{q,j})‖ ≤ 2 √(128 C(2) Q L) + 2 E_c + ε_n`, where `ε_n` is the estimate error of `F` at the nodes of the
previous iterate and the first terms bound the exact centered mean along the previous iterate. -/
theorem dirRes_data_bound_of_previous (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20)
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar ρ z mhat d') L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15))
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget ϑ L D Q δ Ec / ((4*ϑ/15))) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q)
    (hprev : ∀ q : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h q,
      previous t = directEulerCurve s z mhat t + hullRealDisplacement (N + 1) s h d' q t)
    (hest : ∀ q j : Fin (N + 1),
      ‖F (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
          (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)) -
        Channel.posteriorMean prior
          (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)
          (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εn) :
    ∀ q j : Fin (N + 1), ‖dirResData hN s h mhat F previous q j‖ ≤
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) + 2 * Ec) + εn := by
  intro q j
  have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
  have hmem := lobattoNode_mem (by omega : 2 ≤ N + 1) (directCoarseEndpoint (N + 1) s h q.castSucc)
    (directCoarseEndpoint (N + 1) s h q.succ) hab.le j
  exact dirRes_data_norm_le (by omega : 2 ≤ N + 1) s h mhat F (Channel.posteriorMean prior) previous q j
    (hest q j)
    (dirRes_previous_centered_bound prior q hh h3 hC hρ hρ' hT hmhat hc heps previous hmem
      (hprev q _ hmem))

end Bound

section Complete

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N Nv : ℕ} (hN : 0 < N) (hNv : 0 < Nv) {s h : ℝ} {mhat z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}
  {CL Cest ε εest : ℝ}

end Complete

section CompleteExact

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N Nv : ℕ} (hN : 0 < N) (hNv : 0 < Nv) {s h : ℝ} {z : EuclideanSpace ℝ ι}

end CompleteExact

section PreviousHull

variable {ι : Type*} [Fintype ι]
variable {N : ℕ} (hN : 0 < N) (s h : ℝ) (mhat z : EuclideanSpace ℝ ι)

end PreviousHull

end SqrtDiffusion.RhoJ.ExpG

