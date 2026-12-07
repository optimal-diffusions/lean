import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmCert
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxPropRounds
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxV3KLPropNode
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxV3KLPropRounds
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxWireRounds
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
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResNodal
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResProgram
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResStartup

/-!
# End-to-end assembly (v3, forward KL), item (i): the ordered induction on a history before the first exception

`docs/implementation/T5-v3-assembly.md`, Section 1 (i).  Retarget of `DirApproxAsmCert.lean` / `DirApproxWireInduction.lean` to the
slot type `DirApproxV3KLSlot`.

* `dirKLRowField`, `dirKLPrev`: the realized estimate field of round `k` (`dirApproxV3RowField`, centred at the rescaled raw cache) and the
  iterate `Z^{[k]}` before round `k`; `dirKL_storedBefore_eval`, `dirKL_roundData_eq`, `dirKL_node_identification`: the executed program
  is the round recurrence of `DirApproxPropRounds` (any `P.J`), and a shared panel endpoint is controlled at its owner slot.
* `DirKLRoundsOut`: the output of the ordered induction in the form of the computed hull (generic `(z, m̂, F, prev)`): `T_k` for every `k ≤ K`,
  the nodal estimate errors `≤ ε_n` of every round `k < K` and the nodal data bound.
* `dirKL_rounds_of_good` (defect (d) of the task): this output on every history before the first exception that accepts all slots.  The
  node premise `hnode` of `dirKL_rounds_nodes` is *derived* from `Good` (the anchor accuracy and the returned-error bound are side conditions
  of the node slot, the localization is derived from `T_k`).  The moment exponent enters only through `hexp_chain`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-! ### The executed program is the round recurrence -/

section Identify

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)

variable {P hJ s h score z sd}

end Identify

/-! ### The output of the induction and the slots it reads -/

section Rounds

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

variable (ϑ) in
/-- **The output of the ordered induction** for `K` rounds (generic `(z, m̂, F, prev)`): `T_k` (`PositiveTrajectoryTested` with
`(12 L, 16 d_1, Q, δ)` in the form of the computed hull) for every `k ≤ K`, the nodal estimate errors `≤ ε_n` of every round `k < K`,
and the nodal data bound of every round `k < K`. -/
def DirKLRoundsOut {N : ℕ} (hN : 0 < N) (b d1 h L Cstar cρ s : ℝ) (Ec εn : ℝ) (K : ℕ)
    (z mhat : EuclideanSpace ℝ ι) (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (prev : ℕ → ℝ → EuclideanSpace ℝ ι) : Prop :=
  (∀ k ≤ K, PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev k))
      (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar)) ∧
    (∀ k < K, ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F k) (prev k) q j' ≤ εn) ∧
    (∀ k < K, ∀ q j' : Fin (N + 1), ‖dirResData hN s h mhat (F k) (prev k) q j'‖ ≤ dirWireDataBound N b L Ec εn)

end Rounds

end SqrtDiffusion.RhoJ.ExpG

