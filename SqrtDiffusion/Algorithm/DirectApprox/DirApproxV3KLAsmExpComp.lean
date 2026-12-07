import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmComp
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxPropRounds
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpCert
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpMain
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpOut
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpRounds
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
# End-to-end assembly (v3, forward KL), item (iii): every test accepts

`docs/implementation/T5-v3-assembly.md`, Section 1 (iii).  Retarget of `DirApproxAsmComp.lean`.

* `dirKL_all_decisions`: on a history before the first exception, outside the false rejection events (second moment tests and forward KL
  test), under the comparison hypotheses at the computed points, every decision of the program is `true` (strong induction on the slots);
* `dirKLResidual_accepts_of_exact`: the residual test of the executed v3 program accepts (`dirRes_coarse_accepts_of_exact` for the stored
  candidate, the realized round fields `dirApproxV3RowField`, the validation estimates `dirApproxV3GridValues`);
* `dirKLAsm_completeness`: the coarse step is accepted (decisions, then the induction, `hLip`, the validation accuracy, then the residual test).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Decisions

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams}

end Decisions


section ResidualAccept

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

end ResidualAccept


section ResidualDecision

/-- **The residual decision of the executed program is `true`** (completeness of residual validation, program level): on a history before the
first exception at which every slot decision is `true`, from the induction output, the Lipschitz bound along the computed iterates
(`hLip`, `dirKL_displacement`), the exact-score residual `r` (`hexact`), the estimate errors, and the validation accuracy (derived,
`dirKL_val_estimates`).  `hκres` identifies the threshold with `approxResidualKappa C_L N_val`. -/
theorem dirKL_residualDecision_of_good {ι : Type} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) {b d1 h cρ s CL Cest L r : ℝ} (P : DirApproxParams) (hPJ : P.J = N + 1)
    (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hκres : P.κres = approxResidualKappa CL P.Nval)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts)
    (Ec εn : ℝ) (kl : DirKLKLParams) (hεn : 0 ≤ εn) (hKP : P.K = N + 1)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ)
    (hr : DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn P.K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)))
    (hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ εn)
    (hcacheEc : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hκv : 0 ≤ kv.κp) (hcv0 : 0 < kv.c) (hcv : kv.c ≤ (ϑ/90))
    (hKv : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ kv.K)
    (hεv : dirKLNodeBoundAt P kv (632 * (12 * P.L)) ≤ εn)
    (hL : 0 ≤ L)
    (hLip : ∀ kk ≤ P.K, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk u) -
          Channel.posteriorMean prior u (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
            (Channel.posteriorMean prior) kk u)‖ ≤
        L * ‖dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk u -
          directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) kk u‖)
    (hκ : 4 * h * L < 1) (hh : 0 < h)
    (hexact : ∀ i : Fin P.J, ∀ t ∈ directCoarsePanel P.J s h i, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) P.K) d (directCoarsePanel P.J s h i) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) P.K t)‖ ≤ r)
    (hε : 0 < P.ε) (hCL : 1 ≤ CL * Real.log ((P.Nval : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hest : εn ≤ P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1)))
    (hsum : r + (Real.exp h * εn + lebesgueLog (P.J - 1) * ((1 + Real.exp h) * εn + L *
          (((Real.exp h - 1) * εn + 4 * h * (1 + Real.exp h) * εn) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * εn + 4 * h * (1 + Real.exp h) * εn) / (1 - 4 * h * L)) ≤
      P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1))) :
    dirApproxV3KLResidualDecision P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) = true := by
  have hmval := fun i j => dirKL_val_estimates prior hN P hPJ hJ hNv p hC hc0 hc1 score k kn kv Ec εn kl hεn q hgood hall
    hr hcacheEc hEc hκv hcv0 hcv hKv hεv i j
  have hestn := hr.2.1
  set z := q.1 with hz
  set sd := dirApproxV3KLToSeeds q.2 with hsd
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ hKP hκres hNv hε hCL hest hsum hexact hLip hmval hestn ⊢
  subst hPJ
  subst hKP
  subst hκres
  unfold dirApproxV3KLResidualDecision dirApproxV3ResidualDecision dirApproxV3VResidualStat dirApproxV3VStoredBefore
  exact dirKLResidual_accepts_of_exact prior hJ hNv s h hh z cache a score sd.toV3.rounds sd.toV3.residual N
    (L := L) (εe := εn) (r := r) (CL := CL) (Cest := Cest) (ε := ε) (εest := εn) hL hεn hcache
    (fun kk hk i j => hestn kk (by omega) i j)
    (fun kk hk u hu => hLip kk hk u hu) hκ hexact hε hCL hCest hest hsum hmval

end ResidualDecision

end SqrtDiffusion.RhoJ.ExpG

