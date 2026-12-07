import SqrtDiffusion.Predictor.DirectResidual.DirResCoarse
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgAux

/-!
# The residual statements for the stored candidate of the executed program (T5 item 8, part 7)

Bridge between `DirResCoarse` and the programs of `Algorithm/DirectApprox/DirApproxProg*`: the program stores the
final update as `some values` (`CoarseStored`) with `values` the centered nodal data, reads the candidate through
`coarseStoredEval`, the one-sided derivatives through `dirApproxCandidateDerivative` and tests the residual at the
nodes `dirApproxValNode`.

* `coarseStoredEval_some_eq_update`: `coarseStoredEval … (some (dirResData …)) = directCoarseUpdate …` (the stored
  candidate is the literal update);
* `dirRes_coarse_sound_stored`: `dirRes_coarse_sound` for the stored candidate, with the stored derivatives
  `dirApproxValDerivative` of the validation record (their derivative property is
  `hasDerivWithinAt_dirApproxStored`);
* `dirApproxAuxQueryPoint_eq_directComputed`, `coarseCoefficient_eq_lobatto`: the auxiliary points of the executed
  tests are the points `directComputedAuxPoint` of the computed hull (coefficient array `dirResCoeff`).
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.DirRes

open Posterior Predictor Algorithm.Execution

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Bridge

/-- The Chebyshev coefficient used by the executed auxiliary points is `lobattoChebyshevCoefficient N` of the
panel data when `J = N + 1`. -/
theorem coarseCoefficient_eq_lobatto {ι : Type} [Fintype ι] {N : ℕ} (hJ : 2 ≤ N + 1)
    (values : CoarseArray (N + 1) ι) (i r : Fin (N + 1)) :
    coarseCoefficient hJ values i r = lobattoChebyshevCoefficient N (values i) r := rfl

/-- The auxiliary points of the executed tests are the points of the computed hull. -/
theorem dirApproxAuxQueryPoint_eq_directComputed {ι : Type} [Fintype ι] (P : DirApproxParams)
    (hJ : 2 ≤ P.J) (h : ℝ) (z m : EuclideanSpace ℝ ι) (values : CoarseArray P.J ι)
    (k : HullIndex P.J) :
    dirApproxAuxQueryPoint P hJ h z m values k =
      directComputedAuxPoint P.J h P.Cstar P.ρ z m (coarseCoefficient hJ values) k := by
  unfold dirApproxAuxQueryPoint directComputedAuxPoint
  simp only [Tests.cachedEulerPoint]
  congr 2
  push_cast
  ring

variable {N : ℕ} (hN : 0 < N) (s h : ℝ) (mhat z : EuclideanSpace ℝ ι)
  (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (previous : ℝ → EuclideanSpace ℝ ι)

/-- The stored candidate is the literal update. -/
theorem coarseStoredEval_some_eq_update :
    coarseStoredEval (by omega : 2 ≤ N + 1) s h z mhat (some (dirResData hN s h mhat F previous)) =
      directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous := rfl

end Bridge

section Sound

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N Nv : ℕ} (hN : 0 < N) (hNv : 0 < Nv) {b d1 h L Cstar s : ℝ}
  (p : Parameters.CoarseTrajectoryScale (N + 1) b d1 h L Cstar)
  {mhat z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}
  {cρ Cgrid CL Cest ε Vb εest δ Ec B D : ℝ}

include p in
/-- **`lem:coarse-residual`, soundness, for the stored candidate of the executed program.**  Same hypotheses as
`dirRes_coarse_sound`; the stored nodal data are `dirResData`, the validation nodes are `dirApproxValNode`, the
estimates `mval` are posterior mean estimates at the validation points `dirApproxValPoint`, and acceptance is
`ResidualTestAccepts` for the stored one-sided derivatives `dirApproxValDerivative`
(`dirApproxResidualAccepts_iff`: the executed acceptance). -/
theorem dirRes_coarse_sound_stored (hh : 0 < h) (hC : 32 ≤ Cstar) (hcρ : 0 < cρ) (hcρ1 : cρ ≤ 1)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hε : 0 < ε)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Parameters.coarseTrajectoryDelta (N + 1) b h L Cstar)
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat
        (dirResCoeff hN s h mhat F previous)) (12 * L) (16 * d1)
      (Parameters.coarseTrajectoryQ (N + 1) b) δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hB : ∀ q j, ‖dirResData hN s h mhat F previous q j‖ ≤ B)
    (hD : 1 ≤ D) (hDmom : PosteriorExpMoment prior s z (1 / 32) D)
    (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (1 / 32) / D)
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤
      eulerTiltCommonRadius (1 / 32) / Real.sqrt D)
    (hεstart : Real.exp (directCoarseStartup (N + 1) h) * Ec +
      coarseStartupMeanConstant * directCoarseStartup (N + 1) h * D * Real.sqrt D +
        36864 * ((Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec) * D ≤ ε)
    (hVb : Real.exp cρ * ((6 + 2 * Real.log N) * B) +
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 *
        Parameters.coarseTrajectoryQ (N + 1) b * (12 * L)) + 2 * Ec ≤ Vb)
    (hCg : 48 / cρ ≤ Cgrid) (hCL : 1 ≤ CL * Real.log ((Nv : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hgrid : Cgrid * ((N + 1 : ℕ) : ℝ) * Real.log (2 + Cgrid * ((N + 1 : ℕ) : ℝ) * Vb / ε) ≤
      (Nv : ℝ) + 1)
    (hest : εest ≤ ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (mval : Fin (N + 1) → Fin (Nv + 1) → EuclideanSpace ℝ ι)
    (hmval : ∀ q j, ‖mval q j - Channel.posteriorMean prior (dirApproxValNode hNv s h q j)
      (dirApproxValPoint (by omega : 2 ≤ N + 1) hNv s h z mhat
        (some (dirResData hN s h mhat F previous)) q j)‖ ≤ εest)
    (haccept : ResidualTestAccepts CL ε Nv
      (dirApproxValDerivative (by omega : 2 ≤ N + 1) hNv s h mhat
        (some (dirResData hN s h mhat F previous))) mval) :
    (∀ q : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h q, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (coarseStoredEval (by omega : 2 ≤ N + 1) s h z mhat
        (some (dirResData hN s h mhat F previous))) d (directCoarsePanel (N + 1) s h q) t →
      ‖d - Channel.posteriorMean prior t (coarseStoredEval (by omega : 2 ≤ N + 1) s h z mhat
        (some (dirResData hN s h mhat F previous)) t)‖ ≤ ε) ∧
    (∀ t ∈ Icc s (s + h), ∀ d : EuclideanSpace ℝ ι,
      HasDerivAt (coarseStoredEval (by omega : 2 ≤ N + 1) s h z mhat
        (some (dirResData hN s h mhat F previous))) d t →
      ‖d - Channel.posteriorMean prior t (coarseStoredEval (by omega : 2 ≤ N + 1) s h z mhat
        (some (dirResData hN s h mhat F previous)) t)‖ ≤ ε) :=
  dirRes_coarse_sound prior hN hNv p hh hC hcρ hcρ1 hc1 hε hδ0 hδ hT hmhat hEc hB hD hDmom ht hΔ
    hεstart hVb hCg hCL hCest hgrid hest
    (dirApproxValDerivative (by omega : 2 ≤ N + 1) hNv s h mhat
      (some (dirResData hN s h mhat F previous))) mval
    (fun q j => hasDerivWithinAt_dirApproxStored (by omega : 2 ≤ N + 1) s h z mhat
      (some (dirResData hN s h mhat F previous)) hh q
      (lobattoNode_mem (by omega : 2 ≤ Nv + 1) _ _
        (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)).le j))
    hmval haccept

end Sound

end SqrtDiffusion.DirRes
