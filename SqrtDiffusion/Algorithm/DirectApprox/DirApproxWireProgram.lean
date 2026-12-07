import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireUnion
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireRounds

/-!
# Direct route, wiring (gap B): the executed program is the round recurrence

Manuscript: `predictor_approximate_scores.tex`, `alg:approximate-coarse-step` and `lem:propagation`.

The program of `DirApproxProg*.lean` stores, after round `k`, the nodal data of the realized round
(`dirApproxVRoundData P … k`, computed from the stored curve before round `k`).  This module identifies it with
the abstract recurrence of `DirApproxPropRounds.lean`, **for any number `P.J` of panels**:

* `dirWireRowField`, `dirWirePrev`: the realized field of round `k` (`dirApproxRowField`) and the iterate before
  round `k` (`dirApproxRowsCurve`, `Z^{[0]} = Z^E`, `Z^{[k+1]} = directCoarseUpdate (F k) Z^{[k]}`) for the cache
  `dirApproxVCache` of the starting test;
* `dirWire_storedBefore_eval`: the stored curve before round `k` evaluates to `dirWirePrev k`;
* `dirWire_roundData_eq`: `dirApproxVRoundData … k = directCoarseSamples … (dirWireRowField k) (dirWirePrev k)`, the
  centered samples of the round field along the previous iterate (the data `dirResData` of `DirRes` when
  `P.J = N + 1`);
* `dirWire_node_identification`: the estimate of round `k` at the node `(i, j)` along `dirWirePrev k` is the
  estimate with the draw of the slot `dirApproxOwner i j` at its own nominal point, which has the same time and
  the same point.  A shared panel endpoint is therefore controlled by the node flag at its owner slot.

For `P.J = N + 1` the coefficient array of the executed auxiliary points is `dirResCoeff`
(`dirWire_coarseCoefficient_eq`); `P.J = N + 1` is obtained by destructuring `P` in the wiring theorem
(`DirApproxWireInduction.lean`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution
universe u

section Identify

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)

/-- The realized estimate field of round `k` (`dirApproxRowField` for the round draws `sd.rounds`). -/
abbrev dirWireRowField : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  dirApproxRowField hJ s h P.a score sd.rounds

/-- The iterate `Z^{[k]}` before round `k`: `Z^{[0]} = Z^E` (cache `dirApproxVCache`),
`Z^{[k+1]} = directCoarseUpdate (F k) Z^{[k]}`. -/
abbrev dirWirePrev : ℕ → ℝ → EuclideanSpace ℝ ι :=
  dirApproxRowsCurve hJ s h z (dirApproxVCache P s score z sd) (dirWireRowField P hJ s h score sd)

variable {P hJ s h score z sd}

theorem dirWire_storedBefore_eval (hh : 0 < h) (k : ℕ) :
    coarseStoredEval hJ s h z (dirApproxVCache P s score z sd)
        (dirApproxVStoredBefore P hJ s h score z sd k) = dirWirePrev P hJ s h score z sd k :=
  funext fun u => congrFun (dirApproxCoarseCurve_eq_rows hJ s h z (dirApproxVCache P s score z sd) P.a score hh
    sd.rounds k) u

theorem dirWire_roundData_eq (hh : 0 < h) (k : ℕ) :
    dirApproxVRoundData P hJ s h score z sd k =
      directCoarseSamples hJ s h (dirApproxVCache P s score z sd) (dirWireRowField P hJ s h score sd k)
        (dirWirePrev P hJ s h score z sd k) := by
  unfold dirApproxVRoundData
  rw [dirApproxRoundData_eq_samples hJ s h z (dirApproxVCache P s score z sd) P.a score hh sd.rounds k,
    dirWire_storedBefore_eval hh k]

theorem dirWire_prev_zero : dirWirePrev P hJ s h score z sd 0 =
    directEulerCurve s z (dirApproxVCache P s score z sd) := rfl

theorem dirWire_prev_succ (k : ℕ) : dirWirePrev P hJ s h score z sd (k + 1) =
    directCoarseUpdate hJ s h z (dirApproxVCache P s score z sd) (dirWireRowField P hJ s h score sd k)
      (dirWirePrev P hJ s h score z sd k) := rfl

/-- The owner slot of the node `(i, j)` has the same time and the same nominal point as `(i, j)`; the
estimate of round `k` at `(i, j)` along `dirWirePrev k` is the estimate with the owner's own draw. -/
theorem dirWire_node_identification (hh : 0 < h) (k : ℕ) (i j : Fin P.J) :
    coarseNode hJ s h (dirApproxOwner i j).1 (dirApproxOwner i j).2 = coarseNode hJ s h i j ∧
    dirWireNodeNominal P hJ s h score z sd k (dirApproxOwner i j).1 (dirApproxOwner i j).2 =
      dirWirePrev P hJ s h score z sd k (coarseNode hJ s h i j) ∧
    dirWireRowField P hJ s h score sd k (coarseNode hJ s h i j)
        (dirWirePrev P hJ s h score z sd k (coarseNode hJ s h i j)) =
      dirWireNodeEst P hJ s h score z sd k (dirApproxOwner i j).1 (dirApproxOwner i j).2 := by
  have ht := dirApproxOwner_node hJ s h i j
  have hx : dirWireNodeNominal P hJ s h score z sd k (dirApproxOwner i j).1 (dirApproxOwner i j).2 =
      dirWirePrev P hJ s h score z sd k (coarseNode hJ s h i j) := by
    unfold dirWireNodeNominal dirApproxNodePoint
    rw [ht, ← dirWire_storedBefore_eval hh k]
  refine ⟨ht, hx, ?_⟩
  unfold dirWireNodeEst
  rw [hx, ht]
  exact dirApproxRowField_node hJ s h P.a score hh sd.rounds k i j _

end Identify

section Coefficient

variable {ι : Type u} [Fintype ι] {N : ℕ}

/-- For `J = N + 1` the executed Chebyshev coefficient is the nodal coefficient of the stored panel data. -/
theorem dirWire_coarseCoefficient_eq (hJ : 2 ≤ N + 1) (values : CoarseArray (N + 1) ι) (i r : Fin (N + 1)) :
    coarseCoefficient hJ values i r = lobattoChebyshevCoefficient N (values i) r := rfl

end Coefficient

end SqrtDiffusion.Algorithm.DirectApprox
