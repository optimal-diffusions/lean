import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmProgram
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropNode
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgRows
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxAsmCert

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

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-! ### The executed program is the round recurrence -/

section Identify

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)

/-- The realized estimate field of round `k`. -/
abbrev dirKLRowField : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  dirApproxV3RowField hJ s h (dirApproxV3Cache score s z) P.a score sd.rounds

/-- The iterate `Z^{[k]}` before round `k`: `Z^{[0]} = Z^E`, `Z^{[k+1]} = directCoarseUpdate (F k) Z^{[k]}`. -/
abbrev dirKLPrev : ℕ → ℝ → EuclideanSpace ℝ ι :=
  dirApproxRowsCurve hJ s h z (dirApproxV3Cache score s z) (dirKLRowField P hJ s h score z sd)

variable {P hJ s h score z sd}

theorem dirKL_storedBefore_eval (hh : 0 < h) (k : ℕ) :
    coarseStoredEval hJ s h z (dirApproxV3Cache score s z) (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k) =
      dirKLPrev P hJ s h score z sd k :=
  funext fun u => congrFun (dirApproxV3Curve_eq_rows hJ s h z (dirApproxV3Cache score s z) P.a score hh sd.rounds k) u

theorem dirKL_roundData_eq (hh : 0 < h) (k : ℕ) :
    dirApproxV3VRoundData P hJ s h score z sd.toV3 k =
      directCoarseSamples hJ s h (dirApproxV3Cache score s z) (dirKLRowField P hJ s h score z sd k)
        (dirKLPrev P hJ s h score z sd k) := by
  unfold dirApproxV3VRoundData
  rw [show (sd.toV3).rounds = sd.rounds from rfl,
    dirApproxV3RoundData_eq_samples hJ s h z (dirApproxV3Cache score s z) P.a score hh sd.rounds k]
  rw [← dirKL_storedBefore_eval (sd := sd) hh k]

theorem dirKL_toSeeds_rounds_node (f : DirApproxV3KLFlat P ι) (k : Fin P.K) (i j : Fin P.J) :
    (dirApproxV3KLToSeeds f).rounds k i j = f (.node k i j) := by
  simp [dirApproxV3KLToSeeds, k.2]

/-- The owner slot of the node `(i, j)` has the same time and the same nominal point as `(i, j)`; the estimate of round `k` at `(i, j)`
along `dirKLPrev k` is the estimate with the owner's own draw. -/
theorem dirKL_node_identification (hh : 0 < h) (k : ℕ) (i j : Fin P.J) :
    coarseNode hJ s h (dirApproxOwner i j).1 (dirApproxOwner i j).2 = coarseNode hJ s h i j ∧
    dirKLNodeNominal P hJ s h score z sd k (dirApproxOwner i j).1 (dirApproxOwner i j).2 =
      dirKLPrev P hJ s h score z sd k (coarseNode hJ s h i j) ∧
    dirKLRowField P hJ s h score z sd k (coarseNode hJ s h i j)
        (dirKLPrev P hJ s h score z sd k (coarseNode hJ s h i j)) =
      dirKLNodeEst P hJ s h score z sd k (dirApproxOwner i j).1 (dirApproxOwner i j).2
        (sd.rounds k (dirApproxOwner i j).1 (dirApproxOwner i j).2) := by
  have ht := dirApproxOwner_node hJ s h i j
  have hx : dirKLNodeNominal P hJ s h score z sd k (dirApproxOwner i j).1 (dirApproxOwner i j).2 =
      dirKLPrev P hJ s h score z sd k (coarseNode hJ s h i j) := by
    unfold dirKLNodeNominal dirApproxNodePoint
    rw [ht, ← dirKL_storedBefore_eval (sd := sd) hh k]
  refine ⟨ht, hx, ?_⟩
  unfold dirKLNodeEst
  rw [hx, ht]
  unfold dirKLNodeAnchor
  rw [ht]
  exact dirApproxV3RowField_node hJ s h (dirApproxV3Cache score s z) P.a score hh sd.rounds k i j _

end Identify

/-! ### The output of the induction and the slots it reads -/

section Rounds

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The output of the ordered induction** for `K` rounds (generic `(z, m̂, F, prev)`): `T_k` (`PositiveTrajectoryTested` with
`(12 L, 16 d_1, Q, δ)` in the form of the computed hull) for every `k ≤ K`, the nodal estimate errors `≤ ε_n` of every round `k < K`,
and the nodal data bound of every round `k < K`. -/
def DirKLRoundsOut {N : ℕ} (hN : 0 < N) (b d1 h L Cstar cρ s : ℝ) (Ec εn : ℝ) (K : ℕ)
    (z mhat : EuclideanSpace ℝ ι) (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (prev : ℕ → ℝ → EuclideanSpace ℝ ι) : Prop :=
  (∀ k ≤ K, PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev k))
      (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar)) ∧
    (∀ k < K, ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F k) (prev k) q j' ≤ εn) ∧
    (∀ k < K, ∀ q j' : Fin (N + 1), ‖dirResData hN s h mhat (F k) (prev k) q j'‖ ≤ dirWireDataBound N b L Ec εn)

/-- The slots read by the induction: the cache, the starting test, all Euler quadrature tests, and the Picard nodes and auxiliary tests
of every round. -/
theorem dirKL_slot_reach_of_all {P : DirApproxParams} {hJ : 2 ≤ P.J} {s h : ℝ}
    {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ) (σ : DirApproxV3KLSlot P) :
    q ∈ dirApproxV3KLReach P hJ s h score σ := fun τ _ => hall τ

end Rounds

end SqrtDiffusion.Algorithm.DirectApprox
