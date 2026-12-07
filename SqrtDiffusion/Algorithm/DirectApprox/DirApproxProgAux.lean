import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgPrefix
import SqrtDiffusion.Algorithm.Execution.ApproxLocalLoop

/-! # Auxiliary points with second moment tests, and residual validation (direct mesh)

Latest `main_upper_v2`, `eq:approximate-auxiliary-points`, `sec:approximate-tests-construction` and
`sec:validation-construction`.

* After the Picard update `Z^{[k+1]}` (centered nodal data `f^{[k]}`, `Execution.CoarseArray`) the `2 J²`
  auxiliary points `x^{aux}_{ι,r,±} = Z^E(u₊) ± C_* h J² ρ_J^r c_{ι,r}^{[k]}` are tested, where
  `c_{ι,r}^{[k]}` is the `r`-th Chebyshev coefficient of the interpolant of the data on panel `ι`
  (`Execution.coarseCoefficient`, the actual DCT-I coefficient).  The order is that of
  `Execution.coarseAuxOrdinal` (panel, then mode, negative before positive).  Each point gets *one*
  test, the second moment test (a covariance run, `1 + 2 J_cov` evaluations, and the statistic
  `Ŝ_mom` with the retained first probe), at tolerance `L_h`.  The first rejecting point stops the block.
* Residual validation of `Z^P` at `J_val = Nval + 1` Chebyshev--Lobatto nodes per panel
  (`dirApproxValNode`); one coarse estimate per distinct node (a shared endpoint once), the candidate's
  derivative read from the stored data without score evaluation (`dirApproxCandidateDerivative`, a genuine
  one-sided derivative: `hasDerivWithinAt_dirApproxStored`), statistic `max |dZ - m̂|` accepted at `κres ε`.

(The query point is named `dirApproxAuxQueryPoint`; `DirectApprox.dirApproxAuxPoint` is the stability
module's generic auxiliary point.)
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### Auxiliary points -/

section AuxPoint
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (h : ℝ) (z m : EuclideanSpace ℝ ι)

/-- The auxiliary point `x^{aux}_{ι,r,±} = Z^E(u₊) ± C_* h J² ρ_J^r c_{ι,r}` of the update with nodal data
`values`, with the computed Euler look-ahead point `Z^E(u₊) = z + (e^{3h} - 1) m` (`m` the cache). -/
def dirApproxAuxQueryPoint (values : CoarseArray P.J ι) (k : Posterior.HullIndex P.J) :
    EuclideanSpace ℝ ι :=
  Tests.cachedEulerPoint z m (Real.exp (3 * h)) +
    (Posterior.hullAuxSign k.2 * (P.Cstar * h * (P.J : ℝ) ^ 2 * P.ρ ^ k.1.2.val)) •
      coarseCoefficient hJ values k.1.1 k.1.2

theorem dirApproxCachedEulerPoint_eq (s : ℝ) :
    Tests.cachedEulerPoint z m (Real.exp (3 * h)) = directEulerCurve s z m (s + 3 * h) := by
  simp [Tests.cachedEulerPoint, directEulerCurve]

/-- With `ρ_J = 26/25` this is the existing exact-score auxiliary point `coarseAuxPoint`. -/
theorem dirApproxAuxQueryPoint_eq_coarseAuxPoint (s : ℝ) (hρ : P.ρ = 26 / 25)
    (values : CoarseArray P.J ι) (k : Posterior.HullIndex P.J) :
    dirApproxAuxQueryPoint P hJ h z m values k = coarseAuxPoint hJ s h P.Cstar z m values k := by
  unfold dirApproxAuxQueryPoint coarseAuxPoint
  rw [dirApproxCachedEulerPoint_eq h z m s, hρ]

/-- The auxiliary points are the points `Posterior.hullAuxPoint` of the natural-parameter hull
representation, for any ellipse parameter, when the cache is the exact posterior mean. -/
theorem dirApproxAuxQueryPoint_eq_hull (prior : MeasureTheory.Measure (EuclideanSpace ℝ ι))
    [MeasureTheory.IsProbabilityMeasure prior] (s : ℝ) (values : CoarseArray P.J ι)
    (k : Posterior.HullIndex P.J) :
    dirApproxAuxQueryPoint P hJ h z (Channel.posteriorMean prior s z) values k =
      Posterior.hullAuxPoint prior P.J s h P.Cstar P.ρ z (coarseCoefficient hJ values) k := by
  unfold dirApproxAuxQueryPoint Posterior.hullAuxPoint
  simp only [Tests.cachedEulerPoint]
  congr 2
  push_cast
  ring

end AuxPoint

/-! ### The test at one auxiliary point and the block -/

/-- An auxiliary point (index) with the full covariance record of its second moment test. -/
abbrev DirApproxAuxRecord (Jc J : ℕ) (ι : Type u) [Fintype ι] :=
  Posterior.HullIndex J × ApproxCovarianceRecord Jc ι

section AuxTest
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
  (values : CoarseArray P.J ι)

/-- The second moment test at an auxiliary point `(u₊, x^{aux})` accepts when `Ŝ_mom ≤ κmom L_h`, with the
scale factor `v = e^{3h}` and the cache `m`. -/
def dirApproxAuxAccept (r : DirApproxAuxRecord P.Jcov P.J ι) : Bool :=
  approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) m r.2.run) P.κmom P.L

/-- The second moment test at one auxiliary point: a covariance run at `x^{aux}` and the retained first
probe (no other evaluation). -/
def dirApproxAuxTestProgram (gc : E × (Fin P.Jcov → E × E)) (k : Posterior.HullIndex P.J) :
    ScoreProgram ι (DirApproxAuxRecord P.Jcov P.J ι) :=
  (approxCovarianceRecordProgram (s + 3 * h) P.a (dirApproxAuxQueryPoint P hJ h z m values k) P.Jcov
      gc).map fun c => (k, c)

/-- The block of the `2 J²` auxiliary tests of one update, in the order of `coarseAuxOrdinal`, stopping at
the first rejection.  The draws of a point are read only when it is reached. -/
def dirApproxAuxBlockProgram (gc : Posterior.HullIndex P.J → E × (Fin P.Jcov → E × E)) :
    ScoreProgram ι (Bool × List (DirApproxAuxRecord P.Jcov P.J ι)) :=
  untilReject (dirApproxAuxAccept P h m) (2 * P.J ^ 2) fun l =>
    dirApproxAuxTestProgram P hJ s h z m values (gc ((coarseAuxOrdinal P.J).symm l))
      ((coarseAuxOrdinal P.J).symm l)

theorem dirApproxAuxTestProgram_exactCalls (gc : E × (Fin P.Jcov → E × E)) (k : Posterior.HullIndex P.J) :
    ExactCalls (1 + 2 * P.Jcov) (dirApproxAuxTestProgram P hJ s h z m values gc k) :=
  (approxCovarianceRecordProgram_exactCalls _ _ _ _ _).map _

/-- The block makes at most `2 J² (1 + 2 J_cov)` evaluations. -/
theorem dirApproxAuxBlockProgram_atMost (gc : Posterior.HullIndex P.J → E × (Fin P.Jcov → E × E)) :
    CallsAtMost ((2 * P.J ^ 2) * (1 + 2 * P.Jcov)) (dirApproxAuxBlockProgram P hJ s h z m values gc) :=
  untilReject_atMost _ _ _ _ fun _ => (dirApproxAuxTestProgram_exactCalls P hJ s h z m values _ _).atMost

/-- **A completed block makes `(number of reached tests) (1 + 2 J_cov)` evaluations**; it reaches at most
`2 J²` tests, and exactly `2 J²` when it returns success. -/
theorem dirApproxAuxBlockProgram_replies_count (gc : Posterior.HullIndex P.J → E × (Fin P.Jcov → E × E))
    {r : Bool × List (DirApproxAuxRecord P.Jcov P.J ι)} {trace : List (ScoreEvent ι)}
    (hr : Replies (dirApproxAuxBlockProgram P hJ s h z m values gc) r trace) :
    trace.length = r.2.length * (1 + 2 * P.Jcov) ∧ r.2.length ≤ 2 * P.J ^ 2 ∧
      (r.1 = true → r.2.length = 2 * P.J ^ 2) :=
  untilReject_replies_count _ _ _ _
    (fun _ => dirApproxAuxTestProgram_exactCalls P hJ s h z m values _ _) hr

/-! #### Interpreted block -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted test at an auxiliary point. -/
def dirApproxAuxPotentialRecord (gc : E × (Fin P.Jcov → E × E)) (k : Posterior.HullIndex P.J) :
    DirApproxAuxRecord P.Jcov P.J ι :=
  (k, approxCovarianceRecordOf score (s + 3 * h) P.a (dirApproxAuxQueryPoint P hJ h z m values k)
    P.Jcov gc)

/-- The raw events of the interpreted test at an auxiliary point. -/
def dirApproxAuxEvents (gc : E × (Fin P.Jcov → E × E)) (k : Posterior.HullIndex P.J) :
    List (ScoreEvent ι) :=
  approxCovarianceEvents score (s + 3 * h) P.a (dirApproxAuxQueryPoint P hJ h z m values k) P.Jcov gc

theorem run_dirApproxAuxTestProgram (ha : 0 < P.a) (gc : E × (Fin P.Jcov → E × E))
    (k : Posterior.HullIndex P.J) :
    run score (dirApproxAuxTestProgram P hJ s h z m values gc k) =
      (dirApproxAuxPotentialRecord P hJ s h z m values score gc k,
        dirApproxAuxEvents P hJ s h z m values score gc k) := by
  unfold dirApproxAuxTestProgram
  rw [run_map, dirApproxRun_covarianceRecord score _ P.a ha]
  rfl

/-- The result of the interpreted block: the reached records, and whether all `2 J²` tests passed. -/
def dirApproxAuxBlockPotential (gc : Posterior.HullIndex P.J → E × (Fin P.Jcov → E × E)) :
    Bool × List (DirApproxAuxRecord P.Jcov P.J ι) :=
  untilRejectValues (dirApproxAuxAccept P h m) (2 * P.J ^ 2) fun l =>
    dirApproxAuxPotentialRecord P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
      ((coarseAuxOrdinal P.J).symm l)

/-- The raw events of the reached auxiliary tests, in order. -/
def dirApproxAuxBlockEvents (gc : Posterior.HullIndex P.J → E × (Fin P.Jcov → E × E)) :
    List (ScoreEvent ι) :=
  ((List.ofFn fun l : Fin (2 * P.J ^ 2) =>
      dirApproxAuxEvents P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
        ((coarseAuxOrdinal P.J).symm l)).take
    (dirApproxAuxBlockPotential P hJ s h z m values score gc).2.length).flatten

theorem run_dirApproxAuxBlockProgram (ha : 0 < P.a)
    (gc : Posterior.HullIndex P.J → E × (Fin P.Jcov → E × E)) :
    run score (dirApproxAuxBlockProgram P hJ s h z m values gc) =
      (dirApproxAuxBlockPotential P hJ s h z m values score gc,
        dirApproxAuxBlockEvents P hJ s h z m values score gc) := by
  unfold dirApproxAuxBlockProgram dirApproxAuxBlockPotential dirApproxAuxBlockEvents
  exact approxRun_untilReject score (dirApproxAuxAccept P h m) (2 * P.J ^ 2) _ _ _
    (fun l => run_dirApproxAuxTestProgram P hJ s h z m values score ha _ _)

/-- A block returns exactly a prefix of the potential records, ending at the first rejection. -/
theorem dirApproxAuxBlockPotential_prefix (gc : Posterior.HullIndex P.J → E × (Fin P.Jcov → E × E)) :
    (dirApproxAuxBlockPotential P hJ s h z m values score gc).2 =
      (List.ofFn fun l : Fin (2 * P.J ^ 2) =>
        dirApproxAuxPotentialRecord P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
          ((coarseAuxOrdinal P.J).symm l)).take
        (dirApproxAuxBlockPotential P hJ s h z m values score gc).2.length := by
  unfold dirApproxAuxBlockPotential
  exact untilRejectValues_take _ _ _

end AuxTest

/-! ### Residual validation -/

section Residual
variable {J : ℕ} (hJ : 2 ≤ J) {Nv : ℕ} (hNv : 0 < Nv) (s h : ℝ)

/-- The `j`-th of the `J_val = Nv + 1` Chebyshev--Lobatto validation nodes of the panel `i`. -/
def dirApproxValNode (i : Fin J) (j : Fin (Nv + 1)) : ℝ :=
  lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint J s h i.castSucc)
    (directCoarseEndpoint J s h i.succ) j

variable (z m : EuclideanSpace ℝ ι) (stored : CoarseStored J ι)

/-- The derivative of the computed candidate within the panel `i` at `u`, read from the stored data
without a score evaluation: `e^{u-s} m̂_s^cache` plus the interpolant of the stored nodal data. -/
def dirApproxCandidateDerivative (i : Fin J) (u : ℝ) : EuclideanSpace ℝ ι :=
  Real.exp (u - s) • m +
    match stored with
    | none => 0
    | some d => lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) (d i) u

variable (a : ℝ)

/-- The nominal points `(u_{ι,j}, Z^P(u_{ι,j}))` of the validation nodes. -/
def dirApproxValPoint : Fin J → Fin (Nv + 1) → EuclideanSpace ℝ ι :=
  fun i j => coarseStoredEval hJ s h z m stored (dirApproxValNode hNv s h i j)

/-- The one-sided derivatives at the validation nodes. -/
def dirApproxValDerivative : Fin J → Fin (Nv + 1) → EuclideanSpace ℝ ι :=
  fun i j => dirApproxCandidateDerivative hJ s h m stored i (dirApproxValNode hNv s h i j)

/-- **Residual validation of the stored candidate**: one coarse estimate at each distinct validation node
(`2 (J Nv + 1)` evaluations), the stored one-sided derivatives, and the statistic `max |dZ - m̂|`. -/
def dirApproxResidualProgram (g : Fin J → Fin (Nv + 1) → E × E) :
    ScoreProgram ι (ApproxResidualRecord J Nv ι) :=
  (dirApproxGridProgram .coarse a (dirApproxValNode hNv s h)
      (dirApproxValPoint hJ hNv s h z m stored) g).map fun est =>
    ⟨est, dirApproxValDerivative hJ hNv s h m stored,
      approxResidualStatistic (dirApproxValDerivative hJ hNv s h m stored) est⟩

/-- Residual validation makes exactly `2 (J Nv + 1)` evaluations. -/
theorem dirApproxResidualProgram_exactCalls (hJ0 : 0 < J) (g : Fin J → Fin (Nv + 1) → E × E) :
    ExactCalls (2 * (J * Nv + 1)) (dirApproxResidualProgram hJ hNv s h z m stored a g) := by
  have := (dirApproxGridProgram_exactCalls .coarse a (dirApproxValNode hNv s h)
    (dirApproxValPoint hJ hNv s h z m stored) hJ0 (by omega) g).map
      (fun est : Fin J → Fin (Nv + 1) → E =>
        (⟨est, dirApproxValDerivative hJ hNv s h m stored,
          approxResidualStatistic (dirApproxValDerivative hJ hNv s h m stored) est⟩ :
            ApproxResidualRecord J Nv ι))
  unfold dirApproxResidualProgram
  simpa [approxBranchCount] using this

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted validation record. -/
def dirApproxResidualPotentialRecord (g : Fin J → Fin (Nv + 1) → E × E) :
    ApproxResidualRecord J Nv ι :=
  ⟨dirApproxGridValues .coarse a (dirApproxValNode hNv s h)
      (dirApproxValPoint hJ hNv s h z m stored) score g,
    dirApproxValDerivative hJ hNv s h m stored,
    approxResidualStatistic (dirApproxValDerivative hJ hNv s h m stored)
      (dirApproxGridValues .coarse a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h z m stored) score g)⟩

def dirApproxResidualEvents (g : Fin J → Fin (Nv + 1) → E × E) : List (ScoreEvent ι) :=
  dirApproxGridEvents .coarse a (dirApproxValNode hNv s h) (dirApproxValPoint hJ hNv s h z m stored)
    score g

theorem run_dirApproxResidualProgram (g : Fin J → Fin (Nv + 1) → E × E) :
    run score (dirApproxResidualProgram hJ hNv s h z m stored a g) =
      (dirApproxResidualPotentialRecord hJ hNv s h z m stored a score g,
        dirApproxResidualEvents hJ hNv s h z m stored a score g) := by
  unfold dirApproxResidualProgram dirApproxResidualPotentialRecord dirApproxResidualEvents
  rw [run_map, run_dirApproxGridProgram .coarse a _ _ score (by omega) g]

theorem dirApproxResidualEvents_length (hJ0 : 0 < J) (g : Fin J → Fin (Nv + 1) → E × E) :
    (dirApproxResidualEvents hJ hNv s h z m stored a score g).length = 2 * (J * Nv + 1) := by
  have := (dirApproxResidualProgram_exactCalls hJ hNv s h z m stored a hJ0 g).run_length score
  rwa [run_dirApproxResidualProgram] at this

/-! #### The stored derivative is a genuine one-sided derivative -/

theorem hasDerivWithinAt_dirApproxStored (hh : 0 < h) (i : Fin J) {u : ℝ}
    (hu : u ∈ directCoarsePanel J s h i) :
    HasDerivWithinAt (coarseStoredEval hJ s h z m stored)
      (dirApproxCandidateDerivative hJ s h m stored i u) (directCoarsePanel J s h i) u := by
  have hE := (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt (s := directCoarsePanel J s h i)
  cases stored with
  | none =>
    have hf : coarseStoredEval hJ s h z m (none : CoarseStored J ι) = directEulerCurve s z m :=
      funext fun u => coarseStoredEval_none hJ s h z m u
    rw [hf]
    simpa [dirApproxCandidateDerivative] using hE
  | some d =>
    have hC := hasDerivWithinAt_directCoarseNodalIntegral hJ s hh d i hu
    have hf : coarseStoredEval hJ s h z m (some d) = fun u =>
        directEulerCurve s z m u + directCoarseNodalIntegral hJ s h d u := rfl
    rw [hf]
    unfold dirApproxCandidateDerivative
    exact hE.add hC

include hNv in
/-- **The executed acceptance is the existing residual test** `ResidualTestAccepts` with
`κ = 1 / (8 C_L log J_val)`, `J_val = Nv + 1`: the statistic is at most `κ ε` exactly when every nodal
residual is. -/
theorem dirApproxResidualAccepts_iff (CL ε : ℝ) (hCL : 0 < CL) (hε : 0 ≤ ε)
    (dZ mhat : Fin J → Fin (Nv + 1) → E) :
    approxAccepts (approxResidualStatistic dZ mhat) (approxResidualKappa CL Nv) ε = true ↔
      ResidualTestAccepts CL ε Nv dZ mhat :=
  approxResidualAccepts_iff hNv CL ε hCL hε dZ mhat

end Residual

end SqrtDiffusion.Algorithm.Execution
