import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgPrefix

/-! # `main_upper_v3`: auxiliary points with second moment tests, and residual validation

Algorithm `alg:approximate-coarse-step`, lines 4--6, of `main_upper_v3` with `eq:approximate-auxiliary-points`,
`sec:approximate-moment-test-construction` and `sec:validation-construction`.  Compared with the v2 programs of
`DirApproxProgAux.lean`, the estimates have no anchor query:

* the second moment test at the auxiliary point `(u₊, x^{aux})` is a cached covariance run (probes centred at the rescaled cache
  `e^{3h} m̂_s^cache`, `2 J_cov` evaluations) and the statistic `Ŝ_mom` of its retained first probe; the block of the `2 J²`
  tests stops at the first rejection;
* residual validation estimates the distinct validation nodes by one forward estimate each, centred at `e^{u - s} m̂_s^cache`
  (`J N_val + 1` evaluations, shared endpoints once), and compares with the stored one-sided derivatives.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### The test at one auxiliary point and the block -/

/-- An auxiliary point (index) with the cached covariance record of its second moment test. -/
abbrev DirApproxV3AuxRecord (Jc J : ℕ) (ι : Type u) [Fintype ι] :=
  Posterior.HullIndex J × DirApproxV3CovRecord Jc ι

section AuxTest
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
  (values : CoarseArray P.J ι)

/-- The second moment test at an auxiliary point accepts when `Ŝ_mom ≤ κmom L_h`, with the scale factor `v = e^{3h}`
and the cache `m`. -/
def dirApproxV3AuxAccept (r : DirApproxV3AuxRecord P.Jcov P.J ι) : Bool :=
  approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) m r.2.run) P.κmom P.L

/-- The second moment test at one auxiliary point: a cached covariance run at `x^{aux}` with probes centred at
`m̂_{u₊}^cache` (`2 J_cov` evaluations); the retained first probe needs no other evaluation. -/
def dirApproxV3AuxTestProgram (gc : Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (k : Posterior.HullIndex P.J) : ScoreProgram ι (DirApproxV3AuxRecord P.Jcov P.J ι) :=
  (dirApproxV3CovProgram (s + 3 * h) P.a (dirApproxAuxQueryPoint P hJ h z m values k)
      (dirApproxV3LookAheadCenter h m) P.Jcov gc).map fun c => (k, c)

/-- The block of the `2 J²` auxiliary tests of one update, in the order of `coarseAuxOrdinal`, stopping at the first
rejection. -/
def dirApproxV3AuxBlockProgram
    (gc : Posterior.HullIndex P.J → Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ScoreProgram ι (Bool × List (DirApproxV3AuxRecord P.Jcov P.J ι)) :=
  untilReject (dirApproxV3AuxAccept P h m) (2 * P.J ^ 2) fun l =>
    dirApproxV3AuxTestProgram P hJ s h z m values (gc ((coarseAuxOrdinal P.J).symm l))
      ((coarseAuxOrdinal P.J).symm l)

theorem dirApproxV3AuxTestProgram_exactCalls (gc : Fin P.Jcov → E × E) (k : Posterior.HullIndex P.J) :
    ExactCalls (2 * P.Jcov) (dirApproxV3AuxTestProgram P hJ s h z m values gc k) :=
  (dirApproxV3CovProgram_exactCalls _ _ _ _ _ _).map _

/-- The block makes at most `2 J² (2 J_cov)` evaluations. -/
theorem dirApproxV3AuxBlockProgram_atMost
    (gc : Posterior.HullIndex P.J → Fin P.Jcov → E × E) :
    CallsAtMost ((2 * P.J ^ 2) * (2 * P.Jcov)) (dirApproxV3AuxBlockProgram P hJ s h z m values gc) :=
  untilReject_atMost _ _ _ _ fun _ =>
    (dirApproxV3AuxTestProgram_exactCalls P hJ s h z m values _ _).atMost

/-- **A completed block makes `(number of reached tests) (2 J_cov)` evaluations**; it reaches at most `2 J²` tests, and
exactly `2 J²` when it returns success. -/
theorem dirApproxV3AuxBlockProgram_replies_count (gc : Posterior.HullIndex P.J → Fin P.Jcov → E × E)
    {r : Bool × List (DirApproxV3AuxRecord P.Jcov P.J ι)} {trace : List (ScoreEvent ι)}
    (hr : Replies (dirApproxV3AuxBlockProgram P hJ s h z m values gc) r trace) :
    trace.length = r.2.length * (2 * P.Jcov) ∧ r.2.length ≤ 2 * P.J ^ 2 ∧
      (r.1 = true → r.2.length = 2 * P.J ^ 2) :=
  untilReject_replies_count _ _ _ _
    (fun _ => dirApproxV3AuxTestProgram_exactCalls P hJ s h z m values _ _) hr

/-! #### Interpreted block -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted test at an auxiliary point. -/
def dirApproxV3AuxPotentialRecord (gc : Fin P.Jcov → E × E) (k : Posterior.HullIndex P.J) :
    DirApproxV3AuxRecord P.Jcov P.J ι :=
  (k, dirApproxV3CovRecordOf score (s + 3 * h) P.a (dirApproxAuxQueryPoint P hJ h z m values k)
    (dirApproxV3LookAheadCenter h m) P.Jcov gc)

/-- The raw events of the interpreted test at an auxiliary point. -/
def dirApproxV3AuxEvents (gc : Fin P.Jcov → E × E) (k : Posterior.HullIndex P.J) :
    List (ScoreEvent ι) :=
  dirApproxV3CovEvents score (s + 3 * h) P.a (dirApproxAuxQueryPoint P hJ h z m values k)
    (dirApproxV3LookAheadCenter h m) P.Jcov gc

theorem run_dirApproxV3AuxTestProgram (ha : 0 < P.a) (gc : Fin P.Jcov → E × E)
    (k : Posterior.HullIndex P.J) :
    run score (dirApproxV3AuxTestProgram P hJ s h z m values gc k) =
      (dirApproxV3AuxPotentialRecord P hJ s h z m values score gc k,
        dirApproxV3AuxEvents P hJ s h z m values score gc k) := by
  unfold dirApproxV3AuxTestProgram
  rw [run_map, run_dirApproxV3CovProgram score _ P.a ha]
  rfl

/-- The result of the interpreted block: the reached records, and whether all `2 J²` tests passed. -/
def dirApproxV3AuxBlockPotential (gc : Posterior.HullIndex P.J → Fin P.Jcov → E × E) :
    Bool × List (DirApproxV3AuxRecord P.Jcov P.J ι) :=
  untilRejectValues (dirApproxV3AuxAccept P h m) (2 * P.J ^ 2) fun l =>
    dirApproxV3AuxPotentialRecord P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
      ((coarseAuxOrdinal P.J).symm l)

/-- The raw events of the reached auxiliary tests, in order. -/
def dirApproxV3AuxBlockEvents (gc : Posterior.HullIndex P.J → Fin P.Jcov → E × E) :
    List (ScoreEvent ι) :=
  ((List.ofFn fun l : Fin (2 * P.J ^ 2) =>
      dirApproxV3AuxEvents P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
        ((coarseAuxOrdinal P.J).symm l)).take
    (dirApproxV3AuxBlockPotential P hJ s h z m values score gc).2.length).flatten

theorem run_dirApproxV3AuxBlockProgram (ha : 0 < P.a)
    (gc : Posterior.HullIndex P.J → Fin P.Jcov → E × E) :
    run score (dirApproxV3AuxBlockProgram P hJ s h z m values gc) =
      (dirApproxV3AuxBlockPotential P hJ s h z m values score gc,
        dirApproxV3AuxBlockEvents P hJ s h z m values score gc) := by
  unfold dirApproxV3AuxBlockProgram dirApproxV3AuxBlockPotential dirApproxV3AuxBlockEvents
  exact approxRun_untilReject score (dirApproxV3AuxAccept P h m) (2 * P.J ^ 2) _ _ _
    (fun l => run_dirApproxV3AuxTestProgram P hJ s h z m values score ha _ _)

/-- A block returns exactly a prefix of the potential records, ending at the first rejection. -/
theorem dirApproxV3AuxBlockPotential_prefix (gc : Posterior.HullIndex P.J → Fin P.Jcov → E × E) :
    (dirApproxV3AuxBlockPotential P hJ s h z m values score gc).2 =
      (List.ofFn fun l : Fin (2 * P.J ^ 2) =>
        dirApproxV3AuxPotentialRecord P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
          ((coarseAuxOrdinal P.J).symm l)).take
        (dirApproxV3AuxBlockPotential P hJ s h z m values score gc).2.length := by
  unfold dirApproxV3AuxBlockPotential
  exact untilRejectValues_take _ _ _

end AuxTest

/-! ### Residual validation -/

section Residual
variable {J : ℕ} (hJ : 2 ≤ J) {Nv : ℕ} (hNv : 0 < Nv) (s h : ℝ)
  (z m : EuclideanSpace ℝ ι) (stored : CoarseStored J ι) (a : ℝ)

/-- **Residual validation of the stored candidate** (v3): one forward estimate at each distinct validation node
(`J N_val + 1` evaluations), centred at `e^{u - s} m̂_s^cache`, the stored one-sided derivatives, and the statistic
`max |dZ - m̂|`. -/
def dirApproxV3ResidualProgram (g : Fin J → Fin (Nv + 1) → EuclideanSpace ℝ ι) :
    ScoreProgram ι (ApproxResidualRecord J Nv ι) :=
  (dirApproxV3GridProgram s m a (dirApproxValNode hNv s h)
      (dirApproxValPoint hJ hNv s h z m stored) g).map fun est =>
    ⟨est, dirApproxValDerivative hJ hNv s h m stored,
      approxResidualStatistic (dirApproxValDerivative hJ hNv s h m stored) est⟩

/-- Residual validation makes exactly `J N_val + 1` evaluations. -/
theorem dirApproxV3ResidualProgram_exactCalls (hJ0 : 0 < J) (g : Fin J → Fin (Nv + 1) → E) :
    ExactCalls (J * Nv + 1) (dirApproxV3ResidualProgram hJ hNv s h z m stored a g) := by
  have := (dirApproxV3GridProgram_exactCalls s m a (dirApproxValNode hNv s h)
    (dirApproxValPoint hJ hNv s h z m stored) hJ0 (by omega) g).map
      (fun est : Fin J → Fin (Nv + 1) → E =>
        (⟨est, dirApproxValDerivative hJ hNv s h m stored,
          approxResidualStatistic (dirApproxValDerivative hJ hNv s h m stored) est⟩ :
            ApproxResidualRecord J Nv ι))
  unfold dirApproxV3ResidualProgram
  simpa using this

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted validation record. -/
def dirApproxV3ResidualPotentialRecord (g : Fin J → Fin (Nv + 1) → E) : ApproxResidualRecord J Nv ι :=
  ⟨dirApproxV3GridValues s m a (dirApproxValNode hNv s h)
      (dirApproxValPoint hJ hNv s h z m stored) score g,
    dirApproxValDerivative hJ hNv s h m stored,
    approxResidualStatistic (dirApproxValDerivative hJ hNv s h m stored)
      (dirApproxV3GridValues s m a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h z m stored) score g)⟩

def dirApproxV3ResidualEvents (g : Fin J → Fin (Nv + 1) → E) : List (ScoreEvent ι) :=
  dirApproxV3GridEvents s m a (dirApproxValNode hNv s h) (dirApproxValPoint hJ hNv s h z m stored)
    score g

theorem run_dirApproxV3ResidualProgram (g : Fin J → Fin (Nv + 1) → E) :
    run score (dirApproxV3ResidualProgram hJ hNv s h z m stored a g) =
      (dirApproxV3ResidualPotentialRecord hJ hNv s h z m stored a score g,
        dirApproxV3ResidualEvents hJ hNv s h z m stored a score g) := by
  unfold dirApproxV3ResidualProgram dirApproxV3ResidualPotentialRecord dirApproxV3ResidualEvents
  rw [run_map, run_dirApproxV3GridProgram s m a _ _ score (by omega) g]

theorem dirApproxV3ResidualEvents_length (hJ0 : 0 < J) (g : Fin J → Fin (Nv + 1) → E) :
    (dirApproxV3ResidualEvents hJ hNv s h z m stored a score g).length = J * Nv + 1 := by
  have := (dirApproxV3ResidualProgram_exactCalls hJ hNv s h z m stored a hJ0 g).run_length score
  rwa [run_dirApproxV3ResidualProgram] at this

end Residual

end SqrtDiffusion.Algorithm.Execution
