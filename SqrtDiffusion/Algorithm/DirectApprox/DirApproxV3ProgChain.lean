import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgRows

/-! # `main_upper_v3`: the unconditional ("virtual") chain of the coarse step

For a starting point `z` and actual seeds `sd`, the records and statistics of every stage computed as if all earlier stages had
been reached, in the style of `DirApproxProgVirtual.lean`.  In v3 the cache `dirApproxV3Cache score s z = m̂_s(z)` depends on the
starting point only: it is not a function of any draw.  Every other quantity at a stage depends only on `z` and the draws of the
stages up to and including it.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

section Chain
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3Seeds P ι)

/-- The raw cache `m̂_s^cache = m̂_s(z)`. -/
def dirApproxV3Cache (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Oracle.normalizedField score s z

/-- The starting test (unconditionally computed): probes centred at the cache. -/
def dirApproxV3VStart : DirApproxV3CovRecord P.Jcov ι :=
  dirApproxV3CovRecordOf score s P.a z (dirApproxV3Cache score s z) P.Jcov sd.startCov

/-- The Euler look-ahead point `Z^E(u₊) = z + (e^{3h} - 1) m̂_s^cache`. -/
def dirApproxV3VEulerPoint : EuclideanSpace ℝ ι :=
  Tests.cachedEulerPoint z (dirApproxV3Cache score s z) (Real.exp (3 * h))

/-- The covariance record at the Euler look-ahead point, probes centred at `e^{3h} m̂_s^cache`. -/
def dirApproxV3VEuler : DirApproxV3CovRecord P.Jcov ι :=
  dirApproxV3CovRecordOf score (s + 3 * h) P.a (dirApproxV3VEulerPoint s h score z)
    (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) P.Jcov sd.eulerCov

/-- The stored curve before round `k` (`none` is the Euler curve), computed unconditionally. -/
def dirApproxV3VStoredBefore (k : ℕ) : CoarseStored P.J ι :=
  dirApproxV3StoredRecurrence hJ s h z (dirApproxV3Cache score s z) P.a score sd.rounds k

/-- The nodal data of round `k` (unconditionally computed). -/
def dirApproxV3VRoundData (k : ℕ) : CoarseArray P.J ι :=
  dirApproxV3RoundData hJ s h z (dirApproxV3Cache score s z) P.a score
    (dirApproxV3VStoredBefore P hJ s h score z sd k) (sd.rounds k)

/-- The auxiliary point `(k, p)`. -/
def dirApproxV3VAuxPoint (k : ℕ) (p : Posterior.HullIndex P.J) : EuclideanSpace ℝ ι :=
  dirApproxAuxQueryPoint P hJ h z (dirApproxV3Cache score s z) (dirApproxV3VRoundData P hJ s h score z sd k) p

/-- The second moment statistic at the auxiliary point `(k, p)`. -/
def dirApproxV3VAuxStat (k : ℕ) (p : Posterior.HullIndex P.J) : ℝ :=
  dirApproxMomentStatistic (Real.exp (3 * h)) (dirApproxV3Cache score s z)
    (dirApproxV3CovRecordOf score (s + 3 * h) P.a (dirApproxV3VAuxPoint P hJ s h score z sd k p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) P.Jcov (sd.auxCov k p)).run

/-- The second moment statistic at the Euler look-ahead point. -/
def dirApproxV3VEulerStat : ℝ :=
  dirApproxMomentStatistic (Real.exp (3 * h)) (dirApproxV3Cache score s z)
    (dirApproxV3VEuler P s h score z sd).run

/-- The mixed-time record (unconditionally computed), with the cache. -/
def dirApproxV3VMixed : ApproxMixedRecord ι :=
  approxMixedRecordOf score s z (dirApproxV3Cache score s z) (Real.exp (3 * h)) P.a sd.mixed

/-- The residual statistic of the final candidate `Z^{[K_Pic]}`. -/
def dirApproxV3VResidualStat : ℝ :=
  (dirApproxV3ResidualPotentialRecord hJ hNv s h z (dirApproxV3Cache score s z)
    (dirApproxV3VStoredBefore P hJ s h score z sd P.K) P.a score sd.residual).statistic

end Chain

/-! ### Congruence: which draws each quantity reads -/

section Congr
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd sd' : DirApproxV3Seeds P ι)

/-- **The cache reads no draw.** -/
theorem dirApproxV3Cache_congr : dirApproxV3Cache score s z = dirApproxV3Cache score s z := rfl

theorem dirApproxV3VStoredBefore_congr (k : ℕ) (hr : ∀ j, j < k → sd.rounds j = sd'.rounds j) :
    dirApproxV3VStoredBefore P hJ s h score z sd k = dirApproxV3VStoredBefore P hJ s h score z sd' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun j hj => hr j (by omega))
    simp only [dirApproxV3VStoredBefore, dirApproxV3StoredRecurrence] at ih' ⊢
    rw [ih', hr k (by omega)]

theorem dirApproxV3VRoundData_congr (k : ℕ) (hr : ∀ j, j ≤ k → sd.rounds j = sd'.rounds j) :
    dirApproxV3VRoundData P hJ s h score z sd k = dirApproxV3VRoundData P hJ s h score z sd' k := by
  unfold dirApproxV3VRoundData
  rw [dirApproxV3VStoredBefore_congr P hJ s h score z sd sd' k (fun j hj => hr j (by omega)), hr k le_rfl]

theorem dirApproxV3VAuxStat_congr (k : ℕ) (hr : ∀ j, j ≤ k → sd.rounds j = sd'.rounds j)
    (p : Posterior.HullIndex P.J) (hac : sd.auxCov k p = sd'.auxCov k p) :
    dirApproxV3VAuxStat P hJ s h score z sd k p = dirApproxV3VAuxStat P hJ s h score z sd' k p := by
  unfold dirApproxV3VAuxStat dirApproxV3VAuxPoint
  rw [dirApproxV3VRoundData_congr P hJ s h score z sd sd' k hr, hac]

end Congr

end SqrtDiffusion.Algorithm.Execution
