import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgStep

/-! # `main_upper_v3`: raw cache, forward estimates, cached covariance runs, grids and Picard rounds

Manuscript `main_upper_v3` (`f4882dc`), `appendix_algorithmic_details.tex`, "Posterior mean estimation from scores" and
Algorithm `alg:approximate-coarse-step`.  New v3 variants beside the v2 programs of `DirApproxProg*.lean`
(nothing there is edited); the plan and the diff against v2 are in `docs/implementation/T5-v3-prefix.md`.

* **The raw cache** `m̂_s^cache = m̂_s(z)`: one normalized score evaluation at the starting point (`dirApproxV3CacheProgram`),
  evaluated first.  It has no Gaussian draw.
* **Forward estimate** (`dirApproxV3ForwardProgram`): the sole query `x^est = (x + a m̂_u^cache + √a G)/b` at the time `u + log b`
  and the estimate `m̂^est = b⁻¹ m̂_{u+log b}(x^est)` of `sec:posterior-mean-estimation`, one evaluation, centred at the (rescaled) cache.
  Its value is `Tests.covarianceProbeEstimate (Oracle.normalizedField score) u a x c G` with `c = m̂_u^cache`.  There is no anchor query.
* **Cached covariance run** (`dirApproxV3CovProgram`): the probes `x_i^{est,±}` centred at `c`, `2 J_cov` evaluations, interpreted as the
  existing `Tests.runCovarianceCached`.
* **Grid and Picard round**: one forward estimate per distinct nominal point of the direct mesh (shared panel endpoints once,
  `dirApproxOwner`), each centred at `e^{u - s} m̂_s^cache`; a round costs `J (J - 1) + 1` evaluations.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### The raw cache -/

/-- The raw cache evaluation: the query `(s, z)` itself. -/
def dirApproxV3CacheEvaluation (s : ℝ) (z : E) : Oracle.ScoreEvaluation (ι := ι) := ⟨s, z⟩

/-- `m̂_s^cache = m̂_s(z)`: one score evaluation, no randomness. -/
def dirApproxV3CacheProgram (s : ℝ) (z : E) : ScoreProgram ι E :=
  normalizedAsk (dirApproxV3CacheEvaluation s z)

theorem dirApproxV3CacheProgram_exactCalls (s : ℝ) (z : E) :
    ExactCalls 1 (dirApproxV3CacheProgram s z) :=
  normalizedAsk_exactCalls _

theorem run_dirApproxV3CacheProgram (score : ℝ → E → E) (s : ℝ) (z : E) :
    run score (dirApproxV3CacheProgram s z) =
      (Oracle.normalizedField score s z, [scoreEvent score (dirApproxV3CacheEvaluation s z)]) := by
  simp only [dirApproxV3CacheProgram, run_normalizedAsk]
  rfl

/-! ### The forward estimate -/

/-- The estimate `m̂^est = b⁻¹ m̂_{u+log b}(x^est)` at `(u, x)` centred at `c = m̂_u^cache`, with the fresh Gaussian `g`:
one evaluation at the query point `x^est = (x + a c + √a g)/b`. -/
def dirApproxV3ForwardProgram (u a : ℝ) (x c g : E) : ScoreProgram ι E :=
  (normalizedAsk (approxProbeEvaluation u a x c g)).map fun m => (Oracle.queryScale a)⁻¹ • m

theorem dirApproxV3ForwardProgram_exactCalls (u a : ℝ) (x c g : E) :
    ExactCalls 1 (dirApproxV3ForwardProgram u a x c g) :=
  (normalizedAsk_exactCalls _).map _

theorem run_dirApproxV3ForwardProgram (score : ℝ → E → E) (u a : ℝ) (x c g : E) :
    run score (dirApproxV3ForwardProgram u a x c g) =
      (Tests.covarianceProbeEstimate (Oracle.normalizedField score) u a x c g,
        [scoreEvent score (approxProbeEvaluation u a x c g)]) := by
  simp only [dirApproxV3ForwardProgram, run_map, run_normalizedAsk]
  rfl

/-! ### The cached covariance run -/

/-- A cached covariance run at the nominal point `(time, point)`, with the centre `center = m̂_time^cache` and the `J` probe pairs
actually used (there is no anchor draw). -/
structure DirApproxV3CovRecord (J : ℕ) (ι : Type u) [Fintype ι] where
  time : ℝ
  point : EuclideanSpace ℝ ι
  center : EuclideanSpace ℝ ι
  seeds : Fin J → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  run : Tests.CovarianceRun (ι := ι) J

/-- The cached covariance run at `(u, x)` centred at `c`: `2 J` evaluations, wrapped with its nominal point. -/
def dirApproxV3CovProgram (u a : ℝ) (x c : E) (J : ℕ) (gs : Fin J → E × E) :
    ScoreProgram ι (DirApproxV3CovRecord J ι) :=
  (approxCovarianceCachedProgram u a x c J gs).map fun r => ⟨u, x, c, gs, r⟩

theorem dirApproxV3CovProgram_exactCalls (u a : ℝ) (x c : E) (J : ℕ) (gs : Fin J → E × E) :
    ExactCalls (2 * J) (dirApproxV3CovProgram u a x c J gs) :=
  (approxCovarianceCachedProgram_exactCalls u a x c J gs).map _

/-- The covariance record of the interpreted run. -/
def dirApproxV3CovRecordOf (score : ℝ → E → E) (u a : ℝ) (x c : E) (J : ℕ) (gs : Fin J → E × E) :
    DirApproxV3CovRecord J ι :=
  ⟨u, x, c, gs, Tests.runCovarianceCached (Oracle.normalizedField score) u a x c J gs⟩

/-- The raw events of the interpreted run: the probes in `Fin` order, positive then negative. -/
def dirApproxV3CovEvents (score : ℝ → E → E) (u a : ℝ) (x c : E) (J : ℕ) (gs : Fin J → E × E) :
    List (ScoreEvent ι) :=
  approxProbeEvents u a x score c J gs

theorem run_dirApproxV3CovProgram (score : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x c : E) (J : ℕ)
    (gs : Fin J → E × E) :
    run score (dirApproxV3CovProgram u a x c J gs) =
      (dirApproxV3CovRecordOf score u a x c J gs, dirApproxV3CovEvents score u a x c J gs) := by
  simp only [dirApproxV3CovProgram, run_map, run_approxCovarianceCachedProgram u a x score ha]
  rfl

theorem dirApproxV3CovEvents_length (score : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x c : E) (J : ℕ)
    (gs : Fin J → E × E) : (dirApproxV3CovEvents score u a x c J gs).length = 2 * J := by
  have := (dirApproxV3CovProgram_exactCalls u a x c J gs).run_length score
  rwa [run_dirApproxV3CovProgram score u a ha] at this

/-- The center of the probes is the stored one. -/
theorem dirApproxV3CovRecordOf_anchor (score : ℝ → E → E) (u a : ℝ) (x c : E) (J : ℕ)
    (gs : Fin J → E × E) : (dirApproxV3CovRecordOf score u a x c J gs).run.anchor = c := rfl

/-! ### The grid of forward estimates at distinct nominal points -/

section Grid
variable {J n : ℕ} (s : ℝ) (cache : EuclideanSpace ℝ ι) (a : ℝ) (node : Fin J → Fin n → ℝ)
  (pt : Fin J → Fin n → EuclideanSpace ℝ ι)

/-- The estimate at one slot centred at the rescaled cache `e^{node - s} m̂_s^cache`; a shared endpoint is not
evaluated again (placeholder `0`, overwritten in `dirApproxFill`). -/
def dirApproxV3GridSlotProgram (g : E) (i : Fin J) (j : Fin n) : ScoreProgram ι E :=
  if i.val ≠ 0 ∧ j.val = 0 then .done 0 else
    dirApproxV3ForwardProgram (node i j) a (pt i j) (Real.exp (node i j - s) • cache) g

/-- The estimates at all distinct nominal points `(node i j, pt i j)`, with the Gaussian `g i j` of each unshared slot. -/
def dirApproxV3GridProgram (g : Fin J → Fin n → E) : ScoreProgram ι (Fin J → Fin n → E) :=
  (ScoreProgram.sequence J fun i => ScoreProgram.sequence n fun j =>
      dirApproxV3GridSlotProgram s cache a node pt (g i j) i j).map dirApproxFill

theorem dirApproxV3GridSlotProgram_exactCalls (g : E) (i : Fin J) (j : Fin n) :
    ExactCalls (dirApproxSlotCount .fine i j) (dirApproxV3GridSlotProgram s cache a node pt g i j) := by
  unfold dirApproxV3GridSlotProgram dirApproxSlotCount
  split_ifs
  · exact ExactCalls.done _
  · exact dirApproxV3ForwardProgram_exactCalls _ _ _ _ _

/-- **A grid of forward estimates costs `J (n - 1) + 1` evaluations.** -/
theorem dirApproxV3GridProgram_exactCalls (hJ : 0 < J) (hn : 0 < n) (g : Fin J → Fin n → E) :
    ExactCalls (J * (n - 1) + 1) (dirApproxV3GridProgram s cache a node pt g) := by
  have hin (i : Fin J) := approxExactCalls_sequenceSum (ι := ι) n
    (fun j => dirApproxSlotCount .fine i j)
    (fun j => dirApproxV3GridSlotProgram s cache a node pt (g i j) i j)
    (fun j => dirApproxV3GridSlotProgram_exactCalls s cache a node pt (g i j) i j)
  have hout := approxExactCalls_sequenceSum (ι := ι) J
    (fun i => ∑ j : Fin n, dirApproxSlotCount .fine i j)
    (fun i => ScoreProgram.sequence n fun j => dirApproxV3GridSlotProgram s cache a node pt (g i j) i j)
    hin
  rw [dirApproxSlotCount_sum .fine hJ hn] at hout
  unfold dirApproxV3GridProgram
  simpa [approxBranchCount] using hout.map dirApproxFill

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The estimate value at a slot. -/
def dirApproxV3GridValue (g : E) (i : Fin J) (j : Fin n) : E :=
  Tests.covarianceProbeEstimate (Oracle.normalizedField score) (node i j) a (pt i j)
    (Real.exp (node i j - s) • cache) g

/-- The raw events of a slot: none at a shared endpoint. -/
def dirApproxV3GridSlotEvents (g : E) (i : Fin J) (j : Fin n) : List (ScoreEvent ι) :=
  if i.val ≠ 0 ∧ j.val = 0 then [] else
    [scoreEvent score (approxProbeEvaluation (node i j) a (pt i j) (Real.exp (node i j - s) • cache) g)]

/-- The array of estimates: every slot reads the value of its owner. -/
def dirApproxV3GridValues (g : Fin J → Fin n → E) : Fin J → Fin n → E :=
  fun i j => dirApproxV3GridValue s cache a node pt score
    (g (dirApproxOwner i j).1 (dirApproxOwner i j).2) (dirApproxOwner i j).1 (dirApproxOwner i j).2

/-- The raw events of a grid: panels in order, nodes in order within a panel. -/
def dirApproxV3GridEvents (g : Fin J → Fin n → E) : List (ScoreEvent ι) :=
  (List.ofFn fun i : Fin J => (List.ofFn fun j : Fin n =>
    dirApproxV3GridSlotEvents s cache a node pt score (g i j) i j).flatten).flatten

theorem run_dirApproxV3GridSlotProgram (g : E) (i : Fin J) (j : Fin n) :
    run score (dirApproxV3GridSlotProgram s cache a node pt g i j) =
      (if i.val ≠ 0 ∧ j.val = 0 then 0 else dirApproxV3GridValue s cache a node pt score g i j,
       dirApproxV3GridSlotEvents s cache a node pt score g i j) := by
  unfold dirApproxV3GridSlotProgram dirApproxV3GridSlotEvents dirApproxV3GridValue
  split_ifs with h
  · rfl
  · rw [run_dirApproxV3ForwardProgram]

theorem run_dirApproxV3GridProgram (hn : 2 ≤ n) (g : Fin J → Fin n → E) :
    run score (dirApproxV3GridProgram s cache a node pt g) =
      (dirApproxV3GridValues s cache a node pt score g,
        dirApproxV3GridEvents s cache a node pt score g) := by
  unfold dirApproxV3GridProgram dirApproxV3GridEvents
  rw [run_map, run_sequence]
  simp only [run_sequence, run_dirApproxV3GridSlotProgram]
  refine Prod.ext ?_ rfl
  dsimp only
  funext i j
  have hu := dirApproxOwner_unshared hn i j
  simp only [dirApproxFill, dirApproxV3GridValues, hu, ↓reduceIte]

theorem dirApproxV3GridValues_apply (g : Fin J → Fin n → E) (i : Fin J) (j : Fin n)
    (hs : ¬ (i.val ≠ 0 ∧ j.val = 0)) :
    dirApproxV3GridValues s cache a node pt score g i j =
      dirApproxV3GridValue s cache a node pt score (g i j) i j := by
  unfold dirApproxV3GridValues
  rw [dirApproxOwner_of_unshared i j hs]

theorem dirApproxV3GridEvents_length (hJ : 0 < J) (hn : 2 ≤ n) (g : Fin J → Fin n → E) :
    (dirApproxV3GridEvents s cache a node pt score g).length = J * (n - 1) + 1 := by
  have := (dirApproxV3GridProgram_exactCalls s cache a node pt hJ (by omega) g).run_length score
  rwa [run_dirApproxV3GridProgram s cache a node pt score hn] at this

end Grid

/-! ### Picard rounds on the direct dyadic mesh -/

section Rounds
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι) (a : ℝ)

/-- The evaluations of one v3 Picard round: one forward estimate per distinct node, `J (J - 1) + 1`. -/
def dirApproxV3RoundCount (J : ℕ) : ℕ := J * (J - 1) + 1

/-- The centered nodal data of one Picard update: every distinct node is estimated once from the previous stored
curve by a forward estimate centred at the rescaled cache, and the rescaled cache is subtracted. -/
def dirApproxV3RoundDataProgram (previous : CoarseStored J ι) (g : Fin J → Fin J → E) :
    ScoreProgram ι (CoarseArray J ι) :=
  (dirApproxV3GridProgram s m a (coarseNode hJ s h) (dirApproxNodePoint hJ s h z m previous) g).map
    fun est i j => est i j - Real.exp (coarseNode hJ s h i j - s) • m

theorem dirApproxV3RoundDataProgram_exactCalls (previous : CoarseStored J ι) (g : Fin J → Fin J → E) :
    ExactCalls (dirApproxV3RoundCount J) (dirApproxV3RoundDataProgram hJ s h z m a previous g) :=
  (dirApproxV3GridProgram_exactCalls s m a _ _ (by omega) (by omega) g).map _

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The nodal data of the interpreted round. -/
def dirApproxV3RoundData (previous : CoarseStored J ι) (g : Fin J → Fin J → E) : CoarseArray J ι :=
  fun i j => dirApproxV3GridValues s m a (coarseNode hJ s h) (dirApproxNodePoint hJ s h z m previous)
    score g i j - Real.exp (coarseNode hJ s h i j - s) • m

/-- The raw events of the interpreted round. -/
def dirApproxV3RoundEvents (previous : CoarseStored J ι) (g : Fin J → Fin J → E) :
    List (ScoreEvent ι) :=
  dirApproxV3GridEvents s m a (coarseNode hJ s h) (dirApproxNodePoint hJ s h z m previous) score g

/-- The stored curve after `K` rounds (pure denotation), the round `k` reading `g k` only. -/
def dirApproxV3StoredRecurrence (g : ℕ → Fin J → Fin J → E) : ℕ → CoarseStored J ι
  | 0 => none
  | K + 1 => some (dirApproxV3RoundData hJ s h z m a score (dirApproxV3StoredRecurrence g K) (g K))

theorem run_dirApproxV3RoundDataProgram (previous : CoarseStored J ι) (g : Fin J → Fin J → E) :
    run score (dirApproxV3RoundDataProgram hJ s h z m a previous g) =
      (dirApproxV3RoundData hJ s h z m a score previous g,
        dirApproxV3RoundEvents hJ s h z m a score previous g) := by
  unfold dirApproxV3RoundDataProgram dirApproxV3RoundData dirApproxV3RoundEvents
  rw [run_map, run_dirApproxV3GridProgram s m a _ _ score (by omega) g]

theorem dirApproxV3RoundEvents_length (previous : CoarseStored J ι) (g : Fin J → Fin J → E) :
    (dirApproxV3RoundEvents hJ s h z m a score previous g).length = dirApproxV3RoundCount J :=
  dirApproxV3GridEvents_length s m a _ _ score (by omega) (by omega) g

end Rounds

end SqrtDiffusion.Algorithm.Execution
