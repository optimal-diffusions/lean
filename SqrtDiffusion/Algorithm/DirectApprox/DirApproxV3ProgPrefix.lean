import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgBase

/-! # `main_upper_v3`: the prefix of the coarse step (raw cache, starting `Ŝ_cov`, Euler second moment test, mixed-time test)

Algorithm `alg:approximate-coarse-step` of `main_upper_v3` (`f4882dc`), lines 1--3, with
`sec:posterior-mean-estimation`, `sec:approximate-moment-test-construction` and
`sec:approximate-mixed-time-construction`:

1. evaluate the **raw cache** `m̂_s^cache = m̂_s(z)` (one evaluation, no Gaussian draw);
2. starting test: `Ŝ_cov` only, the `J_cov` probe pairs centred at the cache
   (`x_i^{est,±} = (z + a m̂_s^cache + √a G_i^±)/b`, `2 J_cov` evaluations); the cache is fixed before the probes and is
   never overwritten; reject: `Fail`;
3. second moment test at `(u₊, Z^E(u₊))`, `u₊ = s + 3h`, `Z^E(u₊) = z + (e^{3h} - 1) m̂_s^cache`: the probes are centred at the
   rescaled cache `m̂_{u₊}^cache = e^{3h} m̂_s^cache` (`2 J_cov` evaluations), statistic
   `Ŝ_mom = v⁻² Ŝ_cov + |v⁻¹ m̂_1^{est,+} - m̂_s^cache|²`, `v = e^{3h}` (`dirApproxMomentStatistic`, reused from v2);
4. the mixed-time Jeffreys test with the cache (four evaluations, existing `approxMixedProgram`).

Exact evaluation count by rejecting stage: `1 + 2 J_cov`, `1 + 4 J_cov`, `5 + 4 J_cov` (mixed rejection and ready).
A rejection returns immediately; draws of later stages are not read.  There is no draw for the cache.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### The draws of one v3 coarse step -/

/-- All Gaussian draws that one v3 coarse local step may read.  There is no draw for the cache (a raw evaluation), no anchor
draw in a covariance run, and one Gaussian per Picard node, per validation node, and per probe sign. -/
structure DirApproxV3Seeds (P : DirApproxParams) (ι : Type u) [Fintype ι] where
  startCov : Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  eulerCov : Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  mixed : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  rounds : ℕ → Fin P.J → Fin P.J → EuclideanSpace ℝ ι
  auxCov : ℕ → Posterior.HullIndex P.J → Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  residual : Fin P.J → Fin (P.Nval + 1) → EuclideanSpace ℝ ι

/-! ### Prefix results -/

/-- The data computed so far, by rejecting stage; `ready` is not a local sample.  Every stage keeps the raw cache. -/
inductive DirApproxV3PrefixResult (Jc : ℕ) (ι : Type u) [Fintype ι] where
  | startRejected (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord Jc ι)
  | eulerRejected (cache : EuclideanSpace ℝ ι) (c0 c1 : DirApproxV3CovRecord Jc ι)
  | mixedRejected (cache : EuclideanSpace ℝ ι) (c0 c1 : DirApproxV3CovRecord Jc ι)
      (mix : ApproxMixedRecord ι)
  | ready (cache : EuclideanSpace ℝ ι) (c0 c1 : DirApproxV3CovRecord Jc ι) (mix : ApproxMixedRecord ι)

namespace DirApproxV3PrefixResult
variable {Jc : ℕ}

def isReady : DirApproxV3PrefixResult Jc ι → Bool
  | .ready .. => true
  | _ => false

/-- The raw cache evaluated at the start of the step. -/
def cache : DirApproxV3PrefixResult Jc ι → EuclideanSpace ℝ ι
  | .startRejected c .. => c
  | .eulerRejected c .. => c
  | .mixedRejected c .. => c
  | .ready c .. => c

/-- Score evaluations of the prefix as a function of the rejecting stage. -/
def count (Jc : ℕ) : DirApproxV3PrefixResult Jc ι → ℕ
  | .startRejected .. => 1 + 2 * Jc
  | .eulerRejected .. => 1 + 2 * Jc + 2 * Jc
  | .mixedRejected .. => 1 + 2 * Jc + 2 * Jc + 4
  | .ready .. => 1 + 2 * Jc + 2 * Jc + 4

end DirApproxV3PrefixResult

section Prefix
variable (P : DirApproxParams) (s h : ℝ) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3Seeds P ι)

/-- The rescaled cache `m̂_{s+3h}^cache = e^{3h} m̂_s^cache` that centres the probes at the look-ahead time. -/
def dirApproxV3LookAheadCenter (h : ℝ) (cache : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Real.exp (3 * h) • cache

theorem dirApproxV3LookAheadCenter_eq (s h : ℝ) (cache : EuclideanSpace ℝ ι) :
    dirApproxV3LookAheadCenter h cache = Real.exp ((s + 3 * h) - s) • cache := by
  unfold dirApproxV3LookAheadCenter
  congr 2
  ring

/-- Stages 3 and 4 after the starting test `c0` accepted. -/
def dirApproxV3PrefixAfterStart (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord P.Jcov ι) :
    ScoreProgram ι (DirApproxV3PrefixResult P.Jcov ι) :=
  (dirApproxV3CovProgram (s + 3 * h) P.a (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
      (dirApproxV3LookAheadCenter h cache) P.Jcov sd.eulerCov).bind fun c1 =>
    if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache c1.run) P.κmom P.L then
      (approxMixedProgram s z cache (Real.exp (3 * h)) P.a sd.mixed).map fun mix =>
        if approxAccepts mix.statistic P.κmix P.ℓmix then .ready cache c0 c1 mix
        else .mixedRejected cache c0 c1 mix
    else .done (.eulerRejected cache c0 c1)

/-- **The v3 prefix with immediate rejection**: the raw cache, then the starting `Ŝ_cov` test centred at it, then the Euler
look-ahead second moment test and the mixed-time test. -/
def dirApproxV3PrefixProgram : ScoreProgram ι (DirApproxV3PrefixResult P.Jcov ι) :=
  (dirApproxV3CacheProgram s z).bind fun cache =>
    (dirApproxV3CovProgram s P.a z cache P.Jcov sd.startCov).bind fun c0 =>
      if approxAccepts c0.run.statistic P.κmom P.L then dirApproxV3PrefixAfterStart P s h z sd cache c0
      else .done (.startRejected cache c0)

theorem dirApproxV3PrefixAfterStart_atMost (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord P.Jcov ι) :
    CallsAtMost (2 * P.Jcov + 4) (dirApproxV3PrefixAfterStart P s h z sd cache c0) := by
  have hc := dirApproxV3CovProgram_exactCalls (s + 3 * h) P.a
    (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) (dirApproxV3LookAheadCenter h cache) P.Jcov sd.eulerCov
  have hm := approxMixedProgram_exactCalls s z cache (Real.exp (3 * h)) P.a sd.mixed
  unfold dirApproxV3PrefixAfterStart
  refine CallsAtMost.bind hc.atMost _ fun c1 => ?_
  split
  · exact (hm.map _).atMost
  · exact .done _ _

/-- The prefix makes at most `5 + 4 J_cov` evaluations. -/
theorem dirApproxV3PrefixProgram_atMost :
    CallsAtMost (1 + (2 * P.Jcov + (2 * P.Jcov + 4))) (dirApproxV3PrefixProgram P s h z sd) := by
  unfold dirApproxV3PrefixProgram
  refine CallsAtMost.bind (dirApproxV3CacheProgram_exactCalls s z).atMost _ fun cache => ?_
  refine CallsAtMost.bind (dirApproxV3CovProgram_exactCalls s P.a z cache P.Jcov sd.startCov).atMost _
    fun c0 => ?_
  split
  · exact dirApproxV3PrefixAfterStart_atMost P s h z sd cache c0
  · exact (CallsAtMost.done _ _).mono (Nat.zero_le _)

/-! ### Interpreted prefix -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted prefix. -/
def dirApproxV3PrefixPotential : DirApproxV3PrefixResult P.Jcov ι :=
  let cache := Oracle.normalizedField score s z
  let c0 := dirApproxV3CovRecordOf score s P.a z cache P.Jcov sd.startCov
  if approxAccepts c0.run.statistic P.κmom P.L then
    let zE := Tests.cachedEulerPoint z cache (Real.exp (3 * h))
    let c1 := dirApproxV3CovRecordOf score (s + 3 * h) P.a zE (dirApproxV3LookAheadCenter h cache) P.Jcov
      sd.eulerCov
    if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache c1.run) P.κmom P.L then
      let mix := approxMixedRecordOf score s z cache (Real.exp (3 * h)) P.a sd.mixed
      if approxAccepts mix.statistic P.κmix P.ℓmix then .ready cache c0 c1 mix
      else .mixedRejected cache c0 c1 mix
    else .eulerRejected cache c0 c1
  else .startRejected cache c0

/-- The raw events of the interpreted prefix: only the reached stages. -/
def dirApproxV3PrefixEvents : List (ScoreEvent ι) :=
  let cache := Oracle.normalizedField score s z
  let c0 := dirApproxV3CovRecordOf score s P.a z cache P.Jcov sd.startCov
  scoreEvent score (dirApproxV3CacheEvaluation s z) ::
    (dirApproxV3CovEvents score s P.a z cache P.Jcov sd.startCov ++
      if approxAccepts c0.run.statistic P.κmom P.L then
        let zE := Tests.cachedEulerPoint z cache (Real.exp (3 * h))
        let c1 := dirApproxV3CovRecordOf score (s + 3 * h) P.a zE (dirApproxV3LookAheadCenter h cache) P.Jcov
          sd.eulerCov
        dirApproxV3CovEvents score (s + 3 * h) P.a zE (dirApproxV3LookAheadCenter h cache) P.Jcov
            sd.eulerCov ++
          if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache c1.run) P.κmom P.L then
            [scoreEvent score (approxMixedEvaluation s z cache 1 P.a sd.mixed.1),
             scoreEvent score (approxMixedEvaluation s z cache 1 P.a (-sd.mixed.1)),
             scoreEvent score (approxMixedEvaluation s z cache (Real.exp (3 * h)) P.a sd.mixed.2),
             scoreEvent score (approxMixedEvaluation s z cache (Real.exp (3 * h)) P.a (-sd.mixed.2))]
          else []
      else [])

/-- **Interpreted v3 prefix with immediate rejection.**  The result is the potential record of the reached stages; a
rejection at a stage leaves the later draws unread. -/
theorem run_dirApproxV3PrefixProgram (ha : 0 < P.a) :
    run score (dirApproxV3PrefixProgram P s h z sd) =
      (dirApproxV3PrefixPotential P s h z sd score, dirApproxV3PrefixEvents P s h z sd score) := by
  unfold dirApproxV3PrefixProgram
  simp only [run_bind, run_dirApproxV3CacheProgram, run_dirApproxV3CovProgram score s P.a ha]
  by_cases h0 : approxAccepts (dirApproxV3CovRecordOf score s P.a z (Oracle.normalizedField score s z)
      P.Jcov sd.startCov).run.statistic P.κmom P.L = true
  · simp only [h0, ite_true]
    unfold dirApproxV3PrefixAfterStart
    simp only [run_bind, run_dirApproxV3CovProgram score _ P.a ha]
    by_cases h1 : approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) (Oracle.normalizedField score s z)
        (dirApproxV3CovRecordOf score (s + 3 * h) P.a
          (Tests.cachedEulerPoint z (Oracle.normalizedField score s z) (Real.exp (3 * h)))
          (dirApproxV3LookAheadCenter h (Oracle.normalizedField score s z)) P.Jcov sd.eulerCov).run)
        P.κmom P.L = true
    · simp only [h1, ite_true, run_map, run_approxMixedProgram]
      by_cases h3 : approxAccepts (approxMixedRecordOf score s z (Oracle.normalizedField score s z)
          (Real.exp (3 * h)) P.a sd.mixed).statistic P.κmix P.ℓmix = true
      · simp [dirApproxV3PrefixPotential, dirApproxV3PrefixEvents, h0, h1, h3]
      · simp [dirApproxV3PrefixPotential, dirApproxV3PrefixEvents, h0, h1, h3]
    · simp [ScoreProgram.run, dirApproxV3PrefixPotential, dirApproxV3PrefixEvents, h0, h1]
  · simp [ScoreProgram.run, dirApproxV3PrefixPotential, dirApproxV3PrefixEvents, h0]

/-- **Exact evaluation count of the interpreted v3 prefix, including early rejection**: the number of raw events is the count of
the stage that returned (`1 + 2 J_cov`, `1 + 4 J_cov`, `5 + 4 J_cov`). -/
theorem dirApproxV3PrefixEvents_length (ha : 0 < P.a) :
    (dirApproxV3PrefixEvents P s h z sd score).length =
      (dirApproxV3PrefixPotential P s h z sd score).count P.Jcov := by
  have hc' := fun u x c g => dirApproxV3CovEvents_length score u P.a ha x c P.Jcov g
  unfold dirApproxV3PrefixEvents dirApproxV3PrefixPotential
  by_cases h0 : approxAccepts (dirApproxV3CovRecordOf score s P.a z (Oracle.normalizedField score s z)
      P.Jcov sd.startCov).run.statistic P.κmom P.L = true
  · by_cases h1 : approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) (Oracle.normalizedField score s z)
        (dirApproxV3CovRecordOf score (s + 3 * h) P.a
          (Tests.cachedEulerPoint z (Oracle.normalizedField score s z) (Real.exp (3 * h)))
          (dirApproxV3LookAheadCenter h (Oracle.normalizedField score s z)) P.Jcov sd.eulerCov).run)
        P.κmom P.L = true
    · by_cases h3 : approxAccepts (approxMixedRecordOf score s z (Oracle.normalizedField score s z)
          (Real.exp (3 * h)) P.a sd.mixed).statistic P.κmix P.ℓmix = true
      · simp [h0, h1, h3, hc', DirApproxV3PrefixResult.count]
        omega
      · simp [h0, h1, h3, hc', DirApproxV3PrefixResult.count]
        omega
    · simp [h0, h1, hc', DirApproxV3PrefixResult.count]
      omega
  · simp [h0, hc', DirApproxV3PrefixResult.count]
    omega

/-- The cache of every prefix result is the raw evaluation `m̂_s(z)`. -/
theorem dirApproxV3PrefixPotential_cache :
    (dirApproxV3PrefixPotential P s h z sd score).cache = Oracle.normalizedField score s z := by
  unfold dirApproxV3PrefixPotential
  dsimp only
  split_ifs <;> rfl

/-- A ready prefix keeps the starting record of the cache-centred run. -/
theorem dirApproxV3PrefixPotential_ready (cache c0 c1 mix)
    (hr : dirApproxV3PrefixPotential P s h z sd score = .ready cache c0 c1 mix) :
    cache = Oracle.normalizedField score s z ∧
      c0 = dirApproxV3CovRecordOf score s P.a z cache P.Jcov sd.startCov ∧
      c1 = dirApproxV3CovRecordOf score (s + 3 * h) P.a (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
        (dirApproxV3LookAheadCenter h cache) P.Jcov sd.eulerCov := by
  unfold dirApproxV3PrefixPotential at hr
  dsimp only at hr
  split_ifs at hr
  cases hr
  exact ⟨rfl, rfl, rfl⟩

end Prefix

end SqrtDiffusion.Algorithm.Execution
