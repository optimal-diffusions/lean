import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgRound
import SqrtDiffusion.Algorithm.Execution.ApproxLocalStep
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliary

/-! # The prefix of the approximate coarse step: starting test, cache, Euler look-ahead test, mixed-time test

Latest `main_upper_v2`, Algorithm `alg:approximate-coarse-step`, lines 1--4, and Appendix
`sec:approximate-moment-test-construction`, `sec:approximate-mixed-time-construction`.

1. At `(s, z)` apply the acceptance rule to the covariance component `Ŝ_cov` of the second moment test
   (anchor and `J_cov` probe pairs, `1 + 2 J_cov` evaluations), tolerance `L_h`.  Reject: return `Fail`.
2. Retain the first positive probe `m̂_1^{est,+}` of that test as the cache `m̂_s^cache`.  There is no further
   estimate: the cache costs no evaluation.
3. At the Euler look-ahead point `(u₊, Z^E(u₊))`, `u₊ = s + 3h`, `Z^E(u₊) = z + (e^{3h} - 1) m̂_s^cache`,
   apply the second moment test: a covariance run (`1 + 2 J_cov` evaluations) and the statistic
   `Ŝ_mom = v⁻² Ŝ_cov + |v⁻¹ m̂_1^{est,+} - m̂_s^cache|²`, `v = e^{3h}`
   (`eq:approximate-moment-statistic`, built from the existing covariance run and its retained first
   probe; see `dirApproxMomentStatistic`).  Reject: `Fail`.
4. The mixed-time Jeffreys test with the cache (four evaluations, existing `approxMixedProgram`).

Each test uses fresh Gaussians and a rejection returns immediately; draws of later stages are not read
(`DirApproxProgNoninterference.lean`).  `dirApproxMomentStatistic_start`: at `(s, z)` with the retained cache,
`Ŝ_mom = Ŝ_cov`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### Generic interpreted covariance records -/

/-- The interpreted covariance record program, for arbitrary precision `a > 0`, probe count and draws. -/
theorem dirApproxRun_covarianceRecord (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u a : ℝ)
    (ha : 0 < a) (x : EuclideanSpace ℝ ι) (Jc : ℕ)
    (g : EuclideanSpace ℝ ι × (Fin Jc → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    run score (approxCovarianceRecordProgram u a x Jc g) =
      (approxCovarianceRecordOf score u a x Jc g, approxCovarianceEvents score u a x Jc g) :=
  run_approxCovarianceRecordProgram score u a ha x Jc g

/-- A covariance test makes `1 + 2 J_cov` evaluations. -/
theorem dirApproxCovarianceEvents_length (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u a : ℝ) (ha : 0 < a) (x : EuclideanSpace ℝ ι) (Jc : ℕ)
    (g : EuclideanSpace ℝ ι × (Fin Jc → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    (approxCovarianceEvents score u a x Jc g).length = 1 + 2 * Jc := by
  have h1 := approxCovariance_run_length u a x score g.1 Jc g.2
  rw [run_approxCovarianceProgram u a x score ha g.1 Jc g.2] at h1
  exact h1

/-! ### Constants of one coarse step -/

/-- The numbers read by the coarse local step.  `J` is the number of Chebyshev--Lobatto nodes per panel and
of dyadic panels; the program is built from `2 ≤ J`.  The second moment test has critical value `κmom L`,
the mixed-time test `κmix ℓmix`, residual validation `κres ε` with `κres = 1 / (8 C_L log J_val)`,
`J_val = Nval + 1`.  The values are fixed by `eq:schedule` and the order of choice of Appendix
`app:parameters`; no margin is verified here. -/
structure DirApproxParams where
  /-- number `J` of dyadic panels and of nodes per panel -/
  J : ℕ
  /-- number `J_cov` of covariance probe pairs -/
  Jcov : ℕ
  /-- number `K_Pic` of Picard iterations -/
  K : ℕ
  /-- `J_val = Nval + 1` validation nodes per panel -/
  Nval : ℕ
  /-- precision `a_h` of every posterior mean estimate and probe -/
  a : ℝ
  /-- auxiliary-point constant `C_*` -/
  Cstar : ℝ
  /-- auxiliary-point ellipse parameter `ρ_J = 1 + c_ρ / J` -/
  ρ : ℝ
  /-- second moment tolerance `L_h` -/
  L : ℝ
  κmom : ℝ
  /-- tolerance `𝔏₂⁻¹` of the mixed-time Jeffreys test -/
  ℓmix : ℝ
  κmix : ℝ
  /-- residual tolerance `ε_h` -/
  ε : ℝ
  κres : ℝ

/-! ### The draws of one coarse step -/

/-- All Gaussian draws that one coarse local step may read; each is read only if its stage is reached.
There is no draw for the cache (it is a probe of the starting test), for the Euler look-ahead estimate or for
the estimate at an auxiliary point (the second moment test uses the probes of its covariance run). -/
structure DirApproxCoarseSeeds (P : DirApproxParams) (ι : Type u) [Fintype ι] where
  startCov : EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  eulerCov : EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  mixed : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  rounds : ℕ → Fin P.J → Fin P.J → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  auxCov : ℕ → Posterior.HullIndex P.J →
    EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  residual : Fin P.J → Fin (P.Nval + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι

/-! ### The second moment statistic -/

/-- The first positive probe `m̂_1^{est,+}` of a covariance run (`0` if there is no probe pair). -/
def dirApproxFirstProbe {Jc : ℕ} (r : Tests.CovarianceRun (ι := ι) Jc) : EuclideanSpace ℝ ι :=
  if hJ : 0 < Jc then r.plusEstimates ⟨0, hJ⟩ else 0

/-- `Ŝ_mom = v⁻² Ŝ_cov + |v⁻¹ m̂_1^{est,+} - m̂_s^cache|²` (`eq:approximate-moment-statistic`): the
covariance statistic of the run and its retained first positive probe, at scale factor `v = e^{u - s}`. -/
def dirApproxMomentStatistic {Jc : ℕ} (v : ℝ) (cache : EuclideanSpace ℝ ι)
    (r : Tests.CovarianceRun (ι := ι) Jc) : ℝ :=
  (v⁻¹) ^ 2 * r.statistic + ‖v⁻¹ • dirApproxFirstProbe r - cache‖ ^ 2

/-- At the starting point (`v = 1`) with the retained cache the mean term vanishes: `Ŝ_mom = Ŝ_cov`. -/
theorem dirApproxMomentStatistic_start {Jc : ℕ} (r : Tests.CovarianceRun (ι := ι) Jc) :
    dirApproxMomentStatistic 1 (dirApproxFirstProbe r) r = r.statistic := by
  simp [dirApproxMomentStatistic]

/-! ### Prefix results -/

/-- The data computed so far, by rejecting stage; `ready` is not a local sample.  The cache is
`dirApproxFirstProbe c0.run`. -/
inductive DirApproxPrefixResult (Jc : ℕ) (ι : Type u) [Fintype ι] where
  | startRejected (c0 : ApproxCovarianceRecord Jc ι)
  | eulerRejected (c0 : ApproxCovarianceRecord Jc ι) (c1 : ApproxCovarianceRecord Jc ι)
  | mixedRejected (c0 : ApproxCovarianceRecord Jc ι) (c1 : ApproxCovarianceRecord Jc ι)
      (mix : ApproxMixedRecord ι)
  | ready (c0 : ApproxCovarianceRecord Jc ι) (c1 : ApproxCovarianceRecord Jc ι)
      (mix : ApproxMixedRecord ι)

namespace DirApproxPrefixResult
variable {Jc : ℕ}

def isReady : DirApproxPrefixResult Jc ι → Bool
  | .ready .. => true
  | _ => false

/-- Score evaluations of the prefix as a function of the rejecting stage. -/
def count (Jc : ℕ) : DirApproxPrefixResult Jc ι → ℕ
  | .startRejected _ => 1 + 2 * Jc
  | .eulerRejected .. => (1 + 2 * Jc) + (1 + 2 * Jc)
  | .mixedRejected .. => (1 + 2 * Jc) + (1 + 2 * Jc) + 4
  | .ready .. => (1 + 2 * Jc) + (1 + 2 * Jc) + 4

end DirApproxPrefixResult

variable (P : DirApproxParams) (s h : ℝ) (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)

/-- Stages 3 and 4 after the starting test `c0` accepted: the second moment test at the Euler look-ahead
point and the mixed-time test, both with the cache `dirApproxFirstProbe c0.run`. -/
def dirApproxPrefixAfterStart (c0 : ApproxCovarianceRecord P.Jcov ι) :
    ScoreProgram ι (DirApproxPrefixResult P.Jcov ι) :=
  (approxCovarianceRecordProgram (s + 3 * h) P.a
      (Tests.cachedEulerPoint z (dirApproxFirstProbe c0.run) (Real.exp (3 * h))) P.Jcov sd.eulerCov).bind
    fun c1 =>
      if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) (dirApproxFirstProbe c0.run) c1.run)
          P.κmom P.L then
        (approxMixedProgram s z (dirApproxFirstProbe c0.run) (Real.exp (3 * h)) P.a sd.mixed).map
          fun mix =>
            if approxAccepts mix.statistic P.κmix P.ℓmix then .ready c0 c1 mix
            else .mixedRejected c0 c1 mix
      else .done (.eulerRejected c0 c1)

/-- The prefix of the coarse step with immediate rejection. -/
def dirApproxPrefixProgram : ScoreProgram ι (DirApproxPrefixResult P.Jcov ι) :=
  (approxCovarianceRecordProgram s P.a z P.Jcov sd.startCov).bind fun c0 =>
    if approxAccepts c0.run.statistic P.κmom P.L then dirApproxPrefixAfterStart P s h z sd c0
    else .done (.startRejected c0)

theorem dirApproxPrefixAfterStart_atMost (c0 : ApproxCovarianceRecord P.Jcov ι) :
    CallsAtMost ((1 + 2 * P.Jcov) + 4) (dirApproxPrefixAfterStart P s h z sd c0) := by
  have hc := approxCovarianceRecordProgram_exactCalls (s + 3 * h) P.a
    (Tests.cachedEulerPoint z (dirApproxFirstProbe c0.run) (Real.exp (3 * h))) P.Jcov sd.eulerCov
  have hm := approxMixedProgram_exactCalls s z (dirApproxFirstProbe c0.run) (Real.exp (3 * h)) P.a sd.mixed
  unfold dirApproxPrefixAfterStart
  refine CallsAtMost.bind hc.atMost _ fun c1 => ?_
  split
  · exact (hm.map _).atMost
  · exact .done _ _

/-- The prefix makes at most `6 + 4 J_cov` evaluations. -/
theorem dirApproxPrefixProgram_atMost :
    CallsAtMost ((1 + 2 * P.Jcov) + ((1 + 2 * P.Jcov) + 4)) (dirApproxPrefixProgram P s h z sd) := by
  have hc := approxCovarianceRecordProgram_exactCalls s P.a z P.Jcov sd.startCov
  unfold dirApproxPrefixProgram
  refine CallsAtMost.bind hc.atMost _ fun c0 => ?_
  split
  · exact dirApproxPrefixAfterStart_atMost P s h z sd c0
  · exact (CallsAtMost.done _ _).mono (Nat.zero_le _)

/-! ### Interpreted prefix -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted prefix. -/
def dirApproxPrefixPotential : DirApproxPrefixResult P.Jcov ι :=
  let c0 := approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov
  if approxAccepts c0.run.statistic P.κmom P.L then
    let cache := dirApproxFirstProbe c0.run
    let zE := Tests.cachedEulerPoint z cache (Real.exp (3 * h))
    let c1 := approxCovarianceRecordOf score (s + 3 * h) P.a zE P.Jcov sd.eulerCov
    if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache c1.run) P.κmom P.L then
      let mix := approxMixedRecordOf score s z cache (Real.exp (3 * h)) P.a sd.mixed
      if approxAccepts mix.statistic P.κmix P.ℓmix then .ready c0 c1 mix
      else .mixedRejected c0 c1 mix
    else .eulerRejected c0 c1
  else .startRejected c0

/-- The raw events of the interpreted prefix: only the reached stages. -/
def dirApproxPrefixEvents : List (ScoreEvent ι) :=
  let c0 := approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov
  approxCovarianceEvents score s P.a z P.Jcov sd.startCov ++
    if approxAccepts c0.run.statistic P.κmom P.L then
      let cache := dirApproxFirstProbe c0.run
      let zE := Tests.cachedEulerPoint z cache (Real.exp (3 * h))
      let c1 := approxCovarianceRecordOf score (s + 3 * h) P.a zE P.Jcov sd.eulerCov
      approxCovarianceEvents score (s + 3 * h) P.a zE P.Jcov sd.eulerCov ++
        if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache c1.run) P.κmom P.L then
          [scoreEvent score (approxMixedEvaluation s z cache 1 P.a sd.mixed.1),
           scoreEvent score (approxMixedEvaluation s z cache 1 P.a (-sd.mixed.1)),
           scoreEvent score (approxMixedEvaluation s z cache (Real.exp (3 * h)) P.a sd.mixed.2),
           scoreEvent score (approxMixedEvaluation s z cache (Real.exp (3 * h)) P.a (-sd.mixed.2))]
        else []
    else []

/-- **Interpreted prefix with immediate rejection.**  The result is the potential record of the reached
stages; a rejection at a stage leaves the later draws unread. -/
theorem run_dirApproxPrefixProgram (ha : 0 < P.a) :
    run score (dirApproxPrefixProgram P s h z sd) =
      (dirApproxPrefixPotential P s h z sd score, dirApproxPrefixEvents P s h z sd score) := by
  unfold dirApproxPrefixProgram
  simp only [run_bind, dirApproxRun_covarianceRecord score _ P.a ha]
  by_cases h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κmom P.L = true
  · simp only [h0, ite_true]
    unfold dirApproxPrefixAfterStart
    simp only [run_bind, dirApproxRun_covarianceRecord score _ P.a ha]
    by_cases h1 : approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h))
        (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
        (approxCovarianceRecordOf score (s + 3 * h) P.a
          (Tests.cachedEulerPoint z
            (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
            (Real.exp (3 * h))) P.Jcov sd.eulerCov).run) P.κmom P.L = true
    · simp only [h1, ite_true, run_map, run_approxMixedProgram]
      by_cases h3 : approxAccepts (approxMixedRecordOf score s z
          (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
          (Real.exp (3 * h)) P.a sd.mixed).statistic P.κmix P.ℓmix = true
      · simp [dirApproxPrefixPotential, dirApproxPrefixEvents, h0, h1, h3]
      · simp [dirApproxPrefixPotential, dirApproxPrefixEvents, h0, h1, h3]
    · simp [ScoreProgram.run, dirApproxPrefixPotential, dirApproxPrefixEvents, h0, h1]
  · simp [ScoreProgram.run, dirApproxPrefixPotential, dirApproxPrefixEvents, h0]

/-- **Exact evaluation count of the interpreted prefix, including early rejection**: the number of raw
events is the count of the stage that returned. -/
theorem dirApproxPrefixEvents_length (ha : 0 < P.a) :
    (dirApproxPrefixEvents P s h z sd score).length =
      (dirApproxPrefixPotential P s h z sd score).count P.Jcov := by
  have hc := fun u x g => dirApproxCovarianceEvents_length score u P.a ha x P.Jcov g
  unfold dirApproxPrefixEvents dirApproxPrefixPotential
  by_cases h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κmom P.L = true
  · by_cases h1 : approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h))
        (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
        (approxCovarianceRecordOf score (s + 3 * h) P.a
          (Tests.cachedEulerPoint z
            (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
            (Real.exp (3 * h))) P.Jcov sd.eulerCov).run) P.κmom P.L = true
    · by_cases h3 : approxAccepts (approxMixedRecordOf score s z
          (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
          (Real.exp (3 * h)) P.a sd.mixed).statistic P.κmix P.ℓmix = true
      · simp [h0, h1, h3, hc, DirApproxPrefixResult.count]
        omega
      · simp [h0, h1, h3, hc, DirApproxPrefixResult.count]
        omega
    · simp [h0, h1, hc, DirApproxPrefixResult.count]
  · simp [h0, hc, DirApproxPrefixResult.count]

/-- A non-ready prefix is the whole result; the cache of a ready prefix is the first probe of the starting
test. -/
theorem dirApproxPrefixPotential_ready_cache (c0 c1 mix)
    (hr : dirApproxPrefixPotential P s h z sd score = .ready c0 c1 mix) :
    c0 = approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov := by
  unfold dirApproxPrefixPotential at hr
  dsimp only at hr
  split_ifs at hr
  cases hr
  rfl

end SqrtDiffusion.Algorithm.Execution
