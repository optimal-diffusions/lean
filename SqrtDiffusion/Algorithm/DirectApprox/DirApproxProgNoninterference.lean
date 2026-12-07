import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgSemantics

/-! # Unreached stages do not read their draws (direct mesh)

Early rejection of the coarse local step: a rejection at a stage fixes the result and the raw trace as
functions of the draws of the earlier stages only.  The statements compare two draw families that agree on the
stages that were reached.  `dirApproxLoopProgram_congr` and `dirApproxCoarseProgram_truncate` express, at the
level of programs, that only the first `K_Pic` rounds are read.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd sd' : DirApproxCoarseSeeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- A non-ready prefix leaves no round, no stored curve and no residual in the result, and no further
events. -/
theorem dirApproxCoarse_run_of_not_ready (ha : 0 < P.a)
    (hr : (dirApproxPrefixPotential P s h z sd score).isReady = false) :
    run score (dirApproxCoarseProgram P hJ hNv s h z sd) =
      (⟨dirApproxPrefixPotential P s h z sd score, [], none, false, none, false⟩,
        dirApproxPrefixEvents P s h z sd score) := by
  rw [run_dirApproxCoarseProgram P hJ hNv s h z sd score ha]
  unfold dirApproxCoarsePotential dirApproxCoarseEvents
  generalize dirApproxPrefixPotential P s h z sd score = pr at hr ⊢
  cases pr <;> simp_all [DirApproxPrefixResult.isReady]

/-- **Rejection of the starting test** reads no other draw. -/
theorem dirApproxCoarse_startRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov)
    (h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κmom P.L = false) :
    run score (dirApproxCoarseProgram P hJ hNv s h z sd) =
      run score (dirApproxCoarseProgram P hJ hNv s h z sd') := by
  have h0' : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd'.startCov).run.statistic
      P.κmom P.L = false := by rw [← hst]; exact h0
  have e : ∀ t : DirApproxCoarseSeeds P ι,
      approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov t.startCov).run.statistic
        P.κmom P.L = false →
      run score (dirApproxCoarseProgram P hJ hNv s h z t) =
        (⟨.startRejected (approxCovarianceRecordOf score s P.a z P.Jcov t.startCov), [], none,
          false, none, false⟩,
          approxCovarianceEvents score s P.a z P.Jcov t.startCov) := by
    intro t ht
    rw [dirApproxCoarse_run_of_not_ready P hJ hNv s h z t score ha (by
      simp [dirApproxPrefixPotential, ht, DirApproxPrefixResult.isReady])]
    simp [dirApproxPrefixPotential, dirApproxPrefixEvents, ht]
  rw [e sd h0, e sd' h0', hst]

/-- **Rejection of the second moment test at the Euler look-ahead point** reads only the draws of the
starting test and of that test. -/
theorem dirApproxCoarse_eulerRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov) (he : sd.eulerCov = sd'.eulerCov)
    (h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κmom P.L = true)
    (h1 : approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h))
        (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
        (approxCovarianceRecordOf score (s + 3 * h) P.a
          (Tests.cachedEulerPoint z
            (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
            (Real.exp (3 * h))) P.Jcov sd.eulerCov).run) P.κmom P.L = false) :
    run score (dirApproxCoarseProgram P hJ hNv s h z sd) =
      run score (dirApproxCoarseProgram P hJ hNv s h z sd') := by
  have e : ∀ t : DirApproxCoarseSeeds P ι, t.startCov = sd.startCov → t.eulerCov = sd.eulerCov →
      run score (dirApproxCoarseProgram P hJ hNv s h z t) =
        run score (dirApproxCoarseProgram P hJ hNv s h z sd) := by
    intro t h₁ h₂
    have hp : dirApproxPrefixPotential P s h z t score = dirApproxPrefixPotential P s h z sd score ∧
        dirApproxPrefixEvents P s h z t score = dirApproxPrefixEvents P s h z sd score := by
      simp [dirApproxPrefixPotential, dirApproxPrefixEvents, h₁, h₂, h0, h1]
    rw [dirApproxCoarse_run_of_not_ready P hJ hNv s h z t score ha (by
        rw [hp.1]; simp [dirApproxPrefixPotential, h0, h1, DirApproxPrefixResult.isReady]),
      dirApproxCoarse_run_of_not_ready P hJ hNv s h z sd score ha (by
        simp [dirApproxPrefixPotential, h0, h1, DirApproxPrefixResult.isReady]), hp.1, hp.2]
  exact (e sd' hst.symm he.symm).symm

/-- **Rejection of the mixed-time test** reads no draw of the rounds or of the residual test. -/
theorem dirApproxCoarse_mixedRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov) (he : sd.eulerCov = sd'.eulerCov) (hm : sd.mixed = sd'.mixed)
    (h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κmom P.L = true)
    (h1 : approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h))
        (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
        (approxCovarianceRecordOf score (s + 3 * h) P.a
          (Tests.cachedEulerPoint z
            (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
            (Real.exp (3 * h))) P.Jcov sd.eulerCov).run) P.κmom P.L = true)
    (h3 : approxAccepts (approxMixedRecordOf score s z
        (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run)
        (Real.exp (3 * h)) P.a sd.mixed).statistic P.κmix P.ℓmix = false) :
    run score (dirApproxCoarseProgram P hJ hNv s h z sd) =
      run score (dirApproxCoarseProgram P hJ hNv s h z sd') := by
  have e : ∀ t : DirApproxCoarseSeeds P ι, t.startCov = sd.startCov → t.eulerCov = sd.eulerCov →
      t.mixed = sd.mixed →
      run score (dirApproxCoarseProgram P hJ hNv s h z t) =
        run score (dirApproxCoarseProgram P hJ hNv s h z sd) := by
    intro t h₁ h₂ h₃
    have hp : dirApproxPrefixPotential P s h z t score = dirApproxPrefixPotential P s h z sd score ∧
        dirApproxPrefixEvents P s h z t score = dirApproxPrefixEvents P s h z sd score := by
      simp [dirApproxPrefixPotential, dirApproxPrefixEvents, h₁, h₂, h₃, h0, h1, h3]
    rw [dirApproxCoarse_run_of_not_ready P hJ hNv s h z t score ha (by
        rw [hp.1]; simp [dirApproxPrefixPotential, h0, h1, h3, DirApproxPrefixResult.isReady]),
      dirApproxCoarse_run_of_not_ready P hJ hNv s h z sd score ha (by
        simp [dirApproxPrefixPotential, h0, h1, h3, DirApproxPrefixResult.isReady]), hp.1, hp.2]
  exact (e sd' hst.symm he.symm hm.symm).symm

/-- Rounds are read in order: the loop's result depends only on the draws of the rounds it can reach. -/
theorem dirApproxLoopPotential_congr (m : EuclideanSpace ℝ ι) (n k₀ : ℕ)
    (previous : CoarseStored P.J ι)
    (hr : ∀ k, k₀ ≤ k → k < k₀ + n → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k₀ ≤ k → k < k₀ + n → sd.auxCov k = sd'.auxCov k) :
    dirApproxLoopPotential P hJ s h z m sd score n k₀ previous =
      dirApproxLoopPotential P hJ s h z m sd' score n k₀ previous ∧
    dirApproxLoopEvents P hJ s h z m sd score n k₀ previous =
      dirApproxLoopEvents P hJ s h z m sd' score n k₀ previous := by
  induction n generalizing k₀ previous with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h1 := hr k₀ le_rfl (by omega)
    have h2 := hc k₀ le_rfl (by omega)
    have ht := ih (k₀ + 1) (some (dirApproxRoundData hJ s h z m P.a score previous (sd.rounds k₀)))
      (fun k hk hk' => hr k (by omega) (by omega)) (fun k hk hk' => hc k (by omega) (by omega))
    rw [h1] at ht
    constructor
    · simp only [dirApproxLoopPotential, h1, h2]
      rw [ht.1]
    · simp only [dirApproxLoopEvents, h1, h2]
      rw [ht.2]

/-- The loop program reads only the draws of the rounds it can reach. -/
theorem dirApproxLoopProgram_congr (m : EuclideanSpace ℝ ι) (n k₀ : ℕ)
    (previous : CoarseStored P.J ι)
    (hr : ∀ k, k₀ ≤ k → k < k₀ + n → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k₀ ≤ k → k < k₀ + n → sd.auxCov k = sd'.auxCov k) :
    dirApproxLoopProgram P hJ s h z m sd n k₀ previous =
      dirApproxLoopProgram P hJ s h z m sd' n k₀ previous := by
  induction n generalizing k₀ previous with
  | zero => rfl
  | succ n ih =>
    have h1 := hr k₀ le_rfl (by omega)
    have h2 := hc k₀ le_rfl (by omega)
    have ht := fun d => ih (k₀ + 1) (some d) (fun k hk hk' => hr k (by omega) (by omega))
      (fun k hk hk' => hc k (by omega) (by omega))
    simp only [dirApproxLoopProgram, h1, h2, ht]

theorem dirApproxPrefixProgram_congr (h0 : sd.startCov = sd'.startCov) (h2 : sd.eulerCov = sd'.eulerCov)
    (h4 : sd.mixed = sd'.mixed) :
    dirApproxPrefixProgram P s h z sd = dirApproxPrefixProgram P s h z sd' := by
  simp only [dirApproxPrefixProgram, dirApproxPrefixAfterStart, h0, h2, h4]

/-- **The program reads only the first `K_Pic` rounds.**  Two draw families that agree on the prefix, the
first `K_Pic` rounds, their auxiliary draws and the validation draws give the same program. -/
theorem dirApproxCoarseProgram_congr (hs0 : sd.startCov = sd'.startCov) (hs1 : sd.eulerCov = sd'.eulerCov)
    (hs2 : sd.mixed = sd'.mixed) (hr : ∀ k, k < P.K → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k < P.K → sd.auxCov k = sd'.auxCov k) (hres : sd.residual = sd'.residual) :
    dirApproxCoarseProgram P hJ hNv s h z sd = dirApproxCoarseProgram P hJ hNv s h z sd' := by
  have hp := dirApproxPrefixProgram_congr P s h z sd sd' hs0 hs1 hs2
  have hl (m : EuclideanSpace ℝ ι) :=
    dirApproxLoopProgram_congr P hJ s h z sd sd' m P.K 0 none (fun k _ hk => hr k (by omega))
      (fun k _ hk => hc k (by omega))
  unfold dirApproxCoarseProgram
  rw [hp]
  congr 1
  funext pr
  cases pr <;> simp only [hl, hres]

end SqrtDiffusion.Algorithm.Execution
