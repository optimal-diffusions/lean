import SqrtDiffusion.Algorithm.Execution.ApproxFineStep

/-! # Unreached stages do not read their draws

Early rejection of the coarse local step: a rejection at a stage fixes the result and the raw
trace as functions of the draws of the earlier stages only.  The statements compare two draw
families that agree on the stages that were reached.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable {N M : ℕ} (hN : 0 < N) (P : ApproxStepParams) (hNv : 0 < P.Nval) (s h : ℝ)
  (mesh : Fin (M + 1) → ℝ) (z : EuclideanSpace ℝ ι) (sd sd' : ApproxCoarseSeeds P N M ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- A non-ready prefix leaves no round, no stored curve and no residual in the result, and no
further events. -/
theorem approxCoarse_run_of_not_ready (ha : 0 < P.a)
    (hr : (approxPrefixPotential P s h z sd score).isReady = false) :
    run score (approxCoarseProgram hN P hNv s h mesh z sd) =
      (⟨approxPrefixPotential P s h z sd score, [], none, false, none, false⟩,
        approxPrefixEvents P s h z sd score) := by
  rw [run_approxCoarseProgram hN P hNv s h mesh z sd score ha]
  unfold approxCoarsePotential approxCoarseEvents
  generalize approxPrefixPotential P s h z sd score = pr at hr ⊢
  cases pr <;> simp_all [ApproxPrefixResult.isReady]

/-- **Rejection of the covariance test at `(s, z)`** reads no other draw. -/
theorem approxCoarse_startRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov)
    (h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κcov P.L = false) :
    run score (approxCoarseProgram hN P hNv s h mesh z sd) =
      run score (approxCoarseProgram hN P hNv s h mesh z sd') := by
  have h0' : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd'.startCov).run.statistic
      P.κcov P.L = false := by rw [← hst]; exact h0
  have e : ∀ t : ApproxCoarseSeeds P N M ι,
      approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov t.startCov).run.statistic
        P.κcov P.L = false →
      run score (approxCoarseProgram hN P hNv s h mesh z t) =
        (⟨.startRejected (approxCovarianceRecordOf score s P.a z P.Jcov t.startCov), [], none,
          false, none, false⟩,
          approxCovarianceEvents score s P.a z P.Jcov t.startCov) := by
    intro t ht
    rw [approxCoarse_run_of_not_ready hN P hNv s h mesh z t score ha (by
      simp [approxPrefixPotential, ht, ApproxPrefixResult.isReady])]
    simp [approxPrefixPotential, approxPrefixEvents, ht]
  rw [e sd h0, e sd' h0', hst]

/-- **Rejection of the covariance test at the Euler look-ahead point** reads only the draws of the
covariance test at `(s, z)`, the cached estimate, and that test. -/
theorem approxCoarse_eulerCovRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov) (hc : sd.cache = sd'.cache)
    (he : sd.eulerCov = sd'.eulerCov)
    (h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κcov P.L = true)
    (h1 : approxAccepts (approxCovarianceRecordOf score (s + 3 * h) P.a
        (Tests.cachedEulerPoint z (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
          (Real.exp (3 * h))) P.Jcov sd.eulerCov).run.statistic P.κcov P.L = false) :
    run score (approxCoarseProgram hN P hNv s h mesh z sd) =
      run score (approxCoarseProgram hN P hNv s h mesh z sd') := by
  have e : ∀ t : ApproxCoarseSeeds P N M ι, t.startCov = sd.startCov → t.cache = sd.cache →
      t.eulerCov = sd.eulerCov →
      run score (approxCoarseProgram hN P hNv s h mesh z t) =
        run score (approxCoarseProgram hN P hNv s h mesh z sd) := by
    intro t h₁ h₂ h₃
    have hp : approxPrefixPotential P s h z t score = approxPrefixPotential P s h z sd score ∧
        approxPrefixEvents P s h z t score = approxPrefixEvents P s h z sd score := by
      simp [approxPrefixPotential, approxPrefixEvents, h₁, h₂, h₃, h0, h1]
    rw [approxCoarse_run_of_not_ready hN P hNv s h mesh z t score ha (by
        rw [hp.1]; simp [approxPrefixPotential, h0, h1, ApproxPrefixResult.isReady]),
      approxCoarse_run_of_not_ready hN P hNv s h mesh z sd score ha (by
        simp [approxPrefixPotential, h0, h1, ApproxPrefixResult.isReady]), hp.1, hp.2]
  exact (e sd' hst.symm hc.symm he.symm).symm

/-- **Rejection of the mean displacement test** reads no draw of the mixed-time test, of the
rounds, or of the residual test. -/
theorem approxCoarse_meanRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov) (hc : sd.cache = sd'.cache)
    (he : sd.eulerCov = sd'.eulerCov) (hee : sd.eulerEst = sd'.eulerEst)
    (h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κcov P.L = true)
    (h1 : approxAccepts (approxCovarianceRecordOf score (s + 3 * h) P.a
        (Tests.cachedEulerPoint z (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
          (Real.exp (3 * h))) P.Jcov sd.eulerCov).run.statistic P.κcov P.L = true)
    (h2 : approxAccepts (approxMeanDisplacement (Real.exp (3 * h))
          (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
          (approxEstimateRecordOf score .coarse (s + 3 * h) P.a
            (Tests.cachedEulerPoint z (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
              (Real.exp (3 * h))) sd.eulerEst)) P.κmd (Real.sqrt P.L) = false) :
    run score (approxCoarseProgram hN P hNv s h mesh z sd) =
      run score (approxCoarseProgram hN P hNv s h mesh z sd') := by
  have e : ∀ t : ApproxCoarseSeeds P N M ι, t.startCov = sd.startCov → t.cache = sd.cache →
      t.eulerCov = sd.eulerCov → t.eulerEst = sd.eulerEst →
      run score (approxCoarseProgram hN P hNv s h mesh z t) =
        run score (approxCoarseProgram hN P hNv s h mesh z sd) := by
    intro t h₁ h₂ h₃ h₄
    have hp : approxPrefixPotential P s h z t score = approxPrefixPotential P s h z sd score ∧
        approxPrefixEvents P s h z t score = approxPrefixEvents P s h z sd score := by
      simp [approxPrefixPotential, approxPrefixEvents, h₁, h₂, h₃, h₄, h0, h1, h2]
    rw [approxCoarse_run_of_not_ready hN P hNv s h mesh z t score ha (by
        rw [hp.1]; simp [approxPrefixPotential, h0, h1, h2, ApproxPrefixResult.isReady]),
      approxCoarse_run_of_not_ready hN P hNv s h mesh z sd score ha (by
        simp [approxPrefixPotential, h0, h1, h2, ApproxPrefixResult.isReady]), hp.1, hp.2]
  exact (e sd' hst.symm hc.symm he.symm hee.symm).symm

/-- **Rejection of the mixed-time test** reads no draw of the rounds or of the residual test. -/
theorem approxCoarse_mixedRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov) (hc : sd.cache = sd'.cache)
    (he : sd.eulerCov = sd'.eulerCov) (hee : sd.eulerEst = sd'.eulerEst)
    (hm : sd.mixed = sd'.mixed)
    (h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κcov P.L = true)
    (h1 : approxAccepts (approxCovarianceRecordOf score (s + 3 * h) P.a
        (Tests.cachedEulerPoint z (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
          (Real.exp (3 * h))) P.Jcov sd.eulerCov).run.statistic P.κcov P.L = true)
    (h2 : approxAccepts (approxMeanDisplacement (Real.exp (3 * h))
          (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
          (approxEstimateRecordOf score .coarse (s + 3 * h) P.a
            (Tests.cachedEulerPoint z (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
              (Real.exp (3 * h))) sd.eulerEst)) P.κmd (Real.sqrt P.L) = true)
    (h3 : approxAccepts (approxMixedRecordOf score s z
            (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value (Real.exp (3 * h)) P.a
            sd.mixed).statistic P.κmix P.ℓmix = false) :
    run score (approxCoarseProgram hN P hNv s h mesh z sd) =
      run score (approxCoarseProgram hN P hNv s h mesh z sd') := by
  have e : ∀ t : ApproxCoarseSeeds P N M ι, t.startCov = sd.startCov → t.cache = sd.cache →
      t.eulerCov = sd.eulerCov → t.eulerEst = sd.eulerEst → t.mixed = sd.mixed →
      run score (approxCoarseProgram hN P hNv s h mesh z t) =
        run score (approxCoarseProgram hN P hNv s h mesh z sd) := by
    intro t h₁ h₂ h₃ h₄ h₅
    have hp : approxPrefixPotential P s h z t score = approxPrefixPotential P s h z sd score ∧
        approxPrefixEvents P s h z t score = approxPrefixEvents P s h z sd score := by
      simp [approxPrefixPotential, approxPrefixEvents, h₁, h₂, h₃, h₄, h₅, h0, h1, h2, h3]
    rw [approxCoarse_run_of_not_ready hN P hNv s h mesh z t score ha (by
        rw [hp.1]; simp [approxPrefixPotential, h0, h1, h2, h3, ApproxPrefixResult.isReady]),
      approxCoarse_run_of_not_ready hN P hNv s h mesh z sd score ha (by
        simp [approxPrefixPotential, h0, h1, h2, h3, ApproxPrefixResult.isReady]), hp.1, hp.2]
  exact (e sd' hst.symm hc.symm he.symm hee.symm hm.symm).symm

/-- Rounds are read in order: the loop's result depends only on the draws of the rounds it can
reach. -/
theorem approxLoopPotential_congr (m : EuclideanSpace ℝ ι) (eulerEst : ApproxEstimateRecord ι)
    (n k₀ : ℕ) (previous : ApproxStored N M ι)
    (hr : ∀ k, k₀ ≤ k → k < k₀ + n → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k₀ ≤ k → k < k₀ + n → sd.auxCov k = sd'.auxCov k)
    (he : ∀ k, k₀ ≤ k → k < k₀ + n → sd.auxEst k = sd'.auxEst k) :
    approxLoopPotential hN P s h mesh score z m sd eulerEst n k₀ previous =
      approxLoopPotential hN P s h mesh score z m sd' eulerEst n k₀ previous ∧
    approxLoopEvents hN P s h mesh score z m sd eulerEst n k₀ previous =
      approxLoopEvents hN P s h mesh score z m sd' eulerEst n k₀ previous := by
  induction n generalizing k₀ previous with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h1 := hr k₀ le_rfl (by omega)
    have h2 := hc k₀ le_rfl (by omega)
    have h3 := he k₀ le_rfl (by omega)
    have ht := ih (k₀ + 1) (some (approxRoundData hN s mesh z m .coarse P.a score previous
      (sd.rounds k₀))) (fun k hk hk' => hr k (by omega) (by omega))
      (fun k hk hk' => hc k (by omega) (by omega)) (fun k hk hk' => he k (by omega) (by omega))
    rw [h1] at ht
    constructor
    · simp only [approxLoopPotential, h1, h2, h3]
      rw [ht.1]
    · simp only [approxLoopEvents, h1, h2, h3]
      rw [ht.2]

end SqrtDiffusion.Algorithm.Execution
