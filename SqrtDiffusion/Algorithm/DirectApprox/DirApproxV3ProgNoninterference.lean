import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgChain

/-! # `main_upper_v3`: unreached stages do not read their draws

Early rejection of the v3 coarse local step: a rejection at a stage fixes the result and the raw trace as functions of the draws
of the earlier stages only (the cache reads no draw).  `dirApproxV3LoopProgram_congr` and `dirApproxV3CoarseProgram_congr`
express, at the level of programs, that only the first `K_Pic` rounds are read.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd sd' : DirApproxV3Seeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- A non-ready prefix leaves no round, no stored curve and no residual in the result, and no further events. -/
theorem dirApproxV3Coarse_run_of_not_ready (ha : 0 < P.a)
    (hr : (dirApproxV3PrefixPotential P s h z sd score).isReady = false) :
    run score (dirApproxV3CoarseProgram P hJ hNv s h z sd) =
      (⟨dirApproxV3PrefixPotential P s h z sd score, [], none, false, none, false⟩,
        dirApproxV3PrefixEvents P s h z sd score) := by
  rw [run_dirApproxV3CoarseProgram P hJ hNv s h z sd score ha]
  unfold dirApproxV3CoarsePotential dirApproxV3CoarseEvents
  generalize dirApproxV3PrefixPotential P s h z sd score = pr at hr ⊢
  cases pr <;> simp_all [DirApproxV3PrefixResult.isReady]

/-- **Rejection of the starting test** reads no other draw. -/
theorem dirApproxV3Coarse_startRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov)
    (h0 : approxAccepts (dirApproxV3VStart P s score z sd).run.statistic P.κmom P.L = false) :
    run score (dirApproxV3CoarseProgram P hJ hNv s h z sd) =
      run score (dirApproxV3CoarseProgram P hJ hNv s h z sd') := by
  have e : ∀ t : DirApproxV3Seeds P ι,
      approxAccepts (dirApproxV3VStart P s score z t).run.statistic P.κmom P.L = false →
      run score (dirApproxV3CoarseProgram P hJ hNv s h z t) =
        (⟨.startRejected (dirApproxV3Cache score s z) (dirApproxV3VStart P s score z t), [], none,
          false, none, false⟩,
          scoreEvent score (dirApproxV3CacheEvaluation s z) ::
            dirApproxV3CovEvents score s P.a z (dirApproxV3Cache score s z) P.Jcov t.startCov) := by
    intro t ht
    simp only [dirApproxV3VStart, dirApproxV3Cache] at ht
    rw [dirApproxV3Coarse_run_of_not_ready P hJ hNv s h z t score ha (by
      simp [dirApproxV3PrefixPotential, ht, DirApproxV3PrefixResult.isReady])]
    simp [dirApproxV3PrefixPotential, dirApproxV3PrefixEvents, dirApproxV3Cache, dirApproxV3VStart, ht]
  have h0' : approxAccepts (dirApproxV3VStart P s score z sd').run.statistic P.κmom P.L = false := by
    simp only [dirApproxV3VStart] at h0 ⊢
    rw [← hst]; exact h0
  rw [e sd h0, e sd' h0', hst]
  simp only [dirApproxV3VStart, hst]

/-- **Rejection of the second moment test at the Euler look-ahead point** reads only the draws of the starting test and of that
test. -/
theorem dirApproxV3Coarse_eulerRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov) (he : sd.eulerCov = sd'.eulerCov)
    (h0 : approxAccepts (dirApproxV3VStart P s score z sd).run.statistic P.κmom P.L = true)
    (h1 : approxAccepts (dirApproxV3VEulerStat P s h score z sd) P.κmom P.L = false) :
    run score (dirApproxV3CoarseProgram P hJ hNv s h z sd) =
      run score (dirApproxV3CoarseProgram P hJ hNv s h z sd') := by
  have e : ∀ t : DirApproxV3Seeds P ι, t.startCov = sd.startCov → t.eulerCov = sd.eulerCov →
      run score (dirApproxV3CoarseProgram P hJ hNv s h z t) =
        run score (dirApproxV3CoarseProgram P hJ hNv s h z sd) := by
    intro t h₁ h₂
    simp only [dirApproxV3VStart, dirApproxV3VEulerStat, dirApproxV3VEuler, dirApproxV3Cache,
      dirApproxV3VEulerPoint] at h0 h1
    have hp : dirApproxV3PrefixPotential P s h z t score = dirApproxV3PrefixPotential P s h z sd score ∧
        dirApproxV3PrefixEvents P s h z t score = dirApproxV3PrefixEvents P s h z sd score := by
      simp [dirApproxV3PrefixPotential, dirApproxV3PrefixEvents, h₁, h₂, h0, h1]
    rw [dirApproxV3Coarse_run_of_not_ready P hJ hNv s h z t score ha (by
        rw [hp.1]; simp [dirApproxV3PrefixPotential, h0, h1, DirApproxV3PrefixResult.isReady]),
      dirApproxV3Coarse_run_of_not_ready P hJ hNv s h z sd score ha (by
        simp [dirApproxV3PrefixPotential, h0, h1, DirApproxV3PrefixResult.isReady]), hp.1, hp.2]
  exact (e sd' hst.symm he.symm).symm

/-- **Rejection of the mixed-time test** reads no draw of the rounds or of the residual test. -/
theorem dirApproxV3Coarse_mixedRejected_ignores_seeds (ha : 0 < P.a)
    (hst : sd.startCov = sd'.startCov) (he : sd.eulerCov = sd'.eulerCov) (hm : sd.mixed = sd'.mixed)
    (h0 : approxAccepts (dirApproxV3VStart P s score z sd).run.statistic P.κmom P.L = true)
    (h1 : approxAccepts (dirApproxV3VEulerStat P s h score z sd) P.κmom P.L = true)
    (h3 : approxAccepts (dirApproxV3VMixed P s h score z sd).statistic P.κmix P.ℓmix = false) :
    run score (dirApproxV3CoarseProgram P hJ hNv s h z sd) =
      run score (dirApproxV3CoarseProgram P hJ hNv s h z sd') := by
  have e : ∀ t : DirApproxV3Seeds P ι, t.startCov = sd.startCov → t.eulerCov = sd.eulerCov →
      t.mixed = sd.mixed →
      run score (dirApproxV3CoarseProgram P hJ hNv s h z t) =
        run score (dirApproxV3CoarseProgram P hJ hNv s h z sd) := by
    intro t h₁ h₂ h₃
    simp only [dirApproxV3VStart, dirApproxV3VEulerStat, dirApproxV3VEuler, dirApproxV3VMixed,
      dirApproxV3Cache, dirApproxV3VEulerPoint] at h0 h1 h3
    have hp : dirApproxV3PrefixPotential P s h z t score = dirApproxV3PrefixPotential P s h z sd score ∧
        dirApproxV3PrefixEvents P s h z t score = dirApproxV3PrefixEvents P s h z sd score := by
      simp [dirApproxV3PrefixPotential, dirApproxV3PrefixEvents, h₁, h₂, h₃, h0, h1, h3]
    rw [dirApproxV3Coarse_run_of_not_ready P hJ hNv s h z t score ha (by
        rw [hp.1]; simp [dirApproxV3PrefixPotential, h0, h1, h3, DirApproxV3PrefixResult.isReady]),
      dirApproxV3Coarse_run_of_not_ready P hJ hNv s h z sd score ha (by
        simp [dirApproxV3PrefixPotential, h0, h1, h3, DirApproxV3PrefixResult.isReady]), hp.1, hp.2]
  exact (e sd' hst.symm he.symm hm.symm).symm

/-- Rounds are read in order: the loop's result depends only on the draws of the rounds it can reach. -/
theorem dirApproxV3LoopPotential_congr (m : EuclideanSpace ℝ ι) (n k₀ : ℕ)
    (previous : CoarseStored P.J ι)
    (hr : ∀ k, k₀ ≤ k → k < k₀ + n → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k₀ ≤ k → k < k₀ + n → sd.auxCov k = sd'.auxCov k) :
    dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous =
      dirApproxV3LoopPotential P hJ s h z m sd' score n k₀ previous ∧
    dirApproxV3LoopEvents P hJ s h z m sd score n k₀ previous =
      dirApproxV3LoopEvents P hJ s h z m sd' score n k₀ previous := by
  induction n generalizing k₀ previous with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h1 := hr k₀ le_rfl (by omega)
    have h2 := hc k₀ le_rfl (by omega)
    have ht := ih (k₀ + 1) (some (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)))
      (fun k hk hk' => hr k (by omega) (by omega)) (fun k hk hk' => hc k (by omega) (by omega))
    rw [h1] at ht
    constructor
    · simp only [dirApproxV3LoopPotential, h1, h2]
      rw [ht.1]
    · simp only [dirApproxV3LoopEvents, h1, h2]
      rw [ht.2]

/-- The loop program reads only the draws of the rounds it can reach. -/
theorem dirApproxV3LoopProgram_congr (m : EuclideanSpace ℝ ι) (n k₀ : ℕ)
    (previous : CoarseStored P.J ι)
    (hr : ∀ k, k₀ ≤ k → k < k₀ + n → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k₀ ≤ k → k < k₀ + n → sd.auxCov k = sd'.auxCov k) :
    dirApproxV3LoopProgram P hJ s h z m sd n k₀ previous =
      dirApproxV3LoopProgram P hJ s h z m sd' n k₀ previous := by
  induction n generalizing k₀ previous with
  | zero => rfl
  | succ n ih =>
    have h1 := hr k₀ le_rfl (by omega)
    have h2 := hc k₀ le_rfl (by omega)
    have ht := fun d => ih (k₀ + 1) (some d) (fun k hk hk' => hr k (by omega) (by omega))
      (fun k hk hk' => hc k (by omega) (by omega))
    simp only [dirApproxV3LoopProgram, h1, h2, ht]

theorem dirApproxV3PrefixProgram_congr (h0 : sd.startCov = sd'.startCov) (h2 : sd.eulerCov = sd'.eulerCov)
    (h4 : sd.mixed = sd'.mixed) :
    dirApproxV3PrefixProgram P s h z sd = dirApproxV3PrefixProgram P s h z sd' := by
  simp only [dirApproxV3PrefixProgram, dirApproxV3PrefixAfterStart, h0, h2, h4]

/-- **The program reads only the first `K_Pic` rounds.**  Two draw families that agree on the prefix, the first `K_Pic` rounds,
their auxiliary draws and the validation draws give the same program. -/
theorem dirApproxV3CoarseProgram_congr (hs0 : sd.startCov = sd'.startCov) (hs1 : sd.eulerCov = sd'.eulerCov)
    (hs2 : sd.mixed = sd'.mixed) (hr : ∀ k, k < P.K → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k < P.K → sd.auxCov k = sd'.auxCov k) (hres : sd.residual = sd'.residual) :
    dirApproxV3CoarseProgram P hJ hNv s h z sd = dirApproxV3CoarseProgram P hJ hNv s h z sd' := by
  have hp := dirApproxV3PrefixProgram_congr P s h z sd sd' hs0 hs1 hs2
  have hl (m : EuclideanSpace ℝ ι) :=
    dirApproxV3LoopProgram_congr P hJ s h z sd sd' m P.K 0 none (fun k _ hk => hr k (by omega))
      (fun k _ hk => hc k (by omega))
  unfold dirApproxV3CoarseProgram
  rw [hp]
  congr 1
  funext pr
  cases pr <;> simp only [hl, hres]

end SqrtDiffusion.Algorithm.Execution
