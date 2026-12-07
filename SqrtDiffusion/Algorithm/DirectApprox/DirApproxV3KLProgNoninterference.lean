import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgSlots

/-! # `main_upper_v3` with the forward KL stage: unreached stages do not read their draws

Early rejection of the coarse local step with the forward KL stage: a rejection at the starting test fixes the result and the raw
trace as functions of the draws of the starting test only; a rejection at any later prefix stage (a second moment test at an Euler
point, or the forward KL test) as functions of the directions `G_{j,i}` only (never of the rounds, the auxiliary tests or the
validation).  `dirApproxV3KLCoarseProgram_congr` and `dirApproxV3KLCoarseProgram_truncate` express, at the level of programs,
that only the first `K_Pic` rounds are read.  The finer statement that the decision at the Euler point `l` reads only the draws
of the slots `≤ eulerCov l` is `dirApproxV3KL_decision_flat_congr`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd sd' : DirApproxV3KLSeeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem dirApproxV3KLDirs_congr (hg : sd.gauss = sd'.gauss) (j : Fin (P.J + 2)) :
    dirApproxV3KLDirs sd j = dirApproxV3KLDirs sd' j := by
  funext i
  simp [dirApproxV3KLDirs, hg]

theorem dirApproxV3KLEulerPotentialRecord_congr (hg : sd.gauss = sd'.gauss) (cache : EuclideanSpace ℝ ι) :
    dirApproxV3KLEulerPotentialRecord P s h z cache sd score =
      dirApproxV3KLEulerPotentialRecord P s h z cache sd' score := by
  have hp := dirApproxV3KLDirs_congr P sd sd' hg
  funext l
  simp only [dirApproxV3KLEulerPotentialRecord, dirApproxV3KLEulerRecordOf, hp]

/-- The prefix potential and its events read only the directions `G_{j,i}`. -/
theorem dirApproxV3KLPrefix_congr (hg : sd.gauss = sd'.gauss) :
    dirApproxV3KLPrefixPotential P s h z sd score = dirApproxV3KLPrefixPotential P s h z sd' score ∧
      dirApproxV3KLPrefixEvents P s h z sd score = dirApproxV3KLPrefixEvents P s h z sd' score := by
  have hp := dirApproxV3KLDirs_congr P sd sd' hg
  have hq := dirApproxV3KLEulerPotentialRecord_congr P s h z sd sd' score hg
  constructor
  · simp only [dirApproxV3KLPrefixPotential, dirApproxV3KLAfterStartPotential,
      dirApproxV3KLEulerBlockPotential, hq, hp]
    rfl
  · simp only [dirApproxV3KLPrefixEvents, dirApproxV3KLEulerBlockPotential, dirApproxV3KLEulerBlockEvents, hq,
      dirApproxV3KLEulerEvents, hp]

/-- A non-ready prefix leaves no round, no stored curve and no residual in the result, and no further events. -/
theorem dirApproxV3KLCoarse_run_of_not_ready (ha : 0 < P.a)
    (hr : (dirApproxV3KLPrefixPotential P s h z sd score).isReady = false) :
    run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd) =
      (⟨dirApproxV3KLPrefixPotential P s h z sd score, [], none, false, none, false⟩,
        dirApproxV3KLPrefixEvents P s h z sd score) := by
  rw [run_dirApproxV3KLCoarseProgram P hJ hNv s h z sd score ha]
  unfold dirApproxV3KLCoarsePotential dirApproxV3KLCoarseEvents
  generalize dirApproxV3KLPrefixPotential P s h z sd score = pr at hr ⊢
  cases pr <;> simp_all [DirApproxV3KLPrefixResult.isReady]

/-- **Rejection of the starting test** reads no other draw: only `G_{0,i}` matters. -/
theorem dirApproxV3KLCoarse_startRejected_ignores_seeds (ha : 0 < P.a)
    (hst : ∀ i, sd.gauss i 0 = sd'.gauss i 0)
    (h0 : approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z) P.Jcov
        (dirApproxV3KLDirs sd 0)).run.statistic P.κmom P.L = false) :
    run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd) =
      run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd') := by
  have hp0 : dirApproxV3KLDirs sd 0 = dirApproxV3KLDirs sd' 0 := by
    funext i
    simp [dirApproxV3KLDirs, hst i]
  have e : ∀ t : DirApproxV3KLSeeds P ι, dirApproxV3KLDirs t 0 = dirApproxV3KLDirs sd 0 →
      run score (dirApproxV3KLCoarseProgram P hJ hNv s h z t) =
        (⟨.startRejected (Oracle.normalizedField score s z)
            (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z) P.Jcov
              (dirApproxV3KLDirs sd 0)), [], none, false, none, false⟩,
          scoreEvent score (dirApproxV3CacheEvaluation s z) ::
            dirApproxV3KLCovEvents score s P.a z (Oracle.normalizedField score s z) P.Jcov
              (dirApproxV3KLDirs sd 0)) := by
    intro t ht
    rw [dirApproxV3KLCoarse_run_of_not_ready P hJ hNv s h z t score ha (by
      simp [dirApproxV3KLPrefixPotential, ht, h0, DirApproxV3KLPrefixResult.isReady])]
    simp [dirApproxV3KLPrefixPotential, dirApproxV3KLPrefixEvents, ht, h0]
  rw [e sd rfl, e sd' hp0.symm]

/-- **A rejection at a later prefix stage** (a second moment test at an Euler point, or the forward KL test) reads no draw of the
rounds, the auxiliary tests or the validation. -/
theorem dirApproxV3KLCoarse_prefixRejected_ignores_seeds (ha : 0 < P.a)
    (hg : sd.gauss = sd'.gauss)
    (hr : (dirApproxV3KLPrefixPotential P s h z sd score).isReady = false) :
    run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd) =
      run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd') := by
  obtain ⟨h1, h2⟩ := dirApproxV3KLPrefix_congr P s h z sd sd' score hg
  rw [dirApproxV3KLCoarse_run_of_not_ready P hJ hNv s h z sd score ha hr,
    dirApproxV3KLCoarse_run_of_not_ready P hJ hNv s h z sd' score ha (by rw [← h1]; exact hr), h1, h2]

/-- Rounds are read in order: the loop's result depends only on the draws of the rounds it can reach. -/
theorem dirApproxV3KLLoopPotential_congr (m : EuclideanSpace ℝ ι) (n k₀ : ℕ)
    (previous : CoarseStored P.J ι)
    (hr : ∀ k, k₀ ≤ k → k < k₀ + n → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k₀ ≤ k → k < k₀ + n → sd.auxGauss k = sd'.auxGauss k) :
    dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous =
      dirApproxV3KLLoopPotential P hJ s h z m sd' score n k₀ previous ∧
    dirApproxV3KLLoopEvents P hJ s h z m sd score n k₀ previous =
      dirApproxV3KLLoopEvents P hJ s h z m sd' score n k₀ previous := by
  induction n generalizing k₀ previous with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h1 := hr k₀ le_rfl (by omega)
    have h2 := hc k₀ le_rfl (by omega)
    have ht := ih (k₀ + 1) (some (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)))
      (fun k hk hk' => hr k (by omega) (by omega)) (fun k hk hk' => hc k (by omega) (by omega))
    rw [h1] at ht
    constructor
    · simp only [dirApproxV3KLLoopPotential, h1, h2]
      rw [ht.1]
    · simp only [dirApproxV3KLLoopEvents, h1, h2]
      rw [ht.2]

/-- The loop program reads only the draws of the rounds it can reach. -/
theorem dirApproxV3KLLoopProgram_congr (m : EuclideanSpace ℝ ι) (n k₀ : ℕ)
    (previous : CoarseStored P.J ι)
    (hr : ∀ k, k₀ ≤ k → k < k₀ + n → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k₀ ≤ k → k < k₀ + n → sd.auxGauss k = sd'.auxGauss k) :
    dirApproxV3KLLoopProgram P hJ s h z m sd n k₀ previous =
      dirApproxV3KLLoopProgram P hJ s h z m sd' n k₀ previous := by
  induction n generalizing k₀ previous with
  | zero => rfl
  | succ n ih =>
    have h1 := hr k₀ le_rfl (by omega)
    have h2 := hc k₀ le_rfl (by omega)
    have ht := fun d => ih (k₀ + 1) (some d) (fun k hk hk' => hr k (by omega) (by omega))
      (fun k hk hk' => hc k (by omega) (by omega))
    simp only [dirApproxV3KLLoopProgram, h1, h2, ht]

theorem dirApproxV3KLPrefixProgram_congr (hg : sd.gauss = sd'.gauss) :
    dirApproxV3KLPrefixProgram P s h z sd = dirApproxV3KLPrefixProgram P s h z sd' := by
  have hp := dirApproxV3KLDirs_congr P sd sd' hg
  simp only [dirApproxV3KLPrefixProgram, dirApproxV3KLPrefixAfterStart, dirApproxV3KLEulerBlockProgram,
    dirApproxV3KLEulerTestProgram, hp]

/-- **The program reads only the first `K_Pic` rounds.**  Two draw families that agree on the directions, the first `K_Pic`
rounds, their auxiliary draws and the validation draws give the same program. -/
theorem dirApproxV3KLCoarseProgram_congr (hg : sd.gauss = sd'.gauss)
    (hr : ∀ k, k < P.K → sd.rounds k = sd'.rounds k)
    (hc : ∀ k, k < P.K → sd.auxGauss k = sd'.auxGauss k) (hres : sd.residual = sd'.residual) :
    dirApproxV3KLCoarseProgram P hJ hNv s h z sd = dirApproxV3KLCoarseProgram P hJ hNv s h z sd' := by
  have hp := dirApproxV3KLPrefixProgram_congr P s h z sd sd' hg
  have hl (m : EuclideanSpace ℝ ι) :=
    dirApproxV3KLLoopProgram_congr P hJ s h z sd sd' m P.K 0 none (fun k _ hk => hr k (by omega))
      (fun k _ hk => hc k (by omega))
  unfold dirApproxV3KLCoarseProgram
  rw [hp]
  congr 1
  funext pr
  cases pr <;> simp only [hl, hres]

section Truncate
variable {P}

/-- **The program reads only the first `K_Pic` rounds.**  Replacing every unread draw by zero does not change the program. -/
theorem dirApproxV3KLCoarseProgram_truncate (sd : DirApproxV3KLSeeds P ι) :
    dirApproxV3KLCoarseProgram P hJ hNv s h z sd =
      dirApproxV3KLCoarseProgram P hJ hNv s h z (dirApproxV3KLToSeeds (dirApproxV3KLOfSeeds sd)) :=
  dirApproxV3KLCoarseProgram_congr P hJ hNv s h z sd _
    (by
      funext i j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp [dirApproxV3KLToSeeds, dirApproxV3KLOfSeeds]
      · simp [dirApproxV3KLToSeeds, dirApproxV3KLOfSeeds])
    (fun k hk => by funext i j; simp [dirApproxV3KLToSeeds, dirApproxV3KLOfSeeds, hk])
    (fun k hk => by funext p; simp [dirApproxV3KLToSeeds, dirApproxV3KLOfSeeds, hk]) rfl

end Truncate

end SqrtDiffusion.Algorithm.Execution
