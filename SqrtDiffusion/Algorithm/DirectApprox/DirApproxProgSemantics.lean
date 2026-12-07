import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgStep

/-! # Actual-execution semantics of the approximate coarse step (direct mesh)

Consequences of `run_dirApproxCoarseProgram` (`DirApproxProgStep.lean`):

* `dirApproxFirstProbe_runCovariance`: the cache is `m̂_1^{est,+}` of the starting test, computed from its
  own anchor (`Tests.covarianceProbeEstimate` with the computed anchor), with no further evaluation.
* `dirApproxCoarsePotential_accepted_eq`, `dirApproxCoarsePotential_stored_eq`: the decision and the stored
  curve as nested decisions of the stage statistics.
* `dirApproxCoarse_accepted_semantics`: after acceptance the prefix is `ready`, exactly `K_Pic` rounds were
  executed, and the stored curve is the **per-round direct recurrence** `dirApproxRowsCurve` of
  `Predictor.directCoarseUpdate` with the cache `m̂_s^cache`, round `k` with its realized field
  `dirApproxRowField` (unconditionally for `0 < h`; no single field).
* `dirApproxCoarse_passed_count`: a step that passed all rounds has exactly `dirApproxCoarseAllowance P`
  score evaluations.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The retained cache is the first positive probe of the starting test: `b⁻¹` times the score at the query
point `x_1^{est,+}` built from the test's own anchor and its first Gaussian pair. -/
theorem dirApproxFirstProbe_runCovariance (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u a : ℝ) (x g0 : EuclideanSpace ℝ ι) (Jc : ℕ)
    (gs : Fin Jc → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hJc : 0 < Jc) :
    dirApproxFirstProbe (Tests.runCovariance field u a x g0 Jc gs) =
      Tests.covarianceProbeEstimate field u a x (Oracle.anchorEstimate field u a x g0)
        (gs ⟨0, hJc⟩).1 := by
  simp only [dirApproxFirstProbe, hJc, dite_true]
  rfl

section Semantics
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- `accepted` as the nested decisions of the stages. -/
theorem dirApproxCoarsePotential_accepted_eq :
    (dirApproxCoarsePotential P hJ hNv s h z sd score).accepted =
      (let c0 := approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov
       let cache := dirApproxFirstProbe c0.run
       let zE := Tests.cachedEulerPoint z cache (Real.exp (3 * h))
       let c1 := approxCovarianceRecordOf score (s + 3 * h) P.a zE P.Jcov sd.eulerCov
       let mix := approxMixedRecordOf score s z cache (Real.exp (3 * h)) P.a sd.mixed
       let loop := dirApproxLoopPotential P hJ s h z cache sd score P.K 0 none
       let res := dirApproxResidualPotentialRecord hJ hNv s h z cache loop.2.1 P.a score sd.residual
       if approxAccepts c0.run.statistic P.κmom P.L = true then
         if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache c1.run) P.κmom P.L = true then
           if approxAccepts mix.statistic P.κmix P.ℓmix = true then
             (if loop.1 = true then approxAccepts res.statistic P.κres P.ε else false)
           else false
         else false
       else false) := by
  simp only [dirApproxCoarsePotential, dirApproxPrefixPotential]
  split_ifs <;> simp_all

/-- The stored curve as the loop's curve if every prefix test accepted, else the Euler tag. -/
theorem dirApproxCoarsePotential_stored_eq :
    (dirApproxCoarsePotential P hJ hNv s h z sd score).stored =
      (let c0 := approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov
       let cache := dirApproxFirstProbe c0.run
       let zE := Tests.cachedEulerPoint z cache (Real.exp (3 * h))
       let c1 := approxCovarianceRecordOf score (s + 3 * h) P.a zE P.Jcov sd.eulerCov
       let mix := approxMixedRecordOf score s z cache (Real.exp (3 * h)) P.a sd.mixed
       let loop := dirApproxLoopPotential P hJ s h z cache sd score P.K 0 none
       if approxAccepts c0.run.statistic P.κmom P.L = true then
         if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache c1.run) P.κmom P.L = true then
           if approxAccepts mix.statistic P.κmix P.ℓmix = true then loop.2.1 else none
         else none
       else none) := by
  simp only [dirApproxCoarsePotential, dirApproxPrefixPotential]
  split_ifs <;> simp_all
  split <;> rfl

/-- Acceptance forces a ready prefix and a passed loop. -/
theorem dirApproxCoarsePotential_accepted_ready
    (hacc : (dirApproxCoarsePotential P hJ hNv s h z sd score).accepted = true) :
    ∃ c0 c1 mix, dirApproxPrefixPotential P s h z sd score = .ready c0 c1 mix ∧
      (dirApproxCoarsePotential P hJ hNv s h z sd score).loopPassed = true := by
  unfold dirApproxCoarsePotential at hacc ⊢
  cases hpr : dirApproxPrefixPotential P s h z sd score with
  | startRejected c0 => rw [hpr] at hacc; simp at hacc
  | eulerRejected c0 c1 => rw [hpr] at hacc; simp at hacc
  | mixedRejected c0 c1 mix => rw [hpr] at hacc; simp at hacc
  | ready c0 c1 mix =>
    refine ⟨c0, c1, mix, rfl, ?_⟩
    rw [hpr] at hacc
    dsimp only at hacc ⊢
    split_ifs at hacc ⊢
    rfl

/-- **Semantics of an accepted coarse step.**  The prefix is `ready`, exactly `K_Pic` rounds were executed,
and the stored curve is the per-round direct recurrence of `Predictor.directCoarseUpdate` with the cache
`m̂_s^cache`, round `k` with the realized field `dirApproxRowField` (for `0 < h`). -/
theorem dirApproxCoarse_accepted_semantics (hh : 0 < h) (ha : 0 < P.a)
    (hacc : (dirApproxCoarsePotential P hJ hNv s h z sd score).accepted = true) :
    ∃ c0 c1 mix, dirApproxPrefixPotential P s h z sd score = .ready c0 c1 mix ∧
      (dirApproxCoarsePotential P hJ hNv s h z sd score).rounds.length = P.K ∧
      ∀ u, coarseStoredEval hJ s h z (dirApproxFirstProbe c0.run)
          (dirApproxCoarsePotential P hJ hNv s h z sd score).stored u =
        dirApproxRowsCurve hJ s h z (dirApproxFirstProbe c0.run)
          (dirApproxRowField hJ s h P.a score sd.rounds) P.K u := by
  obtain ⟨c0, c1, mix, hpr, hpass⟩ := dirApproxCoarsePotential_accepted_ready P hJ hNv s h z sd score hacc
  have hrounds : (dirApproxCoarsePotential P hJ hNv s h z sd score).rounds.length = P.K := by
    unfold dirApproxCoarsePotential at hpass ⊢
    rw [hpr] at hpass ⊢
    dsimp only at hpass ⊢
    split_ifs at hpass ⊢ with hl
    · exact (dirApproxLoopPotential_rounds P hJ s h z (dirApproxFirstProbe c0.run) sd score ha P.K 0
        none).2 hl
  refine ⟨c0, c1, mix, hpr, hrounds, fun u => ?_⟩
  rw [dirApproxCoarsePotential_stored P hJ hNv s h z sd score c0 c1 mix hpr, hrounds]
  exact congrFun (dirApproxCoarseCurve_eq_rows hJ s h z (dirApproxFirstProbe c0.run) P.a score hh
    sd.rounds P.K) u

/-! ### Exact count of a passed step -/

theorem dirApproxAuxBlockPotential_length (m : EuclideanSpace ℝ ι) (values : CoarseArray P.J ι)
    (ha : 0 < P.a) (gc : Posterior.HullIndex P.J → E × (Fin P.Jcov → E × E)) :
    (dirApproxAuxBlockPotential P hJ s h z m values score gc).2.length ≤ 2 * P.J ^ 2 ∧
      ((dirApproxAuxBlockPotential P hJ s h z m values score gc).1 = true →
        (dirApproxAuxBlockPotential P hJ s h z m values score gc).2.length = 2 * P.J ^ 2) := by
  have hr := run_replies score (dirApproxAuxBlockProgram P hJ s h z m values gc)
  rw [run_dirApproxAuxBlockProgram P hJ s h z m values score ha] at hr
  exact (dirApproxAuxBlockProgram_replies_count P hJ s h z m values gc hr).2

/-- A passed loop of `n` rounds made exactly `n` full rounds. -/
theorem dirApproxLoopPotential_passed_count (m : EuclideanSpace ℝ ι) (ha : 0 < P.a) (n k₀ : ℕ)
    (previous : CoarseStored P.J ι) :
    (dirApproxLoopPotential P hJ s h z m sd score n k₀ previous).1 = true →
      ((dirApproxLoopPotential P hJ s h z m sd score n k₀ previous).2.2.map
        (dirApproxRoundRecordCount P)).sum = n * dirApproxFullRoundCount P := by
  induction n generalizing k₀ previous with
  | zero => intro _; simp [dirApproxLoopPotential]
  | succ n ih =>
    intro hp
    simp only [dirApproxLoopPotential] at hp ⊢
    by_cases hb : (dirApproxAuxBlockPotential P hJ s h z m
        (dirApproxRoundData hJ s h z m P.a score previous (sd.rounds k₀)) score (sd.auxCov k₀)).1 = true
    · simp only [hb, ite_true] at hp ⊢
      have hlen := (dirApproxAuxBlockPotential_length P hJ s h z score m
        (dirApproxRoundData hJ s h z m P.a score previous (sd.rounds k₀)) ha (sd.auxCov k₀)).2 hb
      have := ih (k₀ + 1) (some (dirApproxRoundData hJ s h z m P.a score previous (sd.rounds k₀))) hp
      simp only [List.map_cons, List.sum_cons, this, dirApproxRoundRecordCount, hlen]
      unfold dirApproxFullRoundCount
      ring
    · simp [hb] at hp

/-- **A coarse step that passed all rounds makes exactly the allowance**: the prefix `6 + 4 J_cov`,
`K_Pic` full rounds, and the `2 (J N_val + 1)` validation estimates. -/
theorem dirApproxCoarse_passed_count (ha : 0 < P.a)
    (hpass : (dirApproxCoarsePotential P hJ hNv s h z sd score).loopPassed = true) :
    (dirApproxCoarsePotential P hJ hNv s h z sd score).count = dirApproxCoarseAllowance P := by
  unfold dirApproxCoarsePotential at hpass ⊢
  cases hpr : dirApproxPrefixPotential P s h z sd score with
  | startRejected c0 => rw [hpr] at hpass; simp at hpass
  | eulerRejected c0 c1 => rw [hpr] at hpass; simp at hpass
  | mixedRejected c0 c1 mix => rw [hpr] at hpass; simp at hpass
  | ready c0 c1 mix =>
    rw [hpr] at hpass
    dsimp only at hpass ⊢
    split_ifs at hpass ⊢ with hl
    · have hc := dirApproxLoopPotential_passed_count P hJ s h z sd score (dirApproxFirstProbe c0.run)
        ha P.K 0 none hl
      simp only [DirApproxCoarseResult.count, hc, Option.isSome_some, ite_true,
        DirApproxPrefixResult.count, dirApproxCoarseAllowance]
      ring

end Semantics

end SqrtDiffusion.Algorithm.Execution
