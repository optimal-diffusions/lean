import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgStep
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgRows

/-! # `main_upper_v3` with the forward KL stage: accepted coarse-run extraction

Analogue of `DirApproxV3ProgAccepted.lean` and of the rows semantics of `DirApproxV3ProgRows.lean` for the coarse step with the
forward KL stage.  Pure extraction from the accepted execution: acceptance gives a ready prefix whose cache is the raw evaluation
`m̂_s(z)`, the cache-centred starting and Euler records, acceptance of every second moment test at the points `j = 1, ..., J+1`
and of the forward KL test (the statistic of the stored arrays is `approxKLFieldStatistic` of the score field, at most the
critical value), the actual residual program result at the final stored curve with acceptance of its literal statistic at
`κres ε`, and the stored recurrence at exactly `K_Pic`.  No posterior, score accuracy or numerical calibration fact is asserted.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
variable {ι : Type*} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **An accepted potential result exposes the ready prefix**: the cache is the raw evaluation `m̂_s(z)`, the starting record is
the cache-centred run (accepted), the Euler records are those of all `J + 1` points (each second moment test accepted), and the
forward KL statistic of the stored arrays, which is `approxKLFieldStatistic` of the score field with the directions `G_{j,i}`, is
at most the critical value. -/
theorem dirApproxV3KLCoarsePotential_accepted_prefix (ha : 0 < P.a)
    (hacc : (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).accepted = true) :
    ∃ cache c0 cs,
      dirApproxV3KLPrefixPotential P s h z sd score = .ready cache c0 cs ∧
      cache = Oracle.normalizedField score s z ∧
      c0 = dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0) ∧
      cs = List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score) ∧
      approxAccepts c0.run.statistic P.κmom P.L = true ∧
      (∀ l : Fin (P.J + 1), dirApproxV3KLEulerAccept P h cache
        (dirApproxV3KLEulerPotentialRecord P s h z cache sd score l) = true) ∧
      dirApproxV3KLAccept P h z cache c0 cs = true ∧
      Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov z cache
        sd.gauss ≤ P.κmix * P.ℓmix := by
  obtain ⟨cache, c0, cs, hpr, -⟩ := dirApproxV3KLCoarsePotential_accepted_ready P hJ hNv s h z sd score hacc
  obtain ⟨hc, hc0, hcs, h0, h1, h2⟩ := dirApproxV3KLPrefixPotential_ready P s h z sd score ha cache c0 cs hpr
  refine ⟨cache, c0, cs, hpr, hc, hc0, hcs, h0, h1, h2, ?_⟩
  have hst := dirApproxV3KLStatistic_eq_field P s h z sd score cache
  rw [← hst, ← hc0, ← hcs]
  simpa [dirApproxV3KLAccept, approxAccepts_iff] using h2

/-- An accepted potential result exposes the ready prefix, the actual residual subprogram result at the final stored curve, and
the exact stored recurrence at `K_Pic`, including `K_Pic = 0`.  No positivity assumption on the step size is needed. -/
theorem dirApproxV3KLCoarsePotential_accepted_residual (ha : 0 < P.a)
    (hacc : (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).accepted = true) :
    ∃ cache c0 cs, ∃ (r : ApproxResidualRecord P.J P.Nval ι),
      dirApproxV3KLPrefixPotential P s h z sd score = .ready cache c0 cs ∧
      cache = Oracle.normalizedField score s z ∧
      (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).residual = some r ∧
      r = (run score (dirApproxV3ResidualProgram hJ hNv s h z cache
        (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).stored P.a sd.residual)).1 ∧
      approxAccepts r.statistic P.κres P.ε = true ∧
      (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).stored =
        dirApproxV3StoredRecurrence hJ s h z cache P.a score sd.rounds P.K := by
  obtain ⟨cache, c0, cs, hpr, hpass⟩ :=
    dirApproxV3KLCoarsePotential_accepted_ready P hJ hNv s h z sd score hacc
  have hl : (dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none).1 = true := by
    by_cases hl : (dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none).1 = true
    · exact hl
    · simp [dirApproxV3KLCoarsePotential, hpr, hl] at hpass
  have hlen := (dirApproxV3KLLoopPotential_rounds P hJ s h z cache sd score ha P.K 0 none).2 hl
  have hstored := dirApproxV3KLLoopPotential_stored P hJ s h z cache sd score P.K
  rw [hlen] at hstored
  refine ⟨cache, c0, cs,
    dirApproxV3ResidualPotentialRecord hJ hNv s h z cache
      (dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none).2.1 P.a score sd.residual,
    hpr, (dirApproxV3KLPrefixPotential_ready P s h z sd score ha cache c0 cs hpr).1, ?_, ?_, ?_, ?_⟩
  · simp [dirApproxV3KLCoarsePotential, hpr, hl]
  · simp [dirApproxV3KLCoarsePotential, hpr, hl, run_dirApproxV3ResidualProgram]
  · simpa [dirApproxV3KLCoarsePotential, hpr, hl] using hacc
  · exact Eq.trans (by simp [dirApproxV3KLCoarsePotential, hpr, hl]) hstored

/-- Literal accepted execution, not an assumed potential record: the residual field is the actual residual program result at the
final stored curve.  `P.κres` is deliberately not calibrated here. -/
theorem dirApproxV3KLCoarseRun_accepted_residual (ha : 0 < P.a)
    (hacc : (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).1.accepted = true) :
    ∃ cache c0 cs, ∃ (r : ApproxResidualRecord P.J P.Nval ι),
      dirApproxV3KLPrefixPotential P s h z sd score = .ready cache c0 cs ∧
      cache = Oracle.normalizedField score s z ∧
      (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).1.residual = some r ∧
      r = (run score (dirApproxV3ResidualProgram hJ hNv s h z cache
        (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).1.stored P.a sd.residual)).1 ∧
      approxAccepts r.statistic P.κres P.ε = true ∧
      (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).1.stored =
        dirApproxV3StoredRecurrence hJ s h z cache P.a score sd.rounds P.K := by
  rw [run_dirApproxV3KLCoarseProgram P hJ hNv s h z sd score ha] at hacc ⊢
  exact dirApproxV3KLCoarsePotential_accepted_residual P hJ hNv s h z sd score ha hacc

/-- Zero rounds preserve the Euler tag even though residual validation is still executed. -/
theorem dirApproxV3KLCoarseRun_accepted_zero_stored (ha : 0 < P.a) (hK : P.K = 0)
    (hacc : (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).1.accepted = true) :
    (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).1.stored = none := by
  obtain ⟨cache, c0, cs, r, hpr, hc, hr, hrun, hres, hs⟩ :=
    dirApproxV3KLCoarseRun_accepted_residual P hJ hNv s h z sd score ha hacc
  rw [hs, hK]
  rfl

/-- Positive rounds expose the literal last executed update row, with its own round seeds and previous stored recurrence,
rather than silently treating the Euler tag as an update. -/
theorem dirApproxV3KLCoarseRun_accepted_positive_stored (ha : 0 < P.a) (hK : 0 < P.K)
    (hacc : (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).1.accepted = true) :
    ∃ cache c0 cs, ∃ (k : ℕ), dirApproxV3KLPrefixPotential P s h z sd score = .ready cache c0 cs ∧
      P.K = k + 1 ∧
      (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).1.stored =
        some (dirApproxV3RoundData hJ s h z cache P.a score
          (dirApproxV3StoredRecurrence hJ s h z cache P.a score sd.rounds k) (sd.rounds k)) := by
  obtain ⟨cache, c0, cs, r, hpr, hc, hr, hrun, hres, hs⟩ :=
    dirApproxV3KLCoarseRun_accepted_residual P hJ hNv s h z sd score ha hacc
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  refine ⟨cache, c0, cs, k, hpr, hk, ?_⟩
  rw [hs, hk]
  rfl

/-- **Semantics of an accepted coarse step with the forward KL stage.**  The prefix is `ready` with the raw cache, exactly `K_Pic`
rounds were executed, and the stored curve is the per-round direct recurrence of `Predictor.directCoarseUpdate` with the cache
`m̂_s(z)`, round `k` with the realized forward-estimate field `dirApproxV3RowField` (for `0 < h`). -/
theorem dirApproxV3KLCoarse_accepted_semantics (hh : 0 < h) (ha : 0 < P.a)
    (hacc : (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).accepted = true) :
    ∃ cache c0 cs, dirApproxV3KLPrefixPotential P s h z sd score = .ready cache c0 cs ∧
      cache = Oracle.normalizedField score s z ∧
      (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).rounds.length = P.K ∧
      ∀ u, coarseStoredEval hJ s h z cache
          (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).stored u =
        dirApproxRowsCurve hJ s h z cache
          (dirApproxV3RowField hJ s h cache P.a score sd.rounds) P.K u := by
  obtain ⟨cache, c0, cs, hpr, hpass⟩ :=
    dirApproxV3KLCoarsePotential_accepted_ready P hJ hNv s h z sd score hacc
  have hrounds : (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).rounds.length = P.K := by
    unfold dirApproxV3KLCoarsePotential at hpass ⊢
    rw [hpr] at hpass ⊢
    dsimp only at hpass ⊢
    split_ifs at hpass ⊢ with hl
    · exact (dirApproxV3KLLoopPotential_rounds P hJ s h z cache sd score ha P.K 0 none).2 hl
  refine ⟨cache, c0, cs, hpr, (dirApproxV3KLPrefixPotential_ready P s h z sd score ha cache c0 cs hpr).1,
    hrounds, fun u => ?_⟩
  rw [dirApproxV3KLCoarsePotential_stored P hJ hNv s h z sd score cache c0 cs hpr, hrounds]
  exact congrFun (dirApproxV3Curve_eq_rows hJ s h z cache P.a score hh sd.rounds P.K) u

end SqrtDiffusion.Algorithm.Execution
