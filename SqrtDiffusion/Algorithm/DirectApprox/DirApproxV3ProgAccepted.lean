import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgStep

/-! # `main_upper_v3`: accepted coarse-run extraction (execution bridge, v3 prefix)

Analogue of `DirApproxAcceptedResidual.lean` for the v3 coarse step.  Pure extraction from the accepted execution: acceptance gives
a ready prefix whose cache is the raw evaluation `m̂_s(z)`, the actual residual program result at the final stored curve,
acceptance of its literal statistic at `κres ε`, and the stored recurrence at exactly `K_Pic` (the Euler tag when `K_Pic = 0`; the
last executed update row, with the round draws `sd.rounds k`, when `K_Pic = k + 1`).  No posterior, score accuracy or numerical
calibration fact is asserted.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
variable {ι : Type*} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3Seeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- An accepted potential result exposes the ready prefix (with the raw cache, the cache-centred starting and Euler runs), the actual
residual subprogram result at the final stored curve, and the exact stored recurrence at `K_Pic`, including `K_Pic = 0`.  No
positivity assumption on the step size is needed. -/
theorem dirApproxV3CoarsePotential_accepted_residual (ha : 0 < P.a)
    (hacc : (dirApproxV3CoarsePotential P hJ hNv s h z sd score).accepted = true) :
    ∃ cache c0 c1 mix, ∃ (r : ApproxResidualRecord P.J P.Nval ι),
      dirApproxV3PrefixPotential P s h z sd score = .ready cache c0 c1 mix ∧
      cache = Oracle.normalizedField score s z ∧
      (dirApproxV3CoarsePotential P hJ hNv s h z sd score).residual = some r ∧
      r = (run score (dirApproxV3ResidualProgram hJ hNv s h z cache
        (dirApproxV3CoarsePotential P hJ hNv s h z sd score).stored P.a sd.residual)).1 ∧
      approxAccepts r.statistic P.κres P.ε = true ∧
      (dirApproxV3CoarsePotential P hJ hNv s h z sd score).stored =
        dirApproxV3StoredRecurrence hJ s h z cache P.a score sd.rounds P.K := by
  obtain ⟨cache, c0, c1, mix, hpr, hpass⟩ :=
    dirApproxV3CoarsePotential_accepted_ready P hJ hNv s h z sd score hacc
  have hl : (dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none).1 = true := by
    by_cases hl : (dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none).1 = true
    · exact hl
    · simp [dirApproxV3CoarsePotential, hpr, hl] at hpass
  have hlen := (dirApproxV3LoopPotential_rounds P hJ s h z cache sd score ha P.K 0 none).2 hl
  have hstored := dirApproxV3LoopPotential_stored P hJ s h z cache sd score P.K
  rw [hlen] at hstored
  refine ⟨cache, c0, c1, mix,
    dirApproxV3ResidualPotentialRecord hJ hNv s h z cache
      (dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none).2.1 P.a score sd.residual,
    hpr, (dirApproxV3PrefixPotential_ready P s h z sd score cache c0 c1 mix hpr).1, ?_, ?_, ?_, ?_⟩
  · simp [dirApproxV3CoarsePotential, hpr, hl]
  · simp [dirApproxV3CoarsePotential, hpr, hl, run_dirApproxV3ResidualProgram]
  · simpa [dirApproxV3CoarsePotential, hpr, hl] using hacc
  · simpa [dirApproxV3CoarsePotential, hpr, hl] using hstored

/-- Literal accepted execution, not an assumed potential record: the residual field is the actual residual program result at the
final stored curve.  `P.κres` is deliberately not calibrated here. -/
theorem dirApproxV3CoarseRun_accepted_residual (ha : 0 < P.a)
    (hacc : (run score (dirApproxV3CoarseProgram P hJ hNv s h z sd)).1.accepted = true) :
    ∃ cache c0 c1 mix, ∃ (r : ApproxResidualRecord P.J P.Nval ι),
      dirApproxV3PrefixPotential P s h z sd score = .ready cache c0 c1 mix ∧
      cache = Oracle.normalizedField score s z ∧
      (run score (dirApproxV3CoarseProgram P hJ hNv s h z sd)).1.residual = some r ∧
      r = (run score (dirApproxV3ResidualProgram hJ hNv s h z cache
        (run score (dirApproxV3CoarseProgram P hJ hNv s h z sd)).1.stored P.a sd.residual)).1 ∧
      approxAccepts r.statistic P.κres P.ε = true ∧
      (run score (dirApproxV3CoarseProgram P hJ hNv s h z sd)).1.stored =
        dirApproxV3StoredRecurrence hJ s h z cache P.a score sd.rounds P.K := by
  rw [run_dirApproxV3CoarseProgram P hJ hNv s h z sd score ha] at hacc ⊢
  exact dirApproxV3CoarsePotential_accepted_residual P hJ hNv s h z sd score ha hacc

/-- Zero rounds preserve the Euler tag even though residual validation is still executed. -/
theorem dirApproxV3CoarseRun_accepted_zero_stored (ha : 0 < P.a) (hK : P.K = 0)
    (hacc : (run score (dirApproxV3CoarseProgram P hJ hNv s h z sd)).1.accepted = true) :
    (run score (dirApproxV3CoarseProgram P hJ hNv s h z sd)).1.stored = none := by
  obtain ⟨cache, c0, c1, mix, r, hpr, hc, hr, hrun, hres, hs⟩ :=
    dirApproxV3CoarseRun_accepted_residual P hJ hNv s h z sd score ha hacc
  rw [hs, hK]
  rfl

/-- Positive rounds expose the literal last executed update row, with its own round seeds and previous stored recurrence,
rather than silently treating the Euler tag as an update. -/
theorem dirApproxV3CoarseRun_accepted_positive_stored (ha : 0 < P.a) (hK : 0 < P.K)
    (hacc : (run score (dirApproxV3CoarseProgram P hJ hNv s h z sd)).1.accepted = true) :
    ∃ cache c0 c1 mix, ∃ (k : ℕ), dirApproxV3PrefixPotential P s h z sd score = .ready cache c0 c1 mix ∧
      P.K = k + 1 ∧
      (run score (dirApproxV3CoarseProgram P hJ hNv s h z sd)).1.stored =
        some (dirApproxV3RoundData hJ s h z cache P.a score
          (dirApproxV3StoredRecurrence hJ s h z cache P.a score sd.rounds k) (sd.rounds k)) := by
  obtain ⟨cache, c0, c1, mix, r, hpr, hc, hr, hrun, hres, hs⟩ :=
    dirApproxV3CoarseRun_accepted_residual P hJ hNv s h z sd score ha hacc
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  refine ⟨cache, c0, c1, mix, k, hpr, hk, ?_⟩
  rw [hs, hk]
  rfl

end SqrtDiffusion.Algorithm.Execution
