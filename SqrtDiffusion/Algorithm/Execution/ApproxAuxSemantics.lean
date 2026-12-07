import SqrtDiffusion.Algorithm.Execution.ApproxAuxProgram

/-! # Interpreted auxiliary tests

The interpreted auxiliary test at an index is the potential record built from the existing
`Tests.runCovariance` and `Oracle.runEstimate`; a block returns exactly a prefix of the potential
records in the order of `approxAuxOrdinal`, ending at the first rejection, and reads the draws of
no unreached index.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable {N M : ℕ} (hN : 0 < N) (P : ApproxStepParams) (s h : ℝ)
  (mesh : Fin (M + 1) → ℝ) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The covariance record of the auxiliary point as the existing covariance run. -/
def approxAuxCovarianceRecord (x : E) (gc : E × (Fin P.Jcov → E × E)) :
    ApproxCovarianceRecord P.Jcov ι :=
  ⟨s + 3 * h, x, gc,
    Tests.runCovariance (Oracle.normalizedField score) (s + 3 * h) P.a x gc.1 P.Jcov gc.2⟩

/-- The estimate record at the auxiliary point, as the existing coarse estimate run. -/
def approxAuxEstimateRecord (x : E) (ge : E × E) : ApproxEstimateRecord ι :=
  ⟨s + 3 * h, x, ge,
    Oracle.runEstimate .coarse (Oracle.normalizedField score) (s + 3 * h) P.a x ge.1 ge.2⟩

/-- Proof denotation of the interpreted auxiliary test. -/
def approxAuxPotentialRecord (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E) (gc : E × (Fin P.Jcov → E × E)) (ge : E × E)
    (p : ApproxAuxIndex M N) : ApproxAuxRecord P.Jcov N M ι :=
  let x := approxAuxPoint hN P s h mesh d zE p
  let c := approxAuxCovarianceRecord P s h score x gc
  if approxAccepts c.run.statistic P.κcov P.L then
    let e := approxAuxEstimateRecord P s h score x ge
    ⟨p, x, c, some e, some (approxEqualTime x zE e eulerEst)⟩
  else ⟨p, x, c, none, none⟩

/-- The raw events of the interpreted auxiliary test. -/
def approxAuxEvents (zE : E)
    (d : Fin M → Fin (N + 1) → E) (gc : E × (Fin P.Jcov → E × E)) (ge : E × E)
    (p : ApproxAuxIndex M N) : List (ScoreEvent ι) :=
  let x := approxAuxPoint hN P s h mesh d zE p
  let c := approxAuxCovarianceRecord P s h score x gc
  scoreEvent score (approxAnchorEvaluation (s + 3 * h) P.a x gc.1) ::
      approxProbeEvents (s + 3 * h) P.a x score
        (Oracle.queryScale P.a • (approxAnchorEvaluation (s + 3 * h) P.a x gc.1).evaluate score)
        P.Jcov gc.2 ++
    (if approxAccepts c.run.statistic P.κcov P.L then
      (approxAuxEstimateRecord P s h score x ge).run.evaluations.map (scoreEvent score)
     else [])

theorem run_approxAuxTestProgram (ha : 0 < P.a) (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E) (gc : E × (Fin P.Jcov → E × E)) (ge : E × E)
    (p : ApproxAuxIndex M N) :
    run score (approxAuxTestProgram hN P s h mesh zE eulerEst d gc ge p) =
      (approxAuxPotentialRecord hN P s h mesh score zE eulerEst d gc ge p,
        approxAuxEvents hN P s h mesh score zE d gc ge p) := by
  unfold approxAuxTestProgram approxAuxPotentialRecord approxAuxEvents
  simp only [run_bind, run_approxCovarianceRecordProgram _ _ P.a ha]
  by_cases hx : approxAccepts
      (Tests.runCovariance (Oracle.normalizedField score) (s + 3 * h) P.a
        (approxAuxPoint hN P s h mesh d zE p) gc.1 P.Jcov gc.2).statistic P.κcov P.L = true
  · simp only [approxAuxCovarianceRecord, hx, ite_true, run_map, run_approxEstimateRecordProgram]
    rfl
  · simp only [approxAuxCovarianceRecord, hx]
    rfl

theorem run_approxAuxBlockProgram_prefix (ha : 0 < P.a) (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E)
    (gc : ApproxAuxIndex M N → E × (Fin P.Jcov → E × E)) (ge : ApproxAuxIndex M N → E × E) :
    (run score (approxAuxBlockProgram hN P s h mesh zE eulerEst d gc ge)).1.2 =
      (List.ofFn fun l : Fin (approxAuxCount M N) =>
        approxAuxPotentialRecord hN P s h mesh score zE eulerEst d
          (gc ((approxAuxOrdinal M N).symm l)) (ge ((approxAuxOrdinal M N).symm l))
          ((approxAuxOrdinal M N).symm l)).take
        (run score (approxAuxBlockProgram hN P s h mesh zE eulerEst d gc ge)).1.2.length := by
  have := run_untilReject_used_prefix score (approxAuxAccept P) (approxAuxCount M N)
    (fun l => approxAuxTestProgram hN P s h mesh zE eulerEst d
      (gc ((approxAuxOrdinal M N).symm l)) (ge ((approxAuxOrdinal M N).symm l))
      ((approxAuxOrdinal M N).symm l))
  simpa only [approxAuxBlockProgram, run_approxAuxTestProgram hN P s h mesh score ha] using this

/-- Every reached auxiliary record is the potential record of its own index and draws. -/
theorem run_approxAuxBlockProgram_mem (ha : 0 < P.a) (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E)
    (gc : ApproxAuxIndex M N → E × (Fin P.Jcov → E × E)) (ge : ApproxAuxIndex M N → E × E)
    {r : ApproxAuxRecord P.Jcov N M ι}
    (hr : r ∈ (run score (approxAuxBlockProgram hN P s h mesh zE eulerEst d gc ge)).1.2) :
    ∃ p, r = approxAuxPotentialRecord hN P s h mesh score zE eulerEst d (gc p) (ge p) p := by
  rw [run_approxAuxBlockProgram_prefix hN P s h mesh score ha] at hr
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hr)
  exact ⟨(approxAuxOrdinal M N).symm i, hi.symm⟩

end SqrtDiffusion.Algorithm.Execution
