import SqrtDiffusion.Algorithm.Execution.ReachedKLFullSeed
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgActual

/-! # Per-replica failure on the actual executed prefix: all arrays executed

The literal per-replica event of the predictor exception.  The forward KL statistic is
computed from the stored raw replies of the starting run and of the `J+1` Euler runs.  These
arrays are *executed* once the starting test and the Euler tests before the last Euler point
accepted; the forward KL test itself reads the arrays and makes no evaluation.  The event is:
the arrays were executed and some individual replica, computed from the stored replies, differs
by more than `η` from the same replica with exact means at the same realized query points and
cache.  It is not implied by, and does not imply, an error of the median statistic
(`exists_replica_error_without_median_error`).  The existing event
`prefixKLReplicaFailure` additionally requires that the forward KL test was reached
(`prefixKLReplicaFailure_imp_arrayFailure`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- All `2 J_cov (J+2)` probe calls of the starting run and of the `J+1` Euler runs were executed:
the returned prefix holds the starting record and all `J+1` Euler records.  The forward KL test
may or may not have accepted. -/
def prefixKLArraysExecuted {P : DirApproxParams} : DirApproxV3KLPrefixResult P ι → Prop
  | .startRejected .. => False
  | .eulerRejected _ _ cs => cs.length = P.J + 1
  | .klRejected .. => True
  | .ready .. => True

/-- Per-replica failure: the arrays were executed, and some replica `Ŝ_{KL,i}` computed from the
stored raw replies differs by more than `η` from the replica with exact means at the same realized
query points and cache. -/
def prefixKLArrayFailure (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h : ℝ) (z : E) (η : ℝ) (r : DirApproxV3KLPrefixResult P ι) : Prop :=
  prefixKLArraysExecuted r ∧
    match r with
    | .startRejected .. => False
    | .eulerRejected cache c0 cs | .klRejected cache c0 cs | .ready cache c0 cs =>
      ∃ i : Fin P.Jcov, η < |storedKLReplica P h z cache c0 cs i -
        Tests.approxKLExactReplica prior s (Real.exp (3*h)) P.a P.J z cache
          (dirApproxV3KLDirection c0 cs i)|

/-! ### Structural facts -/

theorem prefixKLArrayFailure_startRejected (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h : ℝ) (z : E) (η : ℝ) (cache : E)
    (c0 : DirApproxV3CovRecord P.Jcov ι) :
    ¬prefixKLArrayFailure prior P s h z η (.startRejected cache c0) := by
  simp [prefixKLArrayFailure, prefixKLArraysExecuted]

theorem prefixKLArrayFailure_eulerRejected_of_length_lt (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h : ℝ) (z : E) (η : ℝ) (cache : E)
    (c0 : DirApproxV3CovRecord P.Jcov ι) (cs : List (DirApproxV3KLEulerRecord P ι))
    (hlt : cs.length < P.J + 1) :
    ¬prefixKLArrayFailure prior P s h z η (.eulerRejected cache c0 cs) := by
  simp only [prefixKLArrayFailure, prefixKLArraysExecuted]
  omega

/-- Empty replica array regression: with `J_cov = 0` there is no replica, so no failure. -/
theorem not_prefixKLArrayFailure_of_Jcov_eq_zero (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h : ℝ) (z : E) (η : ℝ) (hJc : P.Jcov = 0)
    (r : DirApproxV3KLPrefixResult P ι) : ¬prefixKLArrayFailure prior P s h z η r := by
  rintro ⟨-, hr⟩
  cases r with
  | startRejected => exact hr
  | eulerRejected cache c0 cs => obtain ⟨i, -⟩ := hr; exact (Fin.cast hJc i).elim0
  | klRejected cache c0 cs => obtain ⟨i, -⟩ := hr; exact (Fin.cast hJc i).elim0
  | ready cache c0 cs => obtain ⟨i, -⟩ := hr; exact (Fin.cast hJc i).elim0

/-- The existing event, which requires the forward KL test to be reached, is contained in the
per-replica failure on the executed arrays. -/
theorem prefixKLReplicaFailure_imp_arrayFailure (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h : ℝ) (z : E) (η : ℝ) (r : DirApproxV3KLPrefixResult P ι)
    (hr : prefixKLReplicaFailure prior P s h z η r) : prefixKLArrayFailure prior P s h z η r := by
  cases r with
  | startRejected => exact hr.elim
  | eulerRejected => exact hr.elim
  | klRejected cache c0 cs => exact ⟨trivial, hr⟩
  | ready cache c0 cs => exact ⟨trivial, hr⟩

/-! ### The event along the actual run -/

/-- Acceptances of a prefix of the block; all tests but the last accept. -/
theorem untilRejectValues_length_eq_iff {X : Type*} (accept : X → Bool) :
    ∀ (n : ℕ) (x : Fin n → X),
      (untilRejectValues accept n x).2.length = n ↔
        ∀ i : Fin n, i.val + 1 < n → accept (x i) = true
  | 0, x => by simp [untilRejectValues]
  | n + 1, x => by
    by_cases h0 : accept (x 0) = true
    · have ih := untilRejectValues_length_eq_iff accept n (fun i => x i.succ)
      simp only [untilRejectValues, h0, ite_true, List.length_cons, add_left_inj, ih]
      constructor
      · intro H i hi
        cases i using Fin.cases with
        | zero => exact h0
        | succ j =>
          simp only [Fin.val_succ] at hi
          exact H j (by omega)
      · intro H j hj
        exact H j.succ (by simp only [Fin.val_succ]; omega)
    · have h0' : accept (x 0) = false := by simpa using h0
      simp only [untilRejectValues, h0', Bool.false_eq_true, ite_false, List.length_singleton]
      constructor
      · intro H i hi
        exfalso
        omega
      · intro H
        by_contra hn
        have := H 0 (by simp; omega)
        simp [h0'] at this

section Run
variable (P : DirApproxParams) (s h : ℝ) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- A rejection inside the Euler block: the interpreted prefix holds the cache, the starting record,
and the returned prefix of the potential Euler records, with the block flag false after the accepted
starting test. -/
theorem dirApproxV3KLPrefixPotential_eulerRejected (ha : 0 < P.a) (cache : E)
    (c0 : DirApproxV3CovRecord P.Jcov ι) (cs : List (DirApproxV3KLEulerRecord P ι))
    (hr : dirApproxV3KLPrefixPotential P s h z sd score = DirApproxV3KLPrefixResult.eulerRejected cache c0 cs) :
    cache = Oracle.normalizedField score s z ∧
      c0 = dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0) ∧
      approxAccepts c0.run.statistic P.κmom P.L = true ∧
      (dirApproxV3KLEulerBlockPotential P s h z cache sd score).1 = false ∧
      (dirApproxV3KLEulerBlockPotential P s h z cache sd score).2 = cs ∧
      cs = (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)).take cs.length ∧
      cs.length ≤ P.J + 1 := by
  have hl := dirApproxV3KLEulerBlockPotential_length P s h z
    (Oracle.normalizedField score s z) sd score ha
  have hp := dirApproxV3KLEulerBlockPotential_prefix P s h z
    (Oracle.normalizedField score s z) sd score
  unfold dirApproxV3KLPrefixPotential dirApproxV3KLAfterStartPotential at hr
  dsimp only at hr
  split_ifs at hr with h0 h1 h2
  cases hr
  refine ⟨rfl, rfl, h0, by simpa using h1, rfl, ?_, hl.1⟩
  exact hp

/-- **The arrays of the actual run are executed iff the starting test and the Euler tests before
the last Euler point accept.** -/
theorem prefixKLArraysExecuted_run_iff (ha : 0 < P.a) :
    prefixKLArraysExecuted (run score (dirApproxV3KLPrefixProgram P s h z sd)).1 ↔
      approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z)
        P.Jcov (dirApproxV3KLDirs sd 0)).run.statistic P.κmom P.L = true ∧
      ∀ l : Fin (P.J + 1), l ≠ Fin.last P.J →
        dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s z)
          (dirApproxV3KLEulerPotentialRecord P s h z (Oracle.normalizedField score s z) sd score l) = true := by
  rw [run_dirApproxV3KLPrefixProgram P s h z sd score ha]
  have hflag := dirApproxV3KLEulerBlockPotential_flag_iff P s h z
    (Oracle.normalizedField score s z) sd score
  have hlen := untilRejectValues_length_eq_iff
    (dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s z)) (P.J + 1)
    (dirApproxV3KLEulerPotentialRecord P s h z (Oracle.normalizedField score s z) sd score)
  have hlen' : (dirApproxV3KLEulerBlockPotential P s h z (Oracle.normalizedField score s z) sd
      score).2.length = P.J + 1 ↔ _ := hlen
  have hlast : ∀ l : Fin (P.J + 1), l ≠ Fin.last P.J ↔ l.val + 1 < P.J + 1 := by
    intro l
    constructor
    · intro hne
      have : l.val ≠ P.J := fun hv => hne (Fin.ext (by simpa using hv))
      omega
    · intro hlt hl
      subst hl
      simp at hlt
  generalize hp : dirApproxV3KLPrefixPotential P s h z sd score = pr
  cases pr with
  | startRejected cache c0 =>
    have : ¬ approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z)
        P.Jcov (dirApproxV3KLDirs sd 0)).run.statistic P.κmom P.L = true := by
      intro hh
      unfold dirApproxV3KLPrefixPotential dirApproxV3KLAfterStartPotential at hp
      dsimp only at hp
      split_ifs at hp
    simp [prefixKLArraysExecuted, this]
  | eulerRejected cache c0 cs =>
    obtain ⟨hc, hc0, h0, hf, hcs, -, -⟩ :=
      dirApproxV3KLPrefixPotential_eulerRejected P s h z sd score ha cache c0 cs hp
    subst hc
    subst hc0
    simp only [prefixKLArraysExecuted, h0, true_and]
    rw [← hcs, hlen']
    simp only [hlast]
  | klRejected cache c0 cs =>
    obtain ⟨hc, hc0, hcs, h0, h1, -⟩ :=
      dirApproxV3KLPrefixPotential_klRejected P s h z sd score ha cache c0 cs hp
    subst hc
    simp only [prefixKLArraysExecuted, true_iff]
    subst hc0
    exact ⟨h0, fun l _ => h1 l⟩
  | ready cache c0 cs =>
    obtain ⟨hc, hc0, hcs, h0, h1, -⟩ :=
      dirApproxV3KLPrefixPotential_ready P s h z sd score ha cache c0 cs hp
    subst hc
    simp only [prefixKLArraysExecuted, true_iff]
    subst hc0
    exact ⟨h0, fun l _ => h1 l⟩

/-- The same event through the decisions of `dirApproxV3KLDecision`: this is the reach of the last
Euler slot, `startCov` and every `eulerCov l` with `l ≠ last` accept. -/
theorem prefixKLArraysExecuted_run_iff_decision (ha : 0 < P.a) (hJ : 2 ≤ P.J) :
    prefixKLArraysExecuted (run score (dirApproxV3KLPrefixProgram P s h z sd)).1 ↔
      dirApproxV3KLDecision P hJ s h score z sd .startCov = true ∧
      ∀ l : Fin (P.J + 1), l ≠ Fin.last P.J →
        dirApproxV3KLDecision P hJ s h score z sd (.eulerCov l) = true := by
  rw [prefixKLArraysExecuted_run_iff P s h z sd score ha]
  refine and_congr Iff.rfl (forall_congr' fun l => imp_congr_right fun hl => ?_)
  simp [dirApproxV3KLDecision, hl, dirApproxV3KLVEulerStat]
  rfl

end Run

section Failure
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (P : DirApproxParams) (s h : ℝ) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The stored directions of a complete record are the Gaussian array. -/
theorem dirApproxV3KLDirection_complete (cache : EuclideanSpace ℝ ι) (i : Fin P.Jcov) :
    dirApproxV3KLDirection
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i = sd.gauss i := by
  have hrec : ∀ (j : Fin (P.J + 2)),
      dirApproxV3KLRecordAt (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
        (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) j =
      some (if j.val = 0 then dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)
            else dirApproxV3KLEulerRecordOf P s h z cache sd score j) := by
    intro j
    unfold dirApproxV3KLRecordAt
    by_cases hj : j.val = 0
    · simp [hj]
    · have hl : j.val - 1 < P.J + 1 := by omega
      have hj' : (⟨j.val - 1, hl⟩ : Fin (P.J + 1)).succ = j := by
        ext; simp; omega
      simp only [hj, ↓reduceIte, List.getElem?_ofFn, hl, dite_true,
        dirApproxV3KLEulerPotentialRecord, hj']
      rfl
  have hG : ∀ i j, dirApproxV3KLDirection
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i j = sd.gauss i j := by
    intro i j
    unfold dirApproxV3KLDirection
    rw [hrec j]
    by_cases hj : j.val = 0
    · have : j = 0 := Fin.ext hj
      subst this
      rfl
    · simp only [hj, ↓reduceIte]
      rfl
  exact funext (hG i)

/-- On complete records the replica error is the error of the field-level replica. -/
theorem storedKLReplica_error_complete (cache : EuclideanSpace ℝ ι) (i : Fin P.Jcov) :
    storedKLReplica P h z cache
        (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
        (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i -
      Tests.approxKLExactReplica prior s (Real.exp (3*h)) P.a P.J z cache
        (dirApproxV3KLDirection
          (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
          (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i) =
      Tests.approxKLFieldReplica (Oracle.normalizedField score) s (Real.exp (3*h)) P.a P.J z cache
          (sd.gauss i) -
        Tests.approxKLExactReplica prior s (Real.exp (3*h)) P.a P.J z cache (sd.gauss i) := by
  rw [storedKLReplica_eq_field P s h z cache sd score i,
    dirApproxV3KLDirection_complete P s h z sd score cache i]

/-- **The per-replica failure along the actual run.**  The arrays are executed, and some replica
`Ŝ_{KL,i}` computed from the stored replies differs by more than `η` from the replica with exact
means at the same realized query points `x_{j,i}^{est,±}` and cache: the exact replica depends only
on `z`, the cache and the Gaussian array `G_i`, which the run does not alter. -/
theorem prefixKLArrayFailure_run_iff (ha : 0 < P.a) (η : ℝ) :
    prefixKLArrayFailure prior P s h z η (run score (dirApproxV3KLPrefixProgram P s h z sd)).1 ↔
      prefixKLArraysExecuted (run score (dirApproxV3KLPrefixProgram P s h z sd)).1 ∧
      ∃ i : Fin P.Jcov, η < |Tests.klReplicaErrorAt prior (Oracle.normalizedField score)
        s (Real.exp (3*h)) P.a P.J P.Jcov (fun x : EuclideanSpace ℝ ι => x)
        (fun x => Oracle.normalizedField score s x) i (z, sd.gauss)| := by
  simp only [Tests.klReplicaErrorAt]
  rw [run_dirApproxV3KLPrefixProgram P s h z sd score ha]
  generalize hp : dirApproxV3KLPrefixPotential P s h z sd score = pr
  cases pr with
  | startRejected cache c0 =>
    exact and_congr_right fun hex => hex.elim
  | eulerRejected cache c0 cs =>
    obtain ⟨hc, hc0, -, -, -, hcs, -⟩ :=
      dirApproxV3KLPrefixPotential_eulerRejected P s h z sd score ha cache c0 cs hp
    refine and_congr_right fun hex => ?_
    have hex' : cs.length = P.J + 1 := hex
    rw [hex', List.take_of_length_le (by simp)] at hcs
    subst hc
    subst hc0
    subst hcs
    exact exists_congr fun i => by rw [storedKLReplica_error_complete prior P s h z sd score _ i]
  | klRejected cache c0 cs =>
    obtain ⟨hc, hc0, hcs, -⟩ :=
      dirApproxV3KLPrefixPotential_klRejected P s h z sd score ha cache c0 cs hp
    refine and_congr_right fun hex => ?_
    subst hc
    subst hc0
    subst hcs
    exact exists_congr fun i => by rw [storedKLReplica_error_complete prior P s h z sd score _ i]
  | ready cache c0 cs =>
    obtain ⟨hc, hc0, hcs, -⟩ :=
      dirApproxV3KLPrefixPotential_ready P s h z sd score ha cache c0 cs hp
    refine and_congr_right fun hex => ?_
    subst hc
    subst hc0
    subst hcs
    exact exists_congr fun i => by rw [storedKLReplica_error_complete prior P s h z sd score _ i]

end Failure

/-! ### Dependence on the Gaussian array only, and measurability -/

theorem prefixKLArrayFailure_run_congr_gauss
    (prior : Measure E) [IsProbabilityMeasure prior] (P : DirApproxParams)
    (s h η : ℝ) (z : E) (sd td : DirApproxV3KLSeeds P ι) (score : ℝ → E → E)
    (ha : 0 < P.a) (hg : sd.gauss = td.gauss) :
    prefixKLArrayFailure prior P s h z η (run score (dirApproxV3KLPrefixProgram P s h z sd)).1 ↔
      prefixKLArrayFailure prior P s h z η (run score (dirApproxV3KLPrefixProgram P s h z td)).1 := by
  rw [prefixKLArrayFailure_run_iff prior P s h z sd score ha η,
    prefixKLArrayFailure_run_iff prior P s h z td score ha η,
    prefixKLArraysExecuted_run_iff P s h z sd score ha,
    prefixKLArraysExecuted_run_iff P s h z td score ha]
  have hdirs (j : Fin (P.J + 2)) : dirApproxV3KLDirs sd j = dirApproxV3KLDirs td j := by
    funext i
    exact congrFun (congrFun hg i) j
  simp only [dirApproxV3KLEulerPotentialRecord, dirApproxV3KLEulerRecordOf, hdirs, hg]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_prefixKLArraysExecuted_run
    (P : DirApproxParams) (s h : ℝ) (ha : 0 < P.a)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    (z : Ω → E) (hz : Measurable z) (sd : Ω → DirApproxV3KLSeeds P ι)
    (hG : ∀ i j, Measurable (fun ω => (sd ω).gauss i j)) :
    MeasurableSet {ω | prefixKLArraysExecuted
      (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1} := by
  have hc : Measurable (fun ω => Oracle.normalizedField score s (z ω)) :=
    (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk hz)
  have hg (j : Fin (P.J + 2)) : Measurable (fun ω => dirApproxV3KLDirs (sd ω) j) :=
    measurable_pi_iff.mpr fun i => hG i j
  have hstart : Measurable (fun ω => approxAccepts
      (dirApproxV3KLCovRecordOf score s P.a (z ω) (Oracle.normalizedField score s (z ω))
        P.Jcov (dirApproxV3KLDirs (sd ω) 0)).run.statistic P.κmom P.L) :=
    approxMeasurable_accepts (dirApproxV3KLMeasurable_covStatistic score hscore s P.a P.Jcov hz hc (hg 0)) _ _
  have heuler (l : Fin (P.J + 1)) : Measurable (fun ω =>
      dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s (z ω))
        (dirApproxV3KLEulerPotentialRecord P s h (z ω) (Oracle.normalizedField score s (z ω)) (sd ω) score l)) := by
    have hx : Measurable (fun ω => dirApproxV3KLPoint P h (z ω) (Oracle.normalizedField score s (z ω)) l.succ) := by
      unfold dirApproxV3KLPoint Tests.approxKLPoint
      exact hz.add (hc.const_smul (Tests.approxKLScale (Real.exp (3*h)) P.J l.succ-1))
    have hcen : Measurable (fun ω => dirApproxV3KLCenter P h (Oracle.normalizedField score s (z ω)) l.succ) := by
      unfold dirApproxV3KLCenter
      exact hc.const_smul (dirApproxV3KLScale P h l.succ)
    exact approxMeasurable_accepts (dirApproxV3KLMeasurable_momentStatistic score hscore
      (dirApproxV3KLTime P s h l.succ) P.a (dirApproxV3KLScale P h l.succ) P.Jcov
      hx hcen hc (hg l.succ)) _ _
  have heq : {ω | prefixKLArraysExecuted
      (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1} =
      {ω | approxAccepts (dirApproxV3KLCovRecordOf score s P.a (z ω)
        (Oracle.normalizedField score s (z ω)) P.Jcov (dirApproxV3KLDirs (sd ω) 0)).run.statistic
          P.κmom P.L = true} ∩
      ⋂ l : Fin (P.J + 1), ⋂ _ : l ≠ Fin.last P.J,
        {ω | dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s (z ω))
          (dirApproxV3KLEulerPotentialRecord P s h (z ω) (Oracle.normalizedField score s (z ω))
            (sd ω) score l) = true} := by
    ext ω
    simpa only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] using
      prefixKLArraysExecuted_run_iff P s h (z ω) (sd ω) score ha
  rw [heq]
  exact (hstart (measurableSet_singleton true)).inter
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      heuler l (measurableSet_singleton true))

theorem measurableSet_prefixKLArrayFailure_run
    (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h η : ℝ) (hh : 0 ≤ h) (ha : 0 < P.a)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    (z : Ω → E) (hz : Measurable z) (sd : Ω → DirApproxV3KLSeeds P ι)
    (hG : ∀ i j, Measurable (fun ω => (sd ω).gauss i j)) :
    MeasurableSet {ω | prefixKLArrayFailure prior P s h (z ω) η
      (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1} := by
  have hc : Measurable (fun ω => Oracle.normalizedField score s (z ω)) :=
    (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk hz)
  have herr (i : Fin P.Jcov) : Measurable (fun ω => Tests.klReplicaError prior
      (Oracle.normalizedField score) s (Real.exp (3*h)) P.a P.J z
      (fun ω => Oracle.normalizedField score s (z ω)) (fun ω => (sd ω).gauss i) ω) :=
    Tests.measurable_klReplicaError_of_field prior (Oracle.normalizedField score)
      (Oracle.measurable_normalizedField hscore) s (Real.exp (3*h)) P.a P.J
      (Real.one_le_exp (by positivity)) ha z (fun ω => Oracle.normalizedField score s (z ω))
      (fun ω => (sd ω).gauss i) hz hc (measurable_pi_iff.mpr fun j => hG i j)
  have heq : {ω | prefixKLArrayFailure prior P s h (z ω) η
      (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1} =
      {ω | prefixKLArraysExecuted (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1} ∩
      ⋃ i : Fin P.Jcov, {ω | η < |Tests.klReplicaError prior (Oracle.normalizedField score)
        s (Real.exp (3*h)) P.a P.J z (fun ω => Oracle.normalizedField score s (z ω))
        (fun ω => (sd ω).gauss i) ω|} := by
    ext ω
    simpa only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Tests.klReplicaError, Tests.klReplicaErrorAt] using
      prefixKLArrayFailure_run_iff prior P s h (z ω) (sd ω) score ha η
  rw [heq]
  apply (measurableSet_prefixKLArraysExecuted_run P s h ha score hscore z hz sd hG).inter
  apply MeasurableSet.iUnion
  intro i
  simpa only [Real.norm_eq_abs] using measurableSet_lt measurable_const (herr i).norm

/-! ### Probability on the retained Gaussian arrays

The proofs of the existing bounds for the event reached only through the forward KL test discard the
reach conjunct and bound the union over individual replicas.  The same bounds hold for the larger
event `prefixKLArrayFailure`, with the same right-hand side. -/

theorem prefixKLArrayFailure_source_retained_le
 {S:DirApproxSchedData}(G:DirKLSchedCal S){h:ℝ}(hlo:S.hF≤h) (hhi:h≤S.hC)
 {ι:Type*}[Fintype ι][DecidableEq ι]
 (prior:Measure (EuclideanSpace ℝ ι))[IsProbabilityMeasure prior]
 (hprior:(∫⁻x,ENNReal.ofReal (‖x‖^2)∂prior)≠∞)
 (score:ℝ→EuclideanSpace ℝ ι→EuclideanSpace ℝ ι)
 (hscore:Measurable (Function.uncurry score)) (s:ℝ)
 (μ:Measure (EuclideanSpace ℝ ι))[IsFiniteMeasure μ](hmu:μ≤Channel.outputLaw prior s)
 (baseSeeds:EuclideanSpace ℝ ι→DirApproxV3KLSeeds (schedParams S h) ι)
 (umax εsc c_rep:ℝ) (hrep:0<c_rep)
 (hass:ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
 (hu:s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax):
 let ν:=μ.restrict (dirKLPredStart S h prior score s)
 let P:=schedParams S h
 ((ν.prod (Tests.klArrayLaw (ι:=ι) S.J S.J)).restrict
   (Tests.klRetentionAll prior s (Real.exp (3*h)) (S.prec h) S.J S.J
     (fun z=>z) (fun z=>Oracle.normalizedField score s z) (dirKLPredBarX S h prior s)))
   {p | let sd := {(baseSeeds p.1) with gauss:=p.2}
     prefixKLArrayFailure prior P s h p.1 (c_rep/S.L2)
       (run score (dirApproxV3KLPrefixProgram P s h p.1 sd)).1} ≤
 ENNReal.ofReal ((576*Real.exp 3*(S.J:ℝ)*S.L2^2/(S.c.ca*c_rep^2))*
   S.sched.barH h*εsc^2/S.eta)
 := by
  let ν := μ.restrict (dirKLPredStart S h prior score s)
  let trB := S.prec h*(16*S.d1/dirKLPredTheta)
  let Bδ := (Oracle.queryScale (S.prec h)*((Real.exp (3*h)-1)*S.Ec h)/Real.sqrt (S.prec h))^2
  have Gd := dirKLPred_guards G hlo hhi
  have hh : 0≤h := (S.sched.hF_pos.trans_le hlo).le
  have h3 := S.three_h_le_log_two hlo hhi
  have hmarg : ((Real.exp (3*h)-1)*S.Ec h/Real.sqrt (S.prec h)+
      Real.sqrt (S.prec h)*(Real.exp (3*h)*S.Ec h+385*Real.sqrt (17*S.d1)))^2≤1/S.L1 := by
    have hJ0 : 0<S.J := S.sched.common.J_pos
    exact Gd.hmargin ⟨.eulerCov 0,⟨0,by show 0<2*S.J;omega⟩⟩ (by simp)
  have hyp := dirKLPred_klScoreHyp hlo hhi prior hprior score hscore s μ hmu
    Gd.Num Gd.hcfpos umax εsc hass hu hmarg
  have hcache : Measurable (fun z => Oracle.normalizedField score s z) :=
    (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_id)
  have hp2 : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hb : ∀j,Measurable (dirKLPredBarX S h prior s j) :=
    fun j => Posterior.measurable_eulerMap prior hp2 s _
  have htr0 : 0≤trB := by
    dsimp [trB]
    have := S.prec_pos h
    have := S.sched.common.one_lt_d1
    unfold dirKLPredTheta
    positivity
  have hB0 : 0≤Bδ := sq_nonneg _
  have hbound := dirApproxV3KL_replica_firstFailure_le_sched S hh h3 ν prior
    (Oracle.normalizedField score) s S.L1 1 (Real.exp 1) trB Bδ εsc c_rep
    S.L1_pos one_pos (Real.exp_pos 1).le htr0 hB0 hrep id
    (fun z => Oracle.normalizedField score s z) (dirKLPredBarX S h prior s)
    measurable_id hcache hb hyp
  refine (measure_mono ?_).trans (hbound.trans ?_)
  · intro p hp
    have hbad := (prefixKLArrayFailure_run_iff prior (schedParams S h) s h p.1
      {(baseSeeds p.1) with gauss := p.2} score (S.prec_pos h) (c_rep/S.L2)).1 hp
    exact hbad.2
  · apply ENNReal.ofReal_le_ofReal
    obtain ⟨htr,hB⟩ := dirKLPred_margin_facts G hlo hhi
    have hL1 : 1≤S.L1 := by have := S.L1_ge;linarith
    have hinv : 1/(2*S.L1)≤1/2 := by
      apply (div_le_div_iff₀ (by positivity : 0<2*S.L1) (by norm_num : (0:ℝ)<2)).2
      linarith
    have hexp : Real.exp 1*Real.exp (1+1/(2*S.L1)+trB/2)≤Real.exp 3 := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      change trB≤1 at htr
      linarith
    have hcoeff : 288*(Real.exp 1*Real.exp (1+1/(2*S.L1)+trB/2))*(1+Bδ)≤576*Real.exp 3 := by
      change Bδ≤1 at hB
      calc _≤288*Real.exp 3*2 := by
             gcongr
             linarith
           _=576*Real.exp 3 := by ring
    have hca := S.c.ca_pos
    have heta := S.sched.eta_pos
    have hbar : 0≤S.sched.barH h := (S.sched.barH_pos h).le
    have hfactor : 0≤(S.J:ℝ)*(S.L2^2/(S.c.ca*c_rep^2))*S.sched.barH h*εsc^2/S.eta := by positivity
    have hout := mul_le_mul_of_nonneg_right hcoeff hfactor
    convert hout using 1 <;> ring


section Source
variable [DecidableEq ι]
variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF≤h) (hhi : h≤S.hC)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hprior : (∫⁻x,ENNReal.ofReal (‖x‖^2)∂prior)≠∞)
    (score : ℝ→(EuclideanSpace ℝ ι)→(EuclideanSpace ℝ ι)) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ≤Channel.outputLaw prior s)
    (umax εsc c_rep : ℝ) (hrep : 0<c_rep)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax)
include G hlo hhi hprior hscore hmu hrep hass hu


theorem prefixKLArrayFailure_source_seed_retained_le :
    let ν := μ.restrict (dirKLPredStart S h prior score s)
    let P := schedParams S h
    (ν.prod (dirApproxV3KLSeedLaw P ι))
      ({q | prefixKLArrayFailure prior P s h q.1 (c_rep/S.L2)
        (run score (dirApproxV3KLPrefixProgram P s h q.1 (dirApproxV3KLToSeeds q.2))).1} ∩
        dirKLPredRetKL S h prior score s)≤
      ENNReal.ofReal ((576*Real.exp 3*(S.J:ℝ)*S.L2^2/(S.c.ca*c_rep^2))*S.sched.barH h*εsc^2/S.eta) := by
  let A := dirKLPredStart S h prior score s
  let ν := μ.restrict A
  let zeroSeeds : (EuclideanSpace ℝ ι)→DirApproxV3KLSeeds (schedParams S h) ι := fun _ => ⟨0,0,0,0⟩
  let f : (EuclideanSpace ℝ ι) × DirApproxV3KLFlat (schedParams S h) ι→(EuclideanSpace ℝ ι) × (Fin S.J→Fin (S.J+2)→(EuclideanSpace ℝ ι)) :=
    fun q => (q.1,fun i j => (dirApproxV3KLToSeeds q.2).gauss i j)
  let R := Tests.klRetentionAll prior s (Real.exp (3*h)) (S.prec h) S.J S.J id
    (fun z => Oracle.normalizedField score s z) (dirKLPredBarX S h prior s)
  let B : Set ((EuclideanSpace ℝ ι) × (Fin S.J→Fin (S.J+2)→(EuclideanSpace ℝ ι))) := {p |
    prefixKLArrayFailure prior (schedParams S h) s h p.1 (c_rep/S.L2)
      (run score (dirApproxV3KLPrefixProgram (schedParams S h) s h p.1
        {(zeroSeeds p.1) with gauss := p.2})).1}
  have hGm : Measurable (fun g : DirApproxV3KLFlat (schedParams S h) ι =>
      fun i j => (dirApproxV3KLToSeeds g).gauss i j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      dirApproxV3KL_measurable_gauss (schedParams S h) measurable_id i j
  have hfm : Measurable f := measurable_fst.prodMk (hGm.comp measurable_snd)
  have hmap : (ν.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)).map f=
      ν.prod (Tests.klArrayLaw (ι := ι) S.J S.J) := by
    have he := Measure.map_prod_map ν (dirApproxV3KLSeedLaw (schedParams S h) ι)
      (f := id) (g := fun g : DirApproxV3KLFlat (schedParams S h) ι =>
        fun i j => (dirApproxV3KLToSeeds g).gauss i j) measurable_id hGm
    rw [Measure.map_id,dirKL_seedLaw_map_gauss] at he
    exact he.symm
  have hA : MeasurableSet A := measurableSet_dirKLPredStart S h prior score s hscore
  have hsupport : ∀ᵐq ∂ν.prod (dirApproxV3KLSeedLaw (schedParams S h) ι),q.1∈A := by
    dsimp only [ν]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (ae_restrict_mem (hA.prod MeasurableSet.univ)).mono fun q hq => hq.1
  have hbound := prefixKLArrayFailure_source_retained_le G hlo hhi prior hprior score hscore s
    μ hmu zeroSeeds umax εsc c_rep hrep hass hu
  refine (measure_mono_ae ?_).trans ((Measure.le_map_apply hfm.aemeasurable (B∩R)).trans ?_)
  · filter_upwards [hsupport] with q hq
    intro hp
    refine ⟨?_,hp.2 hq⟩
    exact (prefixKLArrayFailure_run_congr_gauss prior (schedParams S h) s h (c_rep/S.L2) q.1
      (dirApproxV3KLToSeeds q.2) {(zeroSeeds q.1) with gauss := (f q).2} score (S.prec_pos h) rfl).1 hp.1
  · rw [hmap]
    exact (Measure.le_restrict_apply R B).trans hbound

theorem prefixKLArrayFailure_source_seed_measure_le
    (hκ : S.X.κ≤1/64) (hκmix : S.X.κmix≤1) :
    let ν := μ.restrict (dirKLPredStart S h prior score s)
    let P := schedParams S h
    (ν.prod (dirApproxV3KLSeedLaw P ι))
      {q | prefixKLArrayFailure prior P s h q.1 (c_rep/S.L2)
        (run score (dirApproxV3KLPrefixProgram P s h q.1 (dirApproxV3KLToSeeds q.2))).1}≤
      dirKLPredRandBound S h ν+
        ENNReal.ofReal ((576*Real.exp 3*(S.J:ℝ)*S.L2^2/(S.c.ca*c_rep^2))*S.sched.barH h*εsc^2/S.eta) := by
  let ν := μ.restrict (dirKLPredStart S h prior score s)
  let Bad : Set ((EuclideanSpace ℝ ι) × DirApproxV3KLFlat (schedParams S h) ι) :=
    {q | prefixKLArrayFailure prior (schedParams S h) s h q.1 (c_rep/S.L2)
      (run score (dirApproxV3KLPrefixProgram (schedParams S h) s h q.1 (dirApproxV3KLToSeeds q.2))).1}
  have hν : ν≤Channel.outputLaw prior s := Measure.restrict_le_self.trans hmu
  have hret := dirKLPred_retAll_compl_le G hlo hhi hκ hκmix prior hprior score hscore s
    ν hν umax εsc hass hu
  have hgood := prefixKLArrayFailure_source_seed_retained_le G hlo hhi prior hprior score hscore s
    μ hmu umax εsc c_rep hrep hass hu
  have hsub : Bad⊆(dirKLPredRetAll S h prior score s)ᶜ ∪
      (Bad∩dirKLPredRetKL S h prior score s) := by
    intro q hq
    by_cases hr : q∈dirKLPredRetAll S h prior score s
    · exact Or.inr ⟨hq,hr.1⟩
    · exact Or.inl hr
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hret hgood))


end Source
/-! ### Regressions: individual replicas versus the median -/

/-- **A single bad replica coexists with a good median.**  With three replicas of values `2, 0, 0`
and exact values `0, 0, 0`, the first replica errs by more than `1`, while the lower middle order
statistics (`approxKLMedian`) coincide.  The per-replica event is therefore not the event of an
error of the median statistic. -/
theorem exists_replica_error_without_median_error :
    ∃ a b : Fin 3 → ℝ, (∃ i, 1 < |a i - b i|) ∧
      |Tests.approxKLMedian a - Tests.approxKLMedian b| = 0 := by
  refine ⟨![2, 0, 0], fun _ => 0, ⟨0, by norm_num⟩, ?_⟩
  have h1 : Tests.approxKLMedian (![2, 0, 0] : Fin 3 → ℝ) = 0 := by
    apply le_antisymm
    · apply Tests.approxKLMedian_le_of_count _ (by norm_num) 0
      have : (Finset.univ.filter fun i : Fin 3 => (![2, 0, 0] : Fin 3 → ℝ) i ≤ 0) = {1, 2} := by
        ext i
        fin_cases i <;> simp
      simp only [Tests.approxKLCountLE, this]
      decide
    · apply Tests.le_approxKLMedian _ (by norm_num)
      intro i
      fin_cases i <;> simp
  have h2 : Tests.approxKLMedian (fun _ : Fin 3 => (0 : ℝ)) = 0 := by
    apply le_antisymm
    · exact Tests.approxKLMedian_le _ (by norm_num) (fun _ => le_rfl)
    · exact Tests.le_approxKLMedian _ (by norm_num) (fun _ => le_rfl)
  rw [h1, h2]
  simp

/-- The converse direction: if every replica is accurate on the executed arrays, the median
statistic of the stored arrays is accurate (the order-statistic stability, one way only). -/
theorem prefixKLArrayFailure_run_median_error_le
    (prior : Measure E) [IsProbabilityMeasure prior] (P : DirApproxParams) (s h η : ℝ) (z : E)
    (sd : DirApproxV3KLSeeds P ι) (score : ℝ → E → E) (ha : 0 < P.a) (hJc : 0 < P.Jcov)
    (hno : ¬prefixKLArrayFailure prior P s h z η
      (run score (dirApproxV3KLPrefixProgram P s h z sd)).1)
    (hex : prefixKLArraysExecuted (run score (dirApproxV3KLPrefixProgram P s h z sd)).1) :
    |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3*h)) P.a P.J P.Jcov z
        (Oracle.normalizedField score s z) sd.gauss -
      Tests.approxKLExactStatistic prior s (Real.exp (3*h)) P.a P.J P.Jcov z
        (Oracle.normalizedField score s z) sd.gauss| ≤ η := by
  rw [prefixKLArrayFailure_run_iff prior P s h z sd score ha η] at hno
  have hall : ∀ i : Fin P.Jcov, |Tests.approxKLFieldReplica (Oracle.normalizedField score) s
      (Real.exp (3*h)) P.a P.J z (Oracle.normalizedField score s z) (sd.gauss i) -
      Tests.approxKLExactReplica prior s (Real.exp (3*h)) P.a P.J z
        (Oracle.normalizedField score s z) (sd.gauss i)| ≤ η := by
    intro i
    by_contra hi
    exact hno ⟨hex, i, not_le.mp hi⟩
  exact Tests.approxKLFieldStatistic_sub_exact_le prior (Oracle.normalizedField score) s
    (Real.exp (3*h)) P.a η P.J P.Jcov z _ sd.gauss hJc hall

end SqrtDiffusion.Algorithm.Execution
