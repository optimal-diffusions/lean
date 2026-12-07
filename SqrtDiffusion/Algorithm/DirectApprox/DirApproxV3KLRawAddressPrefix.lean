import SqrtDiffusion.Algorithm.Execution.CoarseRawFailure
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmFail

/-! # Literal predictor exception, slice A1: the executed trace of the prefix and the reached addresses

The executed raw events of the prefix of the coarse step (cache, starting covariance run, second moment tests at the
Euler points) are exactly the evaluations of the reached addresses `DirApproxV3KLEval P`: the address
`e = ⟨σ, i⟩` is executed iff the history `q = (z, f)` lies in `dirApproxV3KLReach σ` (every test closing before `σ`
accepted), and then its raw event is `scoreEvent score (dirKLEvaluation e q)`, with the time
`dirApproxV3KLEvalTime` and the query point `dirKLAsmEvalQuery`.  Here the generic `P`-level bridge; the loop,
the residual validation and the coarse step are in `DirApproxV3KLRawAddressCoarse.lean`.
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
universe u

/-! ### Generic list lemmas -/

section Generic

/-- A slot of a block is executed iff all tests of the earlier slots accepted. -/
theorem dirKL_lt_length_untilRejectValues_iff {X : Type*} (accept : X → Bool) :
    ∀ (n : ℕ) (v : Fin n → X) (i : ℕ), i < n →
      (i < (untilRejectValues accept n v).2.length ↔ ∀ i' : Fin n, i'.val < i → accept (v i') = true) := by
  intro n
  induction n with
  | zero => intro v i hi; omega
  | succ n ih =>
    intro v i hi
    by_cases h0 : accept (v 0) = true
    · simp only [untilRejectValues, h0, ite_true, List.length_cons]
      cases i with
      | zero => simp
      | succ i =>
        have := ih (fun i => v i.succ) i (by omega)
        rw [Nat.add_lt_add_iff_right, this, Fin.forall_fin_succ]
        simp [h0]
    · have h0' : accept (v 0) = false := by simpa using h0
      simp only [untilRejectValues, h0', Bool.false_eq_true, ite_false, List.length_cons,
        List.length_nil]
      cases i with
      | zero => simp
      | succ i =>
        constructor
        · intro hlt
          omega
        · intro hall
          exact absurd (hall 0 (by simp)) h0

/-- Membership in the events of the first `m` blocks. -/
theorem dirKL_mem_take_flatten_ofFn_iff {X : Type*} {n : ℕ} (F : Fin n → List X) (m : ℕ) (x : X) :
    x ∈ ((List.ofFn F).take m).flatten ↔ ∃ l : Fin n, l.val < m ∧ x ∈ F l := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hx⟩
    rw [List.mem_iff_getElem] at hL
    obtain ⟨j, hj, rfl⟩ := hL
    simp only [List.length_take, List.length_ofFn] at hj
    simp only [List.getElem_take, List.getElem_ofFn] at hx
    exact ⟨⟨j, by omega⟩, by simp only; omega, hx⟩
  · rintro ⟨l, hl, hx⟩
    refine ⟨F l, ?_, hx⟩
    rw [List.mem_iff_getElem]
    refine ⟨l.val, by simp only [List.length_take, List.length_ofFn]; omega, ?_⟩
    simp

end Generic


/-! ### The order of the slots and the reach -/

section Reach
variable {P : DirApproxParams}

theorem dirKL_slot_lt_eulerCov_iff (τ : DirApproxV3KLSlot P) (l : Fin (P.J + 1)) :
    τ < .eulerCov l ↔
      τ = .cache ∨ τ = .startCov ∨ ∃ l' : Fin (P.J + 1), l' < l ∧ τ = .eulerCov l' := by
  cases τ <;> simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKL_slot_lt_startCov_iff (τ : DirApproxV3KLSlot P) : τ < .startCov ↔ τ = .cache := by
  cases τ <;> simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKL_slot_lt_cache_iff (τ : DirApproxV3KLSlot P) : ¬ τ < .cache := by
  cases τ <;> simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

end Reach


/-! ### The evaluation of an address and the reach of the prefix slots -/

section Address
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The score evaluation of the address `e`** at the history `q = (z, f)`: its time `dirApproxV3KLEvalTime` and its query
point `dirKLAsmEvalQuery`. -/
def dirKLEvaluation (e : DirApproxV3KLEval P) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    Oracle.ScoreEvaluation (ι := ι) :=
  ⟨dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e,
    dirKLAsmEvalQuery P hJ hNv s h score e q⟩

/-- The slots of the prefix: the cache, the starting covariance run and the second moment tests at the Euler points. -/
def DirKLPrefixSlot : DirApproxV3KLSlot P → Prop
  | .cache => True
  | .startCov => True
  | .eulerCov _ => True
  | _ => False

variable {P hJ hNv s h score}

theorem dirKL_reach_cache (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    q ∈ dirApproxV3KLReach P hJ s h score .cache := fun τ hτ => absurd hτ (dirKL_slot_lt_cache_iff τ)

theorem dirKL_reach_startCov (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    q ∈ dirApproxV3KLReach P hJ s h score .startCov := by
  intro τ hτ
  rw [dirKL_slot_lt_startCov_iff] at hτ
  subst hτ
  rfl

/-- **The reach of the Euler slot `l`**: the starting test and the tests at the Euler points before `l` accepted. -/
theorem dirKL_reach_eulerCov_iff (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) (l : Fin (P.J + 1)) :
    q ∈ dirApproxV3KLReach P hJ s h score (.eulerCov l) ↔
      q ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
        ∀ l' : Fin (P.J + 1), l' < l → q ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l') := by
  constructor
  · intro hr
    exact ⟨hr _ ((dirKL_slot_lt_eulerCov_iff _ _).2 (Or.inr (Or.inl rfl))),
      fun l' hl' => hr _ ((dirKL_slot_lt_eulerCov_iff _ _).2 (Or.inr (Or.inr ⟨l', hl', rfl⟩)))⟩
  · rintro ⟨h0, h1⟩ τ hτ
    rcases (dirKL_slot_lt_eulerCov_iff _ _).1 hτ with rfl | rfl | ⟨l', hl', rfl⟩
    · rfl
    · exact h0
    · exact h1 l' hl'

end Address


/-! ### The events of a covariance run and of a grid -/

section Blocks
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- **The raw events of an antithetic covariance run are the `2 J_cov` probe evaluations** `dirKLProbeQuery`, at the
time `u + log b`. -/
theorem mem_dirApproxV3KLCovEvents_iff (score : ℝ → E → E) (u a : ℝ) (x c : E) (Jc : ℕ) (G : Fin Jc → E)
    (ev : ScoreEvent ι) :
    ev ∈ dirApproxV3KLCovEvents score u a x c Jc G ↔
      ∃ i : Fin (2 * Jc), ev = scoreEvent score
        ⟨u + Real.log (Oracle.queryScale a), dirKLProbeQuery a x c G i⟩ := by
  unfold dirApproxV3KLCovEvents dirApproxV3CovEvents approxProbeEvents
  rw [List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hev⟩
    rw [List.mem_ofFn] at hL
    obtain ⟨i, rfl⟩ := hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · refine ⟨⟨i.val, by have := i.2; omega⟩, ?_⟩
      simp [dirKLProbeQuery, approxProbeEvaluation, dirApproxV3KLPairOf]
    · refine ⟨⟨Jc + i.val, by have := i.2; omega⟩, ?_⟩
      have hnl : ¬ (Jc + i.val < Jc) := by omega
      simp [dirKLProbeQuery, approxProbeEvaluation, dirApproxV3KLPairOf, hnl]
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < Jc
    · refine ⟨_, List.mem_ofFn.2 ⟨⟨i.val, hi⟩, rfl⟩, ?_⟩
      simp [dirKLProbeQuery, approxProbeEvaluation, dirApproxV3KLPairOf, hi]
    · refine ⟨_, List.mem_ofFn.2 ⟨⟨i.val - Jc, by have := i.2; omega⟩, rfl⟩, ?_⟩
      simp [dirKLProbeQuery, approxProbeEvaluation, dirApproxV3KLPairOf, hi]

/-- **The raw events of a grid are the evaluations at the distinct nodes**: nothing at a shared endpoint
`i ≠ 0 ∧ j = 0`. -/
theorem mem_dirApproxV3GridEvents_iff {J n : ℕ} (s : ℝ) (cache : E) (a : ℝ) (node : Fin J → Fin n → ℝ)
    (pt : Fin J → Fin n → E) (score : ℝ → E → E) (g : Fin J → Fin n → E) (ev : ScoreEvent ι) :
    ev ∈ dirApproxV3GridEvents s cache a node pt score g ↔
      ∃ (i : Fin J) (j : Fin n), ¬ (i.val ≠ 0 ∧ j.val = 0) ∧
        ev = scoreEvent score (approxProbeEvaluation (node i j) a (pt i j)
          (Real.exp (node i j - s) • cache) (g i j)) := by
  unfold dirApproxV3GridEvents
  simp only [List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨L, ⟨i, rfl⟩, hL⟩
    rw [List.mem_flatten] at hL
    obtain ⟨L', hL', hev⟩ := hL
    rw [List.mem_ofFn] at hL'
    obtain ⟨j, rfl⟩ := hL'
    unfold dirApproxV3GridSlotEvents at hev
    by_cases hs : i.val ≠ 0 ∧ j.val = 0
    · simp [hs] at hev
    · simp only [hs, ite_false, List.mem_singleton] at hev
      exact ⟨i, j, hs, hev⟩
  · rintro ⟨i, j, hs, rfl⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [List.mem_flatten]
    refine ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, ?_⟩
    simp [dirApproxV3GridSlotEvents, hs]

end Blocks


/-! ### A1: the executed prefix -/

section Prefix
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The evaluation of the cache address is `(s, z)`. -/
theorem dirKLEvaluation_cache (i : Fin (dirApproxV3KLEvalCount P .cache))
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    dirKLEvaluation P hJ hNv s h score ⟨.cache, i⟩ q = dirApproxV3CacheEvaluation s q.1 := by
  simp [dirKLEvaluation, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery,
    dirApproxV3CacheEvaluation]

/-- The evaluation of a starting probe: time `s + log b`, query point `x^est_{i,±}` centred at the cache. -/
theorem dirKLEvaluation_startCov (i : Fin (dirApproxV3KLEvalCount P .startCov)) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    dirKLEvaluation P hJ hNv s h score ⟨.startCov, i⟩ q =
      ⟨s + Real.log (Oracle.queryScale P.a),
        dirKLProbeQuery P.a q.1 (Oracle.normalizedField score s q.1) (q.2 .startCov) i⟩ := by
  simp [dirKLEvaluation, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery,
    dirApproxV3Cache]

/-- The evaluation of a probe at the Euler point `l + 1`. -/
theorem dirKLEvaluation_eulerCov (l : Fin (P.J + 1)) (i : Fin (dirApproxV3KLEvalCount P (.eulerCov l)))
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    dirKLEvaluation P hJ hNv s h score ⟨.eulerCov l, i⟩ q =
      ⟨dirApproxV3KLTime P s h l.succ + Real.log (Oracle.queryScale P.a),
        dirKLProbeQuery P.a (dirApproxV3KLPoint P h q.1 (Oracle.normalizedField score s q.1) l.succ)
          (dirApproxV3KLCenter P h (Oracle.normalizedField score s q.1) l.succ) (q.2 (.eulerCov l)) i⟩ := by
  simp [dirKLEvaluation, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery,
    dirApproxV3Cache]

/-- The second moment test at the Euler point `l + 1` accepts as the decision at the Euler slot `l` does (for `l` not last). -/
theorem dirKL_eulerAccept_potential_iff (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι) (l : Fin (P.J + 1))
    (hl : l ≠ Fin.last P.J) :
    dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s z)
        (dirApproxV3KLEulerPotentialRecord P s h z (Oracle.normalizedField score s z) sd score l) = true ↔
      dirApproxV3KLDecision P hJ s h score z sd (.eulerCov l) = true := by
  simp only [dirApproxV3KLDecision, hl, ite_false, Bool.and_true]
  rfl

/-- The events of the block of Euler tests: those of the points reached before the first rejection. -/
theorem mem_dirApproxV3KLEulerBlockEvents_iff (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
    (ev : ScoreEvent ι) :
    ev ∈ dirApproxV3KLEulerBlockEvents P s h z (Oracle.normalizedField score s z) sd score ↔
      ∃ l : Fin (P.J + 1), (∀ l' : Fin (P.J + 1), l' < l →
          dirApproxV3KLDecision P hJ s h score z sd (.eulerCov l') = true) ∧
        ev ∈ dirApproxV3KLEulerEvents P s h z (Oracle.normalizedField score s z) sd score l.succ := by
  unfold dirApproxV3KLEulerBlockEvents
  rw [dirKL_mem_take_flatten_ofFn_iff]
  refine exists_congr fun l => ?_
  have hlen := dirKL_lt_length_untilRejectValues_iff (dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s z))
    (P.J + 1) (dirApproxV3KLEulerPotentialRecord P s h z (Oracle.normalizedField score s z) sd score)
    l.val l.2
  unfold dirApproxV3KLEulerBlockPotential
  rw [hlen]
  refine and_congr_left fun _ => ?_
  refine forall_congr' fun l' => forall_congr' fun hl' => ?_
  have hne : l' ≠ Fin.last P.J := by
    intro hh
    subst hh
    exact absurd hl' (not_lt.2 (Fin.le_last l))
  exact dirKL_eulerAccept_potential_iff P hJ s h score z sd l' hne

/-- **A1: the executed events of the prefix are the evaluations of the reached prefix addresses.** -/
theorem mem_dirApproxV3KLPrefixEvents_iff (z : EuclideanSpace ℝ ι) (f : DirApproxV3KLFlat P ι)
    (ev : ScoreEvent ι) :
    ev ∈ dirApproxV3KLPrefixEvents P s h z (dirApproxV3KLToSeeds f) score ↔
      ∃ e : DirApproxV3KLEval P, DirKLPrefixSlot P e.1 ∧
        (z, f) ∈ dirApproxV3KLReach P hJ s h score e.1 ∧
        ev = scoreEvent score (dirKLEvaluation P hJ hNv s h score e (z, f)) := by
  have hd0 : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ↔
      approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z) P.Jcov
        (dirApproxV3KLDirs (dirApproxV3KLToSeeds f) 0)).run.statistic P.κmom P.L = true := Iff.rfl
  have hD0 : dirApproxV3KLDirs (dirApproxV3KLToSeeds f) 0 = f .startCov :=
    funext (dirApproxV3KL_toSeeds_gauss_zero P f)
  have hDl : ∀ l : Fin (P.J + 1), dirApproxV3KLDirs (dirApproxV3KLToSeeds f) l.succ = f (.eulerCov l) :=
    fun l => funext (dirApproxV3KL_toSeeds_gauss_succ P f l)
  have e1 : ∀ i : Fin (dirApproxV3KLEvalCount P .startCov),
      dirKLEvaluation P hJ hNv s h score ⟨.startCov, i⟩ (z, f) =
        ⟨s + Real.log (Oracle.queryScale P.a), dirKLProbeQuery P.a z (Oracle.normalizedField score s z)
          (dirApproxV3KLDirs (dirApproxV3KLToSeeds f) 0) i⟩ := fun i => by
    rw [hD0]
    exact dirKLEvaluation_startCov P hJ hNv s h score i (z, f)
  have e2 : ∀ (l : Fin (P.J + 1)) (i : Fin (dirApproxV3KLEvalCount P (.eulerCov l))),
      dirKLEvaluation P hJ hNv s h score ⟨.eulerCov l, i⟩ (z, f) =
        ⟨dirApproxV3KLTime P s h l.succ + Real.log (Oracle.queryScale P.a),
          dirKLProbeQuery P.a (dirApproxV3KLPoint P h z (Oracle.normalizedField score s z) l.succ)
            (dirApproxV3KLCenter P h (Oracle.normalizedField score s z) l.succ)
            (dirApproxV3KLDirs (dirApproxV3KLToSeeds f) l.succ) i⟩ := fun l i => by
    rw [hDl]
    exact dirKLEvaluation_eulerCov P hJ hNv s h score l i (z, f)
  unfold dirApproxV3KLPrefixEvents
  simp only [List.mem_cons, List.mem_append]
  constructor
  · rintro (hc | hcov | hblk)
    · refine ⟨⟨.cache, ⟨0, by simp [dirApproxV3KLEvalCount]⟩⟩, trivial, dirKL_reach_cache _, ?_⟩
      rw [hc, dirKLEvaluation_cache]
    · obtain ⟨i, hi⟩ := (mem_dirApproxV3KLCovEvents_iff _ _ _ _ _ _ _ _).1 hcov
      refine ⟨⟨.startCov, i⟩, trivial, dirKL_reach_startCov _, ?_⟩
      exact hi.trans (congrArg (scoreEvent score) (e1 i).symm)
    · by_cases hacc : approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z)
          P.Jcov (dirApproxV3KLDirs (dirApproxV3KLToSeeds f) 0)).run.statistic P.κmom P.L = true
      · simp only [hacc, ite_true] at hblk
        obtain ⟨l, hl, hev⟩ := (mem_dirApproxV3KLEulerBlockEvents_iff P hJ s h score z _ ev).1 hblk
        obtain ⟨i, hi⟩ := (mem_dirApproxV3KLCovEvents_iff _ _ _ _ _ _ _ _).1 hev
        refine ⟨⟨.eulerCov l, i⟩, trivial,
          (dirKL_reach_eulerCov_iff _ l).2 ⟨hd0.2 hacc, fun l' hl' => hl l' hl'⟩, ?_⟩
        exact hi.trans (congrArg (scoreEvent score) (e2 l i).symm)
      · simp [hacc] at hblk
  · rintro ⟨⟨σ, i⟩, hσ, hr, hev⟩
    cases σ with
    | cache =>
      left
      rw [hev, dirKLEvaluation_cache]
    | startCov =>
      right; left
      refine (mem_dirApproxV3KLCovEvents_iff _ _ _ _ _ _ _ _).2 ⟨i, ?_⟩
      exact hev.trans (congrArg (scoreEvent score) (e1 i))
    | eulerCov l =>
      right; right
      obtain ⟨h0, h1⟩ := (dirKL_reach_eulerCov_iff _ l).1 hr
      simp only [hd0.1 h0, ite_true]
      refine (mem_dirApproxV3KLEulerBlockEvents_iff P hJ s h score z _ ev).2 ⟨l, h1, ?_⟩
      refine (mem_dirApproxV3KLCovEvents_iff _ _ _ _ _ _ _ _).2 ⟨i, ?_⟩
      exact hev.trans (congrArg (scoreEvent score) (e2 l i))
    | node _ _ _ => exact hσ.elim
    | auxCov _ _ => exact hσ.elim
    | validation _ _ => exact hσ.elim

end Prefix

/-! ### The number of events of the prefix -/

open Classical in
theorem dirKL_card_filter_fin_lt (n m : ℕ) :
    (Finset.univ.filter fun l : Fin n => l.val < m).card = min m n := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if i < m then 1 else 0) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : n < m
    · simp [h]; omega
    · simp [h]; omega

section PrefixLength
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

open Classical in
/-- **The number of events of the prefix is the number of reached prefix addresses**: the cache, the `2 J_cov` starting
probes, and `2 J_cov` probes at each Euler point reached before the first rejection. -/
theorem length_dirApproxV3KLPrefixEvents (ha : 0 < P.a) (z : EuclideanSpace ℝ ι) (f : DirApproxV3KLFlat P ι) :
    (dirApproxV3KLPrefixEvents P s h z (dirApproxV3KLToSeeds f) score).length =
      1 + 2 * P.Jcov + (Finset.univ.filter fun l : Fin (P.J + 1) =>
        (z, f) ∈ dirApproxV3KLReach P hJ s h score (.eulerCov l)).card * (2 * P.Jcov) := by
  have hd0 : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ↔
      approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z) P.Jcov
        (dirApproxV3KLDirs (dirApproxV3KLToSeeds f) 0)).run.statistic P.κmom P.L = true := Iff.rfl
  have hc := dirApproxV3KLCovEvents_length score s P.a ha z (Oracle.normalizedField score s z) P.Jcov
    (dirApproxV3KLDirs (dirApproxV3KLToSeeds f) 0)
  unfold dirApproxV3KLPrefixEvents
  simp only [List.length_cons, List.length_append, hc]
  by_cases hacc : approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z)
      P.Jcov (dirApproxV3KLDirs (dirApproxV3KLToSeeds f) 0)).run.statistic P.κmom P.L = true
  · simp only [hacc, ite_true]
    rw [dirApproxV3KLEulerBlockEvents_length P s h z _ (dirApproxV3KLToSeeds f) score ha]
    have hlen := (dirApproxV3KLEulerBlockPotential_length P s h z (Oracle.normalizedField score s z)
      (dirApproxV3KLToSeeds f) score ha).1
    have hset : (Finset.univ.filter fun l : Fin (P.J + 1) =>
        (z, f) ∈ dirApproxV3KLReach P hJ s h score (.eulerCov l)) =
        Finset.univ.filter fun l : Fin (P.J + 1) => l.val <
          (dirApproxV3KLEulerBlockPotential P s h z (Oracle.normalizedField score s z)
            (dirApproxV3KLToSeeds f) score).2.length := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hl := dirKL_lt_length_untilRejectValues_iff (dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s z))
        (P.J + 1) (dirApproxV3KLEulerPotentialRecord P s h z (Oracle.normalizedField score s z)
          (dirApproxV3KLToSeeds f) score) l.val l.2
      unfold dirApproxV3KLEulerBlockPotential
      rw [hl, dirKL_reach_eulerCov_iff]
      refine ⟨fun ⟨_, h1⟩ l' hl' => ?_, fun h1 => ⟨hd0.2 hacc, fun l' hl' => ?_⟩⟩
      · have hne : l' ≠ Fin.last P.J := by
          intro hh
          subst hh
          exact absurd hl' (not_lt.2 (Fin.le_last l))
        exact (dirKL_eulerAccept_potential_iff P hJ s h score z _ l' hne).2 (h1 l' (Fin.lt_def.2 hl'))
      · have hne : l' ≠ Fin.last P.J := by
          intro hh
          subst hh
          exact absurd hl' (not_lt.2 (Fin.le_last l))
        exact (dirKL_eulerAccept_potential_iff P hJ s h score z _ l' hne).1 (h1 l' (Fin.lt_def.1 hl'))
    rw [hset, dirKL_card_filter_fin_lt]
    rw [min_eq_left hlen]
    ring
  · have hset : (Finset.univ.filter fun l : Fin (P.J + 1) =>
        (z, f) ∈ dirApproxV3KLReach P hJ s h score (.eulerCov l)) = ∅ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hr
      exact hacc (hd0.1 ((dirKL_reach_eulerCov_iff _ l).1 hr).1)
    rw [hset]
    simp only [hacc, Bool.false_eq_true, ite_false, Finset.card_empty, zero_mul, List.length_nil, add_zero]
    ring

end PrefixLength

end SqrtDiffusion.Algorithm.DirectApprox
