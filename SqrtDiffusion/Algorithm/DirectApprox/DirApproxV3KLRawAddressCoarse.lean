import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLRawAddressPrefix
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompSched

/-! # Literal predictor exception, slice A2: the executed trace of the coarse step and the reached addresses

The executed raw events of the coarse step (cache, reached tests, nodes, auxiliary tests and residual validation, no
corrector) are exactly the evaluations of the reached addresses `DirApproxV3KLEval P`:

* `mem_dirApproxV3KLCoarseEvents_iff` (generic `P`) and `mem_dirKLLitTrace_iff` (the schedule `S`): an event is in the
  executed trace iff it is the evaluation of an address whose slot is reached (both directions);
* `dirKLLitRawFail`, `dirKLLitRawFail_eq_iUnion`: the literal raw failure, as an existential over the trace and as the union
  over the reached addresses of the score error at the query point of the address;
* `length_trace_eq_card_reached`: the number of events is the number of reached addresses (multiplicity, shared panel
  endpoints without address, repeated query values at separate addresses);
* regressions: early rejection (`not_reached_of_rejected`, `mem_dirKLLitTrace_le_of_rejected`, `length_trace_le_of_rejected`,
  `not_mem_trace_of_rejected`), the cache (`cache_mem_dirKLLitTrace`), validation (`length_trace_eq_allowance_of_accepted`),
  shared endpoints (`dirKL_no_address_of_shared_node`), repeated values (`two_le_length_trace_of_zero_direction`), an empty
  probe array (`dirKL_no_probe_address_of_Jcov_zero`).
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Parameters
universe u

/-! ### The order of the loop and validation slots -/

section Order
variable {P : DirApproxParams}

theorem dirKL_slot_lt_node_iff (τ : DirApproxV3KLSlot P) (k : Fin P.K) (i j : Fin P.J) :
    τ < .node k i j ↔ τ = .cache ∨ τ = .startCov ∨ (∃ l : Fin (P.J + 1), τ = .eulerCov l) ∨
      (∃ (k' : Fin P.K) (p : Posterior.HullIndex P.J), k'.val < k.val ∧ τ = .auxCov k' p) ∨
      (∃ (k' : Fin P.K) (i' j' : Fin P.J), (k'.val < k.val ∨ (k'.val = k.val ∧
        (finProdFinEquiv (i', j')).val < (finProdFinEquiv (i, j)).val)) ∧ τ = .node k' i' j') := by
  cases τ <;> simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKL_slot_lt_auxCov_iff (τ : DirApproxV3KLSlot P) (k : Fin P.K) (p : Posterior.HullIndex P.J) :
    τ < .auxCov k p ↔ τ = .cache ∨ τ = .startCov ∨ (∃ l : Fin (P.J + 1), τ = .eulerCov l) ∨
      (∃ (k' : Fin P.K) (i' j' : Fin P.J), (k'.val < k.val ∨ k'.val = k.val) ∧ τ = .node k' i' j') ∨
      (∃ (k' : Fin P.K) (p' : Posterior.HullIndex P.J), (k'.val < k.val ∨ (k'.val = k.val ∧
        (coarseAuxOrdinal P.J p').val < (coarseAuxOrdinal P.J p).val)) ∧ τ = .auxCov k' p') := by
  cases τ <;> simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKL_slot_lt_validation_iff (τ : DirApproxV3KLSlot P) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    τ < .validation i j ↔ τ = .cache ∨ τ = .startCov ∨ (∃ l : Fin (P.J + 1), τ = .eulerCov l) ∨
      (∃ (k' : Fin P.K) (i' j' : Fin P.J), τ = .node k' i' j') ∨
      (∃ (k' : Fin P.K) (p' : Posterior.HullIndex P.J), τ = .auxCov k' p') ∨
      (∃ (i' : Fin P.J) (j' : Fin (P.Nval + 1)), (finProdFinEquiv (i', j')).val <
        (finProdFinEquiv (i, j)).val ∧ τ = .validation i' j') := by
  cases τ <;> simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

end Order

/-! ### The reach of the loop and validation slots -/

section Reach
variable {ι : Type u} [Fintype ι]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- **The reach of a node slot of round `k`**: the prefix is ready and every auxiliary test of the earlier rounds accepted. -/
theorem dirKL_reach_node_iff (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) (k : Fin P.K) (i j : Fin P.J) :
    q ∈ dirApproxV3KLReach P hJ s h score (.node k i j) ↔
      q ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
        (∀ l : Fin (P.J + 1), q ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l)) ∧
        ∀ k' : Fin P.K, k'.val < k.val → ∀ p,
          q ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k' p) := by
  constructor
  · intro hr
    exact ⟨hr _ ((dirKL_slot_lt_node_iff _ _ _ _).2 (Or.inr (Or.inl rfl))),
      fun l => hr _ ((dirKL_slot_lt_node_iff _ _ _ _).2 (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))),
      fun k' hk' p => hr _ ((dirKL_slot_lt_node_iff _ _ _ _).2
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨k', p, hk', rfl⟩)))))⟩
  · rintro ⟨h0, h1, h2⟩ τ hτ
    rcases (dirKL_slot_lt_node_iff _ _ _ _).1 hτ with rfl | rfl | ⟨l, rfl⟩ | ⟨k', p, hk', rfl⟩ |
      ⟨k', i', j', -, rfl⟩
    · rfl
    · exact h0
    · exact h1 l
    · exact h2 k' hk' p
    · rfl

/-- **The reach of an auxiliary slot `(k, p)`**: the prefix is ready, the earlier rounds passed, and the auxiliary tests
of round `k` before `p` accepted. -/
theorem dirKL_reach_auxCov_iff (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) (k : Fin P.K)
    (p : Posterior.HullIndex P.J) :
    q ∈ dirApproxV3KLReach P hJ s h score (.auxCov k p) ↔
      q ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
        (∀ l : Fin (P.J + 1), q ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l)) ∧
        (∀ k' : Fin P.K, k'.val < k.val → ∀ p',
          q ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k' p')) ∧
        ∀ p', (coarseAuxOrdinal P.J p').val < (coarseAuxOrdinal P.J p).val →
          q ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k p') := by
  constructor
  · intro hr
    exact ⟨hr _ ((dirKL_slot_lt_auxCov_iff _ _ _).2 (Or.inr (Or.inl rfl))),
      fun l => hr _ ((dirKL_slot_lt_auxCov_iff _ _ _).2 (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))),
      fun k' hk' p' => hr _ ((dirKL_slot_lt_auxCov_iff _ _ _).2
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨k', p', Or.inl hk', rfl⟩))))),
      fun p' hp' => hr _ ((dirKL_slot_lt_auxCov_iff _ _ _).2
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, p', Or.inr ⟨rfl, hp'⟩, rfl⟩)))))⟩
  · rintro ⟨h0, h1, h2, h3⟩ τ hτ
    rcases (dirKL_slot_lt_auxCov_iff _ _ _).1 hτ with rfl | rfl | ⟨l, rfl⟩ | ⟨k', i', j', -, rfl⟩ |
      ⟨k', p', hk' | ⟨hk', hp'⟩, rfl⟩
    · rfl
    · exact h0
    · exact h1 l
    · rfl
    · exact h2 k' hk' p'
    · obtain rfl : k' = k := Fin.ext hk'
      exact h3 p' hp'

/-- **The reach of a validation slot**: the prefix is ready and every auxiliary test accepted. -/
theorem dirKL_reach_validation_iff (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) (i : Fin P.J)
    (j : Fin (P.Nval + 1)) :
    q ∈ dirApproxV3KLReach P hJ s h score (.validation i j) ↔
      q ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
        (∀ l : Fin (P.J + 1), q ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l)) ∧
        ∀ k' : Fin P.K, ∀ p, q ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k' p) := by
  constructor
  · intro hr
    exact ⟨hr _ ((dirKL_slot_lt_validation_iff _ _ _).2 (Or.inr (Or.inl rfl))),
      fun l => hr _ ((dirKL_slot_lt_validation_iff _ _ _).2 (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))),
      fun k' p => hr _ ((dirKL_slot_lt_validation_iff _ _ _).2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k', p, rfl⟩))))))⟩
  · rintro ⟨h0, h1, h2⟩ τ hτ
    rcases (dirKL_slot_lt_validation_iff _ _ _).1 hτ with rfl | rfl | ⟨l, rfl⟩ | ⟨k', i', j', rfl⟩ |
      ⟨k', p', rfl⟩ | ⟨i', j', -, rfl⟩
    · rfl
    · exact h0
    · exact h1 l
    · rfl
    · exact h2 k' p'
    · rfl

end Reach

/-! ### The loop: auxiliary blocks and rounds -/

section Loop
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
  (values : CoarseArray P.J ι) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The events of a block of auxiliary tests**: the probes of the points reached before the first rejection. -/
theorem mem_dirApproxV3KLAuxBlockEvents_iff (gc : Posterior.HullIndex P.J → Fin P.Jcov → EuclideanSpace ℝ ι)
    (ev : ScoreEvent ι) :
    ev ∈ dirApproxV3KLAuxBlockEvents P hJ s h z m values score gc ↔
      ∃ p : Posterior.HullIndex P.J,
        (∀ p' : Posterior.HullIndex P.J, (coarseAuxOrdinal P.J p').val < (coarseAuxOrdinal P.J p).val →
          dirApproxV3AuxAccept P h m
            (dirApproxV3KLAuxPotentialRecord P hJ s h z m values score (gc p') p') = true) ∧
        ∃ i : Fin (2 * P.Jcov), ev = scoreEvent score
          ⟨s + 3 * h + Real.log (Oracle.queryScale P.a), dirKLProbeQuery P.a
            (dirApproxAuxQueryPoint P hJ h z m values p) (dirApproxV3LookAheadCenter h m) (gc p) i⟩ := by
  unfold dirApproxV3KLAuxBlockEvents
  rw [dirKL_mem_take_flatten_ofFn_iff]
  have hlen := fun l : Fin (2 * P.J ^ 2) => dirKL_lt_length_untilRejectValues_iff
    (dirApproxV3AuxAccept P h m) (2 * P.J ^ 2)
    (fun l => dirApproxV3KLAuxPotentialRecord P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
      ((coarseAuxOrdinal P.J).symm l)) l.val l.2
  unfold dirApproxV3KLAuxBlockPotential
  constructor
  · rintro ⟨l, hl, hev⟩
    rw [hlen l] at hl
    refine ⟨(coarseAuxOrdinal P.J).symm l, ?_, ?_⟩
    · intro p' hp'
      have := hl (coarseAuxOrdinal P.J p') (by simpa using hp')
      simpa using this
    · exact (mem_dirApproxV3KLCovEvents_iff _ _ _ _ _ _ _ _).1 hev
  · rintro ⟨p, hp, hev⟩
    refine ⟨coarseAuxOrdinal P.J p, ?_, ?_⟩
    · rw [hlen]
      intro l' hl'
      have := hp ((coarseAuxOrdinal P.J).symm l') (by simpa using hl')
      simpa using this
    · have hl : (coarseAuxOrdinal P.J).symm (coarseAuxOrdinal P.J p) = p := by simp
      rw [hl]
      exact (mem_dirApproxV3KLCovEvents_iff _ _ _ _ _ _ _ _).2 hev

end Loop

section Rounds
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
  (sd : DirApproxV3KLSeeds P ι) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The events of round `k`**: the evaluation at a distinct node of the Picard update, or a probe of an auxiliary test
reached in the auxiliary block of the round. -/
def DirKLRoundEvent (k : ℕ) (ev : ScoreEvent ι) : Prop :=
  (∃ i j : Fin P.J, ¬ (i.val ≠ 0 ∧ j.val = 0) ∧ ev = scoreEvent score
    (approxProbeEvaluation (coarseNode hJ s h i j) P.a
      (dirApproxNodePoint hJ s h z (dirApproxV3Cache score s z)
        (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k) i j)
      (Real.exp (coarseNode hJ s h i j - s) • dirApproxV3Cache score s z) (sd.rounds k i j))) ∨
  (∃ p : Posterior.HullIndex P.J,
    (∀ p' : Posterior.HullIndex P.J, (coarseAuxOrdinal P.J p').val < (coarseAuxOrdinal P.J p).val →
      dirApproxV3KLAccAux P hJ s h score z sd k p') ∧
    ∃ i : Fin (2 * P.Jcov), ev = scoreEvent score
      ⟨s + 3 * h + Real.log (Oracle.queryScale P.a), dirKLProbeQuery P.a
        (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k p)
        (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) (sd.auxGauss k p) i⟩)

theorem dirKL_mem_round_events_iff (k : ℕ) (ev : ScoreEvent ι) :
    (ev ∈ dirApproxV3RoundEvents hJ s h z (dirApproxV3Cache score s z) P.a score
        (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k) (sd.rounds k) ∨
      ev ∈ dirApproxV3KLAuxBlockEvents P hJ s h z (dirApproxV3Cache score s z)
        (dirApproxV3VRoundData P hJ s h score z sd.toV3 k) score (sd.auxGauss k)) ↔
    DirKLRoundEvent P hJ s h z sd score k ev := by
  unfold DirKLRoundEvent
  refine or_congr ?_ ?_
  · exact mem_dirApproxV3GridEvents_iff _ _ _ _ _ _ _ _
  · rw [mem_dirApproxV3KLAuxBlockEvents_iff]
    exact exists_congr fun p => and_congr_left fun _ => Iff.rfl

end Rounds

section LoopEvents
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
  (sd : DirApproxV3KLSeeds P ι) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The events of the loop** started at round `k₀` with the stored curve of the unconditional chain: the events of the
rounds `k₀ ≤ k < k₀ + n`, each reached iff every auxiliary test of the earlier rounds of the loop accepted. -/
theorem mem_dirApproxV3KLLoopEvents_iff (n k₀ : ℕ) (ev : ScoreEvent ι) :
    ev ∈ dirApproxV3KLLoopEvents P hJ s h z (dirApproxV3Cache score s z) sd score n k₀
        (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀) ↔
      ∃ k : ℕ, k₀ ≤ k ∧ k < k₀ + n ∧
        (∀ k' : ℕ, k₀ ≤ k' → k' < k → ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k' p) ∧
        DirKLRoundEvent P hJ s h z sd score k ev := by
  induction n generalizing k₀ with
  | zero =>
    simp only [dirApproxV3KLLoopEvents, List.not_mem_nil, false_iff, not_exists]
    intro k hk
    omega
  | succ n ih =>
    have hnext : dirApproxV3VStoredBefore P hJ s h score z sd.toV3 (k₀ + 1) =
        some (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) := rfl
    have ih' := ih (k₀ + 1)
    rw [hnext] at ih'
    have hflag := dirApproxV3KL_auxBlock_flag_iff P hJ s h score z sd k₀
    have hround := dirKL_mem_round_events_iff P hJ s h z sd score k₀ ev
    have hd : dirApproxV3RoundData hJ s h z (dirApproxV3Cache score s z) P.a score
        (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀) (sd.rounds k₀) =
        dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀ := rfl
    simp only [dirApproxV3KLLoopEvents, List.mem_append, hd]
    by_cases hb : (dirApproxV3KLAuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
        (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) score (sd.auxGauss k₀)).1 = true
    · simp only [hb, ite_true]
      rw [← or_assoc, hround, ih']
      constructor
      · rintro (hr | ⟨k, hk1, hk2, hacc, hr⟩)
        · exact ⟨k₀, le_rfl, by omega, fun k' h1 h2 p => absurd h2 (by omega), hr⟩
        · refine ⟨k, by omega, by omega, fun k' h1 h2 p => ?_, hr⟩
          rcases Nat.eq_or_lt_of_le h1 with h1' | h1'
          · subst h1'
            exact hflag.1 hb p
          · exact hacc k' h1' h2 p
      · rintro ⟨k, hk1, hk2, hacc, hr⟩
        rcases Nat.eq_or_lt_of_le hk1 with hk1' | hk1'
        · subst hk1'
          exact Or.inl hr
        · exact Or.inr ⟨k, hk1', by omega, fun k' h1 h2 p => hacc k' (by omega) h2 p, hr⟩
    · have hb' : (dirApproxV3KLAuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
          (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) score (sd.auxGauss k₀)).1 = false := by
        simpa using hb
      simp only [hb', Bool.false_eq_true, ite_false, List.not_mem_nil, or_false]
      rw [hround]
      constructor
      · intro hr
        exact ⟨k₀, le_rfl, by omega, fun k' h1 h2 p => absurd h2 (by omega), hr⟩
      · rintro ⟨k, hk1, hk2, hacc, hr⟩
        rcases Nat.eq_or_lt_of_le hk1 with hk1' | hk1'
        · subst hk1'
          exact hr
        · exact absurd (hflag.2 fun p => hacc k₀ le_rfl hk1' p) hb

end LoopEvents

/-! ### The number of events of the loop -/

section LoopLength
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
  (sd : DirApproxV3KLSeeds P ι) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

open Classical in
/-- The number of auxiliary points of round `k` reached before the first rejection. -/
def dirKLBlockLen (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Posterior.HullIndex P.J =>
    ∀ p' : Posterior.HullIndex P.J, (coarseAuxOrdinal P.J p').val < (coarseAuxOrdinal P.J p).val →
      dirApproxV3KLAccAux P hJ s h score z sd k p').card

theorem length_dirApproxV3KLAuxBlockEvents (ha : 0 < P.a) (k : ℕ) :
    (dirApproxV3KLAuxBlockEvents P hJ s h z (dirApproxV3Cache score s z)
      (dirApproxV3VRoundData P hJ s h score z sd.toV3 k) score (sd.auxGauss k)).length =
      dirKLBlockLen P hJ s h z sd score k * (2 * P.Jcov) := by
  classical
  have hr := run_replies score (dirApproxV3KLAuxBlockProgram P hJ s h z (dirApproxV3Cache score s z)
    (dirApproxV3VRoundData P hJ s h score z sd.toV3 k) (sd.auxGauss k))
  rw [run_dirApproxV3KLAuxBlockProgram P hJ s h z _ _ score ha] at hr
  have hcount := (dirApproxV3KLAuxBlockProgram_replies_count P hJ s h z (dirApproxV3Cache score s z)
    (dirApproxV3VRoundData P hJ s h score z sd.toV3 k) (sd.auxGauss k) hr).1
  dsimp only at hcount
  rw [hcount]
  congr 1
  have hlen := (dirApproxV3KLAuxBlockPotential_length P hJ s h z score (dirApproxV3Cache score s z)
    (dirApproxV3VRoundData P hJ s h score z sd.toV3 k) ha (sd.auxGauss k)).1
  unfold dirKLBlockLen
  rw [Finset.card_equiv (coarseAuxOrdinal P.J)
    (s := Finset.univ.filter fun p : Posterior.HullIndex P.J =>
      ∀ p' : Posterior.HullIndex P.J, (coarseAuxOrdinal P.J p').val < (coarseAuxOrdinal P.J p).val →
        dirApproxV3KLAccAux P hJ s h score z sd k p')
    (t := Finset.univ.filter fun l : Fin (2 * P.J ^ 2) => l.val <
      (dirApproxV3KLAuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
        (dirApproxV3VRoundData P hJ s h score z sd.toV3 k) score (sd.auxGauss k)).2.length) ?_]
  · rw [dirKL_card_filter_fin_lt, min_eq_left hlen]
  · intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hl := dirKL_lt_length_untilRejectValues_iff (dirApproxV3AuxAccept P h (dirApproxV3Cache score s z))
      (2 * P.J ^ 2) (fun l => dirApproxV3KLAuxPotentialRecord P hJ s h z (dirApproxV3Cache score s z)
        (dirApproxV3VRoundData P hJ s h score z sd.toV3 k) score (sd.auxGauss k ((coarseAuxOrdinal P.J).symm l))
        ((coarseAuxOrdinal P.J).symm l)) (coarseAuxOrdinal P.J p).val (coarseAuxOrdinal P.J p).2
    unfold dirApproxV3KLAuxBlockPotential
    rw [hl]
    constructor
    · intro hp l' hl'
      exact hp ((coarseAuxOrdinal P.J).symm l') (by simpa using hl')
    · intro hp p' hp'
      have := hp (coarseAuxOrdinal P.J p') hp'
      simp only [Equiv.symm_apply_apply] at this
      exact this

open Classical in
/-- **The number of events of the loop**: round `m` contributes its `J (J - 1) + 1` node evaluations and `2 J_cov` probes at
each auxiliary point reached in its block, provided every auxiliary test of the earlier rounds of the loop accepted. -/
theorem length_dirApproxV3KLLoopEvents (ha : 0 < P.a) (n k₀ : ℕ) :
    (dirApproxV3KLLoopEvents P hJ s h z (dirApproxV3Cache score s z) sd score n k₀
        (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀)).length =
      ∑ m ∈ Finset.range n,
        if (∀ k' : ℕ, k₀ ≤ k' → k' < k₀ + m → ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k' p) then
          (P.J * (P.J - 1) + 1) + dirKLBlockLen P hJ s h z sd score (k₀ + m) * (2 * P.Jcov) else 0 := by
  induction n generalizing k₀ with
  | zero => simp [dirApproxV3KLLoopEvents]
  | succ n ih =>
    have hnext : dirApproxV3VStoredBefore P hJ s h score z sd.toV3 (k₀ + 1) =
        some (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) := rfl
    have ih' := ih (k₀ + 1)
    rw [hnext] at ih'
    have hflag := dirApproxV3KL_auxBlock_flag_iff P hJ s h score z sd k₀
    have hd : dirApproxV3RoundData hJ s h z (dirApproxV3Cache score s z) P.a score
        (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀) (sd.rounds k₀) =
        dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀ := rfl
    have hround := dirApproxV3RoundEvents_length hJ s h z (dirApproxV3Cache score s z) P.a score
      (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀) (sd.rounds k₀)
    have hblock := length_dirApproxV3KLAuxBlockEvents P hJ s h z sd score ha k₀
    rw [Finset.sum_range_succ']
    simp only [dirApproxV3KLLoopEvents, List.length_append, hd]
    simp only [dirApproxV3RoundCount] at hround
    rw [hround, hblock]
    by_cases hb : (dirApproxV3KLAuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
        (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) score (sd.auxGauss k₀)).1 = true
    · simp only [hb, ite_true, ih']
      have hall := hflag.1 hb
      have hterm : ∀ m : ℕ, (∀ k' : ℕ, k₀ ≤ k' → k' < k₀ + (m + 1) → ∀ p,
          dirApproxV3KLAccAux P hJ s h score z sd k' p) ↔
          (∀ k' : ℕ, k₀ + 1 ≤ k' → k' < k₀ + 1 + m → ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k' p) := by
        intro m
        constructor
        · intro hh k' h1 h2 p
          exact hh k' (by omega) (by omega) p
        · intro hh k' h1 h2 p
          rcases Nat.eq_or_lt_of_le h1 with h3 | h3
          · subst h3
            exact hall p
          · exact hh k' h3 (by omega) p
      have hsum : ∑ m ∈ Finset.range n, (if (∀ k' : ℕ, k₀ ≤ k' → k' < k₀ + (m + 1) → ∀ p,
          dirApproxV3KLAccAux P hJ s h score z sd k' p) then
          (P.J * (P.J - 1) + 1) + dirKLBlockLen P hJ s h z sd score (k₀ + (m + 1)) * (2 * P.Jcov) else 0) =
          ∑ m ∈ Finset.range n, (if (∀ k' : ℕ, k₀ + 1 ≤ k' → k' < k₀ + 1 + m → ∀ p,
          dirApproxV3KLAccAux P hJ s h score z sd k' p) then
          (P.J * (P.J - 1) + 1) + dirKLBlockLen P hJ s h z sd score (k₀ + 1 + m) * (2 * P.Jcov) else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have e : k₀ + (m + 1) = k₀ + 1 + m := by omega
        simp only [hterm m]
        rw [e]
      rw [hsum]
      have htriv' : ∀ k' : ℕ, k₀ ≤ k' → k' < k₀ → ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k' p :=
        fun k' h1 h2 p => absurd h2 (by omega)
      simp only [Nat.add_zero, eq_true htriv', ↓reduceIte]
      ring
    · have hb' : (dirApproxV3KLAuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
          (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) score (sd.auxGauss k₀)).1 = false := by
        simpa using hb
      have hnall : ¬ ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k₀ p := fun hh => hb (hflag.2 hh)
      have hsum : ∑ m ∈ Finset.range n, (if (∀ k' : ℕ, k₀ ≤ k' → k' < k₀ + (m + 1) → ∀ p,
          dirApproxV3KLAccAux P hJ s h score z sd k' p) then
          (P.J * (P.J - 1) + 1) + dirKLBlockLen P hJ s h z sd score (k₀ + (m + 1)) * (2 * P.Jcov) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hh
        · exact absurd (fun p => hh k₀ le_rfl (by omega) p) hnall
        · rfl
      rw [hsum]
      have htriv' : ∀ k' : ℕ, k₀ ≤ k' → k' < k₀ → ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k' p :=
        fun k' h1 h2 p => absurd h2 (by omega)
      simp only [eq_true htriv', ↓reduceIte, hb', Bool.false_eq_true, List.length_nil, zero_add, add_zero]

end LoopLength

/-! ### The loop: addresses of the nodes and the auxiliary points -/

section LoopAddress
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The slots of the Picard loop: the nodes and the auxiliary points. -/
def DirKLLoopSlot : DirApproxV3KLSlot P → Prop
  | .node _ _ _ => True
  | .auxCov _ _ => True
  | _ => False

/-- The slots of the residual validation. -/
def DirKLValidationSlot : DirApproxV3KLSlot P → Prop
  | .validation _ _ => True
  | _ => False

theorem dirKL_evalCount_validation_of_not_shared {i : Fin P.J} {j : Fin (P.Nval + 1)}
    (hs : ¬ (i.val ≠ 0 ∧ j.val = 0)) : dirApproxV3KLEvalCount P (.validation i j) = 1 := by
  unfold dirApproxV3KLEvalCount
  simp only [hs, ite_false]

theorem dirKL_evalCount_node_of_not_shared {kk : Fin P.K} {i j : Fin P.J}
    (hs : ¬ (i.val ≠ 0 ∧ j.val = 0)) : dirApproxV3KLEvalCount P (.node kk i j) = 1 := by
  unfold dirApproxV3KLEvalCount
  simp only [hs, ite_false]

theorem dirKLEvaluation_node (kk : Fin P.K) (i j : Fin P.J)
    (idx : Fin (dirApproxV3KLEvalCount P (.node kk i j))) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    dirKLEvaluation P hJ hNv s h score ⟨.node kk i j, idx⟩ q =
      approxProbeEvaluation (coarseNode hJ s h i j) P.a
        (dirApproxNodePoint hJ s h q.1 (dirApproxV3Cache score s q.1)
          (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk.val) i j)
        (Real.exp (coarseNode hJ s h i j - s) • dirApproxV3Cache score s q.1) (q.2 (.node kk i j)) := by
  simp [dirKLEvaluation, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery,
    approxProbeEvaluation, dirKLNodeNominal, dirKLNodeAnchor]

theorem dirKLEvaluation_auxCov (kk : Fin P.K) (p : Posterior.HullIndex P.J)
    (idx : Fin (dirApproxV3KLEvalCount P (.auxCov kk p))) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    dirKLEvaluation P hJ hNv s h score ⟨.auxCov kk p, idx⟩ q =
      ⟨s + 3 * h + Real.log (Oracle.queryScale P.a), dirKLProbeQuery P.a
        (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk.val p)
        (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) (q.2 (.auxCov kk p)) idx⟩ := by
  simp [dirKLEvaluation, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery]

theorem dirKLEvaluation_auxCov' (kk : Fin P.K) (p : Posterior.HullIndex P.J) (i : Fin (2 * P.Jcov))
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    dirKLEvaluation P hJ hNv s h score ⟨.auxCov kk p, i⟩ q =
      ⟨s + 3 * h + Real.log (Oracle.queryScale P.a), dirKLProbeQuery P.a
        (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk.val p)
        (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) (q.2 (.auxCov kk p)) i⟩ :=
  dirKLEvaluation_auxCov P hJ hNv s h score kk p i q

theorem dirKLEvaluation_validation (i : Fin P.J) (j : Fin (P.Nval + 1))
    (idx : Fin (dirApproxV3KLEvalCount P (.validation i j))) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    dirKLEvaluation P hJ hNv s h score ⟨.validation i j, idx⟩ q =
      approxProbeEvaluation (dirApproxValNode hNv s h i j) P.a
        (dirApproxValPoint hJ hNv s h q.1 (dirApproxV3Cache score s q.1)
          (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K) i j)
        (Real.exp (dirApproxValNode hNv s h i j - s) • dirApproxV3Cache score s q.1)
        (q.2 (.validation i j)) := by
  simp [dirKLEvaluation, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery,
    approxProbeEvaluation, dirKLValNominal, dirKLValAnchor]

end LoopAddress

section LoopBridge
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The loop events of a ready prefix are the evaluations of the reached node and auxiliary addresses.** -/
theorem mem_dirApproxV3KLLoopEvents_addr_iff (z : EuclideanSpace ℝ ι) (f : DirApproxV3KLFlat P ι)
    (hrdy : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l))
    (ev : ScoreEvent ι) :
    ev ∈ dirApproxV3KLLoopEvents P hJ s h z (dirApproxV3Cache score s z) (dirApproxV3KLToSeeds f) score
        P.K 0 none ↔
      ∃ e : DirApproxV3KLEval P, DirKLLoopSlot P e.1 ∧
        (z, f) ∈ dirApproxV3KLReach P hJ s h score e.1 ∧
        ev = scoreEvent score (dirKLEvaluation P hJ hNv s h score e (z, f)) := by
  have key : ev ∈ dirApproxV3KLLoopEvents P hJ s h z (dirApproxV3Cache score s z) (dirApproxV3KLToSeeds f)
      score P.K 0 none ↔ _ := mem_dirApproxV3KLLoopEvents_iff P hJ s h z (dirApproxV3KLToSeeds f) score P.K 0 ev
  rw [key]
  constructor
  · rintro ⟨k, -, hk, hacc, hev⟩
    have hk' : k < P.K := by omega
    rcases hev with ⟨i, j, hs, hev⟩ | ⟨p, hp, i, hev⟩
    · refine ⟨⟨.node ⟨k, hk'⟩ i j, ⟨0, by simp [dirApproxV3KLEvalCount, hs]⟩⟩, trivial,
        (dirKL_reach_node_iff _ ⟨k, hk'⟩ i j).2 ⟨hrdy.1, hrdy.2, fun k' hk'' p => hacc k'.val (Nat.zero_le _) hk'' p⟩, ?_⟩
      rw [hev, dirKLEvaluation_node]
      simp [dirApproxV3KLToSeeds, hk']
    · refine ⟨⟨.auxCov ⟨k, hk'⟩ p, i⟩, trivial,
        (dirKL_reach_auxCov_iff _ ⟨k, hk'⟩ p).2 ⟨hrdy.1, hrdy.2,
          fun k' hk'' p' => hacc k'.val (Nat.zero_le _) hk'' p', fun p' hp' => hp p' hp'⟩, ?_⟩
      rw [hev, dirKLEvaluation_auxCov']
      simp [dirApproxV3KLToSeeds, hk']
  · rintro ⟨⟨σ, idx⟩, hσ, hr, hev⟩
    cases σ with
    | cache => exact hσ.elim
    | startCov => exact hσ.elim
    | eulerCov l => exact hσ.elim
    | validation i j => exact hσ.elim
    | node kk i j =>
      obtain ⟨-, -, hpre⟩ := (dirKL_reach_node_iff _ kk i j).1 hr
      have hs : ¬ (i.val ≠ 0 ∧ j.val = 0) := by
        intro hs
        have := idx.2
        simp [dirApproxV3KLEvalCount, hs] at this
      refine ⟨kk.val, Nat.zero_le _, by simp,
        fun k' _ hk' p => hpre ⟨k', by omega⟩ hk' p, Or.inl ⟨i, j, hs, ?_⟩⟩
      rw [hev, dirKLEvaluation_node]
      simp [dirApproxV3KLToSeeds, kk.2]
    | auxCov kk p =>
      obtain ⟨-, -, hpre, hp⟩ := (dirKL_reach_auxCov_iff _ kk p).1 hr
      refine ⟨kk.val, Nat.zero_le _, by simp,
        fun k' _ hk' p' => hpre ⟨k', by omega⟩ hk' p', Or.inr ⟨p, fun p' hp' => hp p' hp', idx, ?_⟩⟩
      rw [hev, dirKLEvaluation_auxCov]
      simp [dirApproxV3KLToSeeds, kk.2]

end LoopBridge

section ResidualBridge
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The events of the residual validation after a passed loop are the evaluations of the validation addresses** (all
reached, since every auxiliary test accepted). -/
theorem mem_dirApproxV3ResidualEvents_addr_iff (z : EuclideanSpace ℝ ι) (f : DirApproxV3KLFlat P ι)
    (hrdy : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l))
    (hpass : ∀ (k : Fin P.K) (p : Posterior.HullIndex P.J),
      (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k p))
    (ev : ScoreEvent ι) :
    ev ∈ dirApproxV3ResidualEvents hJ hNv s h z (dirApproxV3Cache score s z)
        (dirApproxV3VStoredBefore P hJ s h score z (dirApproxV3KLToSeeds f).toV3 P.K) P.a score
        (dirApproxV3KLToSeeds f).residual ↔
      ∃ e : DirApproxV3KLEval P, DirKLValidationSlot P e.1 ∧
        (z, f) ∈ dirApproxV3KLReach P hJ s h score e.1 ∧
        ev = scoreEvent score (dirKLEvaluation P hJ hNv s h score e (z, f)) := by
  unfold dirApproxV3ResidualEvents
  rw [mem_dirApproxV3GridEvents_iff]
  constructor
  · rintro ⟨i, j, hs, hev⟩
    refine ⟨⟨.validation i j, ⟨0, by rw [dirKL_evalCount_validation_of_not_shared P hs]; exact Nat.one_pos⟩⟩, trivial,
      (dirKL_reach_validation_iff _ i j).2 ⟨hrdy.1, hrdy.2, hpass⟩, ?_⟩
    rw [hev, dirKLEvaluation_validation]
    rfl
  · rintro ⟨⟨σ, idx⟩, hσ, hr, hev⟩
    cases σ with
    | cache => exact hσ.elim
    | startCov => exact hσ.elim
    | eulerCov l => exact hσ.elim
    | node _ _ _ => exact hσ.elim
    | auxCov _ _ => exact hσ.elim
    | validation i j =>
      have hs : ¬ (i.val ≠ 0 ∧ j.val = 0) := by
        intro hs
        have := idx.2
        simp [dirApproxV3KLEvalCount, hs] at this
      refine ⟨i, j, hs, ?_⟩
      rw [hev, dirKLEvaluation_validation]
      rfl

end ResidualBridge

/-! ### A2: the executed coarse step -/

section Coarse
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **A2: the executed events of the coarse step (cache, reached tests, nodes, auxiliary tests, residual validation) are the
evaluations of the reached addresses.** -/
theorem mem_dirApproxV3KLCoarseEvents_iff (ha : 0 < P.a) (z : EuclideanSpace ℝ ι)
    (f : DirApproxV3KLFlat P ι) (ev : ScoreEvent ι) :
    ev ∈ dirApproxV3KLCoarseEvents P hJ hNv s h z (dirApproxV3KLToSeeds f) score ↔
      ∃ e : DirApproxV3KLEval P, (z, f) ∈ dirApproxV3KLReach P hJ s h score e.1 ∧
        ev = scoreEvent score (dirKLEvaluation P hJ hNv s h score e (z, f)) := by
  have hpre := mem_dirApproxV3KLPrefixEvents_iff P hJ hNv s h score z f ev
  have hready := dirApproxV3KL_prefix_ready_iff P hJ s h score z (dirApproxV3KLToSeeds f) ha
  unfold dirApproxV3KLCoarseEvents
  rw [List.mem_append, hpre]
  have tail_nonready : ¬ ((z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l)) →
      (((∃ e : DirApproxV3KLEval P, DirKLPrefixSlot P e.1 ∧ (z, f) ∈ dirApproxV3KLReach P hJ s h score e.1 ∧
          ev = scoreEvent score (dirKLEvaluation P hJ hNv s h score e (z, f))) ∨ ev ∈ ([] : List (ScoreEvent ι))) ↔
        ∃ e : DirApproxV3KLEval P, (z, f) ∈ dirApproxV3KLReach P hJ s h score e.1 ∧
          ev = scoreEvent score (dirKLEvaluation P hJ hNv s h score e (z, f))) := by
    intro hnr
    simp only [List.not_mem_nil, or_false]
    constructor
    · rintro ⟨e, -, hr, hev⟩
      exact ⟨e, hr, hev⟩
    · rintro ⟨⟨σ, idx⟩, hr, hev⟩
      refine ⟨⟨σ, idx⟩, ?_, hr, hev⟩
      cases σ with
      | cache => trivial
      | startCov => trivial
      | eulerCov _ => trivial
      | node kk i j => exact absurd ⟨((dirKL_reach_node_iff _ kk i j).1 hr).1, ((dirKL_reach_node_iff _ kk i j).1 hr).2.1⟩ hnr
      | auxCov kk p => exact absurd ⟨((dirKL_reach_auxCov_iff _ kk p).1 hr).1, ((dirKL_reach_auxCov_iff _ kk p).1 hr).2.1⟩ hnr
      | validation i j =>
        exact absurd ⟨((dirKL_reach_validation_iff _ i j).1 hr).1, ((dirKL_reach_validation_iff _ i j).1 hr).2.1⟩ hnr
  by_cases hrdy : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l)
  · have hpr := dirApproxV3KL_prefixPotential_ready P hJ s h score z (dirApproxV3KLToSeeds f) ha hrdy.1 hrdy.2
    simp only [hpr]
    have hspec := dirApproxV3KL_loopPotential_spec P hJ s h score z (dirApproxV3KLToSeeds f) P.K 0
    have hloop1 : (dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z)
        (dirApproxV3KLToSeeds f) score P.K 0 none).1 = true ↔
        ∀ (k' : Fin P.K) (p : Posterior.HullIndex P.J),
          (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k' p) := by
      constructor
      · intro hl k' p
        exact hspec.1.1 hl k'.val (Nat.zero_le _) (by omega) p
      · intro hp
        exact hspec.1.2 (fun k _ hk p => hp ⟨k, by omega⟩ p)
    have hloop2 : (dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z)
        (dirApproxV3KLToSeeds f) score P.K 0 none).1 = true →
        (dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z)
          (dirApproxV3KLToSeeds f) score P.K 0 none).2.1 =
          dirApproxV3VStoredBefore P hJ s h score z (dirApproxV3KLToSeeds f).toV3 P.K := by
      intro hl
      have := hspec.2 hl
      rwa [zero_add] at this
    have hloop := mem_dirApproxV3KLLoopEvents_addr_iff P hJ hNv s h score z f hrdy ev
    by_cases hpass : ∀ (k' : Fin P.K) (p : Posterior.HullIndex P.J),
        (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k' p)
    · have hl1 := hloop1.2 hpass
      simp only [hl1, ite_true, List.mem_append]
      rw [hloop2 hl1, hloop, mem_dirApproxV3ResidualEvents_addr_iff P hJ hNv s h score z f hrdy hpass ev]
      constructor
      · rintro (⟨e, -, hr, hev⟩ | ⟨e, -, hr, hev⟩ | ⟨e, -, hr, hev⟩) <;> exact ⟨e, hr, hev⟩
      · rintro ⟨⟨σ, idx⟩, hr, hev⟩
        cases σ with
        | cache => exact Or.inl ⟨⟨_, idx⟩, trivial, hr, hev⟩
        | startCov => exact Or.inl ⟨⟨_, idx⟩, trivial, hr, hev⟩
        | eulerCov _ => exact Or.inl ⟨⟨_, idx⟩, trivial, hr, hev⟩
        | node _ _ _ => exact Or.inr (Or.inl ⟨⟨_, idx⟩, trivial, hr, hev⟩)
        | auxCov _ _ => exact Or.inr (Or.inl ⟨⟨_, idx⟩, trivial, hr, hev⟩)
        | validation _ _ => exact Or.inr (Or.inr ⟨⟨_, idx⟩, trivial, hr, hev⟩)
    · have hl1 : ¬ (dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z)
          (dirApproxV3KLToSeeds f) score P.K 0 none).1 = true := fun hh => hpass (hloop1.1 hh)
      simp only [hl1, Bool.false_eq_true, ite_false, List.append_nil]
      rw [hloop]
      constructor
      · rintro (⟨e, -, hr, hev⟩ | ⟨e, -, hr, hev⟩) <;> exact ⟨e, hr, hev⟩
      · rintro ⟨⟨σ, idx⟩, hr, hev⟩
        cases σ with
        | cache => exact Or.inl ⟨⟨_, idx⟩, trivial, hr, hev⟩
        | startCov => exact Or.inl ⟨⟨_, idx⟩, trivial, hr, hev⟩
        | eulerCov _ => exact Or.inl ⟨⟨_, idx⟩, trivial, hr, hev⟩
        | node _ _ _ => exact Or.inr ⟨⟨_, idx⟩, trivial, hr, hev⟩
        | auxCov _ _ => exact Or.inr ⟨⟨_, idx⟩, trivial, hr, hev⟩
        | validation i j => exact absurd (((dirKL_reach_validation_iff _ i j).1 hr).2.2) hpass
  · cases hpr : dirApproxV3KLPrefixPotential P s h z (dirApproxV3KLToSeeds f) score with
    | ready cache c0 cs => exact absurd (hready.1 (by rw [hpr]; rfl)) hrdy
    | startRejected cache c0 => exact tail_nonready hrdy
    | eulerRejected cache c0 cs => exact tail_nonready hrdy
    | klRejected cache c0 cs => exact tail_nonready hrdy

end Coarse

/-! ### The number of reached addresses -/

section CardSums
variable {ι : Type u} [Fintype ι]
variable {P : DirApproxParams}

theorem dirKL_sum_slot (g : DirApproxV3KLSlot P → ℕ) :
    ∑ σ, g σ = g .cache + g .startCov + ∑ l : Fin (P.J + 1), g (.eulerCov l) +
      ∑ k : Fin P.K, ∑ i : Fin P.J, ∑ j : Fin P.J, g (.node k i j) +
      ∑ k : Fin P.K, ∑ p : Posterior.HullIndex P.J, g (.auxCov k p) +
      ∑ i : Fin P.J, ∑ j : Fin (P.Nval + 1), g (.validation i j) := by
  rw [← (dirApproxV3KLSlotEquiv P).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [dirApproxV3KLSlotEquiv, add_assoc]

open Classical in
theorem dirKL_card_reached_eq_sum (R : DirApproxV3KLSlot P → Prop) :
    (Finset.univ.filter fun e : DirApproxV3KLEval P => R e.1).card =
      ∑ σ, if R σ then dirApproxV3KLEvalCount P σ else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : R σ <;> simp [hσ]

theorem dirKL_sum_node_count (hJ : 1 ≤ P.J) :
    ∑ i : Fin P.J, ∑ j : Fin P.J, (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1 : ℕ) =
      P.J * (P.J - 1) + 1 := by
  obtain ⟨J', hJ'⟩ : ∃ J', P.J = J' + 1 := ⟨P.J - 1, by omega⟩
  rw [hJ']
  simpa using sum_sharedEndpoint_ite J' J'

theorem dirKL_sum_validation_count (hJ : 1 ≤ P.J) :
    ∑ i : Fin P.J, ∑ j : Fin (P.Nval + 1), (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1 : ℕ) =
      P.J * P.Nval + 1 := by
  obtain ⟨J', hJ'⟩ : ∃ J', P.J = J' + 1 := ⟨P.J - 1, by omega⟩
  rw [hJ']
  simpa using sum_sharedEndpoint_ite J' P.Nval

end CardSums

section ReachedSums
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) (f : DirApproxV3KLFlat P ι)

theorem dirKL_reach_node_iff_acc
    (hrdy : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l))
    (k : Fin P.K) (i j : Fin P.J) :
    (z, f) ∈ dirApproxV3KLReach P hJ s h score (.node k i j) ↔
      ∀ k' : ℕ, k' < k.val → ∀ p, dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p := by
  rw [dirKL_reach_node_iff]
  constructor
  · rintro ⟨-, -, h2⟩ k' hk' p
    exact h2 ⟨k', by omega⟩ hk' p
  · intro h2
    exact ⟨hrdy.1, hrdy.2, fun k' hk' p => h2 k'.val hk' p⟩

theorem dirKL_reach_auxCov_iff_acc
    (hrdy : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l))
    (k : Fin P.K) (p : Posterior.HullIndex P.J) :
    (z, f) ∈ dirApproxV3KLReach P hJ s h score (.auxCov k p) ↔
      (∀ k' : ℕ, k' < k.val → ∀ p', dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p') ∧
      ∀ p' : Posterior.HullIndex P.J, (coarseAuxOrdinal P.J p').val < (coarseAuxOrdinal P.J p).val →
        dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k.val p' := by
  rw [dirKL_reach_auxCov_iff]
  constructor
  · rintro ⟨-, -, h2, h3⟩
    exact ⟨fun k' hk' p' => h2 ⟨k', by omega⟩ hk' p', h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨hrdy.1, hrdy.2, fun k' hk' p' => h2 k'.val hk' p', h3⟩

open Classical in
/-- The node addresses reached: a full round of `J (J - 1) + 1` addresses for each round whose predecessors passed. -/
theorem dirKL_sum_node_reached (hJ1 : 1 ≤ P.J)
    (hrdy : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l)) :
    ∑ k : Fin P.K, ∑ i : Fin P.J, ∑ j : Fin P.J,
        (if (z, f) ∈ dirApproxV3KLReach P hJ s h score (.node k i j) then
          dirApproxV3KLEvalCount P (.node k i j) else 0) =
      ∑ k : Fin P.K, if (∀ k' : ℕ, k' < k.val → ∀ p,
          dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p) then
        P.J * (P.J - 1) + 1 else 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ∀ k' : ℕ, k' < k.val → ∀ p, dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p
  · have : ∀ i j : Fin P.J, (z, f) ∈ dirApproxV3KLReach P hJ s h score (.node k i j) :=
      fun i j => (dirKL_reach_node_iff_acc P hJ s h score z f hrdy k i j).2 hk
    simp only [this, eq_true hk, ↓reduceIte]
    exact dirKL_sum_node_count hJ1
  · have : ∀ i j : Fin P.J, (z, f) ∉ dirApproxV3KLReach P hJ s h score (.node k i j) :=
      fun i j hh => hk ((dirKL_reach_node_iff_acc P hJ s h score z f hrdy k i j).1 hh)
    simp only [this, eq_false hk, ↓reduceIte, Finset.sum_const_zero]


open Classical in
theorem dirKL_sum_ite_const_eq_card {α : Type*} [Fintype α] (A : α → Prop) (c : ℕ) :
    ∑ a : α, (if A a then c else 0) = (Finset.univ.filter A).card * c := by
  rw [Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

open Classical in
theorem dirKL_sum_auxCov_reached
    (hrdy : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l)) :
    ∑ k : Fin P.K, ∑ p : Posterior.HullIndex P.J,
        (if (z, f) ∈ dirApproxV3KLReach P hJ s h score (.auxCov k p) then
          dirApproxV3KLEvalCount P (.auxCov k p) else 0) =
      ∑ k : Fin P.K, if (∀ k' : ℕ, k' < k.val → ∀ p,
          dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p) then
        dirKLBlockLen P hJ s h z (dirApproxV3KLToSeeds f) score k.val * (2 * P.Jcov) else 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ∀ k' : ℕ, k' < k.val → ∀ p, dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p
  · simp only [eq_true hk, ↓reduceIte]
    have : ∀ p : Posterior.HullIndex P.J, ((z, f) ∈ dirApproxV3KLReach P hJ s h score (.auxCov k p) ↔
        ∀ p' : Posterior.HullIndex P.J, (coarseAuxOrdinal P.J p').val < (coarseAuxOrdinal P.J p).val →
          dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k.val p') := fun p => by
      rw [dirKL_reach_auxCov_iff_acc P hJ s h score z f hrdy]
      exact ⟨fun hh => hh.2, fun hh => ⟨hk, hh⟩⟩
    simp only [this]
    convert dirKL_sum_ite_const_eq_card (α := Posterior.HullIndex P.J)
      (fun p => ∀ p' : Posterior.HullIndex P.J,
        (coarseAuxOrdinal P.J p').val < (coarseAuxOrdinal P.J p).val →
          dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k.val p') (2 * P.Jcov)
    all_goals first | rfl | (unfold dirKLBlockLen; congr)
  · have : ∀ p : Posterior.HullIndex P.J, (z, f) ∉ dirApproxV3KLReach P hJ s h score (.auxCov k p) :=
      fun p hh => hk ((dirKL_reach_auxCov_iff_acc P hJ s h score z f hrdy k p).1 hh).1
    simp only [this, eq_false hk, ↓reduceIte, Finset.sum_const_zero]

open Classical in
theorem dirKL_sum_validation_reached (hJ1 : 1 ≤ P.J)
    (hrdy : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l)) :
    ∑ i : Fin P.J, ∑ j : Fin (P.Nval + 1),
        (if (z, f) ∈ dirApproxV3KLReach P hJ s h score (.validation i j) then
          dirApproxV3KLEvalCount P (.validation i j) else 0) =
      if (∀ (k : Fin P.K) (p : Posterior.HullIndex P.J),
          (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k p)) then P.J * P.Nval + 1 else 0 := by
  by_cases hp : ∀ (k : Fin P.K) (p : Posterior.HullIndex P.J),
      (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k p)
  · have : ∀ (i : Fin P.J) (j : Fin (P.Nval + 1)),
        (z, f) ∈ dirApproxV3KLReach P hJ s h score (.validation i j) :=
      fun i j => (dirKL_reach_validation_iff _ i j).2 ⟨hrdy.1, hrdy.2, hp⟩
    simp only [this, eq_true hp, ↓reduceIte]
    exact dirKL_sum_validation_count hJ1
  · have : ∀ (i : Fin P.J) (j : Fin (P.Nval + 1)),
        (z, f) ∉ dirApproxV3KLReach P hJ s h score (.validation i j) :=
      fun i j hh => hp ((dirKL_reach_validation_iff _ i j).1 hh).2.2
    simp only [this, eq_false hp, ↓reduceIte, Finset.sum_const_zero]

theorem dirKL_loopPotential_flag_iff_pass :
    (dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z)
        (dirApproxV3KLToSeeds f) score P.K 0 none).1 = true ↔
      ∀ (k' : Fin P.K) (p : Posterior.HullIndex P.J),
        (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.auxCov k' p) := by
  have hspec := dirApproxV3KL_loopPotential_spec P hJ s h score z (dirApproxV3KLToSeeds f) P.K 0
  constructor
  · intro hl k' p
    exact hspec.1.1 hl k'.val (Nat.zero_le _) (by omega) p
  · intro hp
    exact hspec.1.2 (fun k _ hk p => hp ⟨k, by omega⟩ p)

open Classical in
/-- **A3: the number of events of the trace is the number of reached addresses** (with multiplicity: repeated query values
and the shared endpoints are accounted for by the count of the addresses). -/
theorem length_dirApproxV3KLCoarseEvents_eq_card (hJ1 : 1 ≤ P.J) (ha : 0 < P.a) :
    (dirApproxV3KLCoarseEvents P hJ hNv s h z (dirApproxV3KLToSeeds f) score).length =
      (Finset.univ.filter fun e : DirApproxV3KLEval P =>
        (z, f) ∈ dirApproxV3KLReach P hJ s h score e.1).card := by
  have hcard : (Finset.univ.filter fun e : DirApproxV3KLEval P =>
        (z, f) ∈ dirApproxV3KLReach P hJ s h score e.1).card =
      ∑ σ : DirApproxV3KLSlot P, if (z, f) ∈ dirApproxV3KLReach P hJ s h score σ then
        dirApproxV3KLEvalCount P σ else 0 :=
    dirKL_card_reached_eq_sum (fun σ => (z, f) ∈ dirApproxV3KLReach P hJ s h score σ)
  rw [hcard, dirKL_sum_slot]
  have hc : (if (z, f) ∈ dirApproxV3KLReach P hJ s h score .cache then
      dirApproxV3KLEvalCount P .cache else 0) = 1 := by
    simp [dirKL_reach_cache, dirApproxV3KLEvalCount]
  have hs : (if (z, f) ∈ dirApproxV3KLReach P hJ s h score .startCov then
      dirApproxV3KLEvalCount P .startCov else 0) = 2 * P.Jcov := by
    simp [dirKL_reach_startCov, dirApproxV3KLEvalCount]
  have he := dirKL_sum_ite_const_eq_card (α := Fin (P.J + 1))
    (fun l => (z, f) ∈ dirApproxV3KLReach P hJ s h score (.eulerCov l)) (2 * P.Jcov)
  have hpre := length_dirApproxV3KLPrefixEvents P hJ s h score ha z f
  have hready := dirApproxV3KL_prefix_ready_iff P hJ s h score z (dirApproxV3KLToSeeds f) ha
  unfold dirApproxV3KLCoarseEvents
  rw [List.length_append, hpre]
  have he' : ∑ l : Fin (P.J + 1), (if (z, f) ∈ dirApproxV3KLReach P hJ s h score (.eulerCov l) then
      dirApproxV3KLEvalCount P (.eulerCov l) else 0) =
      (Finset.univ.filter fun l : Fin (P.J + 1) =>
        (z, f) ∈ dirApproxV3KLReach P hJ s h score (.eulerCov l)).card * (2 * P.Jcov) := he
  rw [hc, hs, he']
  by_cases hrdy : (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov ∧
      ∀ l : Fin (P.J + 1), (z, f) ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l)
  · have hpr := dirApproxV3KL_prefixPotential_ready P hJ s h score z (dirApproxV3KLToSeeds f) ha hrdy.1 hrdy.2
    simp only [hpr]
    rw [dirKL_sum_node_reached P hJ s h score z f hJ1 hrdy, dirKL_sum_auxCov_reached P hJ s h score z f hrdy,
      dirKL_sum_validation_reached P hJ s h score z f hJ1 hrdy]
    have hloopLen : (dirApproxV3KLLoopEvents P hJ s h z (dirApproxV3Cache score s z) (dirApproxV3KLToSeeds f)
        score P.K 0 none).length =
        ∑ m ∈ Finset.range P.K, if (∀ k' : ℕ, k' < m → ∀ p,
            dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p) then
          (P.J * (P.J - 1) + 1) + dirKLBlockLen P hJ s h z (dirApproxV3KLToSeeds f) score m * (2 * P.Jcov)
        else 0 := by
      have := length_dirApproxV3KLLoopEvents P hJ s h z (dirApproxV3KLToSeeds f) score ha P.K 0
      have e0 : dirApproxV3VStoredBefore P hJ s h score z (dirApproxV3KLToSeeds f).toV3 0 = none := rfl
      rw [e0] at this
      simpa only [Nat.zero_le, zero_add, true_implies] using this
    have hsumNA : (∑ k : Fin P.K, if (∀ k' : ℕ, k' < k.val → ∀ p,
          dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p) then P.J * (P.J - 1) + 1 else 0) +
        (∑ k : Fin P.K, if (∀ k' : ℕ, k' < k.val → ∀ p,
          dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p) then
          dirKLBlockLen P hJ s h z (dirApproxV3KLToSeeds f) score k.val * (2 * P.Jcov) else 0) =
        ∑ m ∈ Finset.range P.K, if (∀ k' : ℕ, k' < m → ∀ p,
            dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p) then
          (P.J * (P.J - 1) + 1) + dirKLBlockLen P hJ s h z (dirApproxV3KLToSeeds f) score m * (2 * P.Jcov)
        else 0 := by
      rw [← Finset.sum_add_distrib]
      rw [← Fin.sum_univ_eq_sum_range (fun m => if (∀ k' : ℕ, k' < m → ∀ p,
            dirApproxV3KLAccAux P hJ s h score z (dirApproxV3KLToSeeds f) k' p) then
          (P.J * (P.J - 1) + 1) + dirKLBlockLen P hJ s h z (dirApproxV3KLToSeeds f) score m * (2 * P.Jcov)
        else 0) P.K]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    have hflag := dirKL_loopPotential_flag_iff_pass P hJ s h score z f
    rw [List.length_append, hloopLen]
    by_cases hl : (dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z) (dirApproxV3KLToSeeds f)
        score P.K 0 none).1 = true
    · simp only [hl, ite_true, eq_true (hflag.1 hl)]
      rw [dirApproxV3ResidualEvents_length hJ hNv s h z _ _ P.a score (by omega)]
      omega
    · simp only [hl, Bool.false_eq_true, ite_false, List.length_nil, add_zero, eq_false (fun hh => hl (hflag.2 hh))]
      omega
  · have hN : ∑ k : Fin P.K, ∑ i : Fin P.J, ∑ j : Fin P.J,
        (if (z, f) ∈ dirApproxV3KLReach P hJ s h score (.node k i j) then
          dirApproxV3KLEvalCount P (.node k i j) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        split_ifs with hr
        · exact absurd ⟨((dirKL_reach_node_iff _ k i j).1 hr).1, ((dirKL_reach_node_iff _ k i j).1 hr).2.1⟩ hrdy
        · rfl
    have hA : ∑ k : Fin P.K, ∑ p : Posterior.HullIndex P.J,
        (if (z, f) ∈ dirApproxV3KLReach P hJ s h score (.auxCov k p) then
          dirApproxV3KLEvalCount P (.auxCov k p) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun p _ => by
        split_ifs with hr
        · exact absurd ⟨((dirKL_reach_auxCov_iff _ k p).1 hr).1, ((dirKL_reach_auxCov_iff _ k p).1 hr).2.1⟩ hrdy
        · rfl
    have hV : ∑ i : Fin P.J, ∑ j : Fin (P.Nval + 1),
        (if (z, f) ∈ dirApproxV3KLReach P hJ s h score (.validation i j) then
          dirApproxV3KLEvalCount P (.validation i j) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        split_ifs with hr
        · exact absurd ⟨((dirKL_reach_validation_iff _ i j).1 hr).1, ((dirKL_reach_validation_iff _ i j).1 hr).2.1⟩ hrdy
        · rfl
    rw [hN, hA, hV]
    cases hpr : dirApproxV3KLPrefixPotential P s h z (dirApproxV3KLToSeeds f) score with
    | ready cache c0 cs => exact absurd (hready.1 (by rw [hpr]; rfl)) hrdy
    | startRejected cache c0 => simp
    | eulerRejected cache c0 cs => simp
    | klRejected cache c0 cs => simp

end ReachedSums

/-! ### Regressions: shared endpoints, repeated values, an empty array -/

section Regressions
variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **Shared panel endpoints are not evaluated again**: the node `(i ≠ 0, j = 0)` of a Picard round has no address (it reuses
the evaluation at the last node of the previous panel), and neither has the validation node. -/
theorem dirApproxV3KLEvalCount_node_shared (kk : Fin P.K) {i j : Fin P.J} (hs : i.val ≠ 0 ∧ j.val = 0) :
    dirApproxV3KLEvalCount P (.node kk i j) = 0 := by
  unfold dirApproxV3KLEvalCount
  simp only [ne_eq, hs.1, hs.2, not_false_eq_true, and_self, ite_true]

theorem dirApproxV3KLEvalCount_validation_shared {i : Fin P.J} {j : Fin (P.Nval + 1)}
    (hs : i.val ≠ 0 ∧ j.val = 0) : dirApproxV3KLEvalCount P (.validation i j) = 0 := by
  unfold dirApproxV3KLEvalCount
  simp only [ne_eq, hs.1, hs.2, not_false_eq_true, and_self, ite_true]

theorem dirKL_no_address_of_shared_node (kk : Fin P.K) {i j : Fin P.J} (hs : i.val ≠ 0 ∧ j.val = 0) :
    ¬ ∃ e : DirApproxV3KLEval P, e.1 = .node kk i j := by
  rintro ⟨⟨σ, idx⟩, hσ⟩
  subst hσ
  have h0 := dirApproxV3KLEvalCount_node_shared P kk hs
  have := idx.2
  omega

theorem dirKL_no_address_of_shared_validation {i : Fin P.J} {j : Fin (P.Nval + 1)} (hs : i.val ≠ 0 ∧ j.val = 0) :
    ¬ ∃ e : DirApproxV3KLEval P, e.1 = .validation i j := by
  rintro ⟨⟨σ, idx⟩, hσ⟩
  subst hσ
  have h0 := dirApproxV3KLEvalCount_validation_shared P hs
  have := idx.2
  omega

variable {P}

/-- **Repeated identical query values have separate addresses**: if a starting direction vanishes, the probes `x^est_{0,+}`
and `x^est_{0,-}` have the same time and the same query point, yet they are two distinct reached addresses. -/
theorem dirKL_exists_distinct_addresses_same_evaluation (hc : 0 < P.Jcov)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) (h0 : q.2 .startCov ⟨0, hc⟩ = 0) :
    ∃ e₁ e₂ : DirApproxV3KLEval P, e₁ ≠ e₂ ∧
      q ∈ dirApproxV3KLReach P hJ s h score e₁.1 ∧ q ∈ dirApproxV3KLReach P hJ s h score e₂.1 ∧
      dirKLEvaluation P hJ hNv s h score e₁ q = dirKLEvaluation P hJ hNv s h score e₂ q := by
  refine ⟨⟨.startCov, ⟨0, by simp [dirApproxV3KLEvalCount]; omega⟩⟩,
    ⟨.startCov, ⟨P.Jcov, by simp [dirApproxV3KLEvalCount]; omega⟩⟩, ?_, dirKL_reach_startCov q, dirKL_reach_startCov q, ?_⟩
  · intro hh
    have h1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hh).2)
    simp at h1
    omega
  · rw [dirKLEvaluation_startCov, dirKLEvaluation_startCov]
    simp [dirKLProbeQuery, h0]

/-- **An empty probe array has no probe addresses**: for `J_cov = 0` the starting, Euler and auxiliary slots carry no
evaluation, and the cache, the nodes and the validation nodes remain. -/
theorem dirKL_no_probe_address_of_Jcov_zero (hc : P.Jcov = 0) (e : DirApproxV3KLEval P) :
    e.1 ≠ .startCov ∧ (∀ l, e.1 ≠ .eulerCov l) ∧ ∀ k p, e.1 ≠ .auxCov k p := by
  obtain ⟨σ, idx⟩ := e
  have hi := idx.2
  refine ⟨?_, ?_, ?_⟩
  · intro hσ
    subst hσ
    simp [dirApproxV3KLEvalCount, hc] at hi
  · intro l hσ
    subst hσ
    simp [dirApproxV3KLEvalCount, hc] at hi
  · intro k p hσ
    subst hσ
    simp [dirApproxV3KLEvalCount, hc] at hi

/-- **With an empty probe array the trace has no probe event**: every event is the cache, a node or a validation evaluation. -/
theorem mem_dirApproxV3KLCoarseEvents_of_Jcov_zero (ha : 0 < P.a) (hc : P.Jcov = 0) (z : EuclideanSpace ℝ ι)
    (f : DirApproxV3KLFlat P ι) (ev : ScoreEvent ι)
    (hev : ev ∈ dirApproxV3KLCoarseEvents P hJ hNv s h z (dirApproxV3KLToSeeds f) score) :
    ∃ e : DirApproxV3KLEval P, (e.1 = .cache ∨ DirKLLoopSlot P e.1 ∧ ¬ (∃ k p, e.1 = .auxCov k p) ∨
        DirKLValidationSlot P e.1) ∧ (z, f) ∈ dirApproxV3KLReach P hJ s h score e.1 ∧
      ev = scoreEvent score (dirKLEvaluation P hJ hNv s h score e (z, f)) := by
  obtain ⟨e, hr, hev⟩ := (mem_dirApproxV3KLCoarseEvents_iff P hJ hNv s h score ha z f ev).1 hev
  refine ⟨e, ?_, hr, hev⟩
  obtain ⟨h1, h2, h3⟩ := dirKL_no_probe_address_of_Jcov_zero hc e
  obtain ⟨σ, idx⟩ := e
  cases σ with
  | cache => exact Or.inl rfl
  | startCov => exact absurd rfl h1
  | eulerCov l => exact absurd rfl (h2 l)
  | node kk i j => exact Or.inr (Or.inl ⟨trivial, fun ⟨k, p, hh⟩ => by cases hh⟩)
  | auxCov kk p => exact absurd rfl (h3 kk p)
  | validation i j => exact Or.inr (Or.inr trivial)

end Regressions

/-! ### The literal trace of the coarse step with the schedule -/

section Sched
variable {ι : Type u} [Fintype ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

/-- **The executed trace of the coarse predictor and tests step** (the cache, the reached tests, the nodes, the auxiliary
tests and the residual validation; no corrector): the raw events of the interpreted program at the history `q = (z, f)`. -/
def dirKLLitTrace (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) : List (ScoreEvent ι) :=
  (ScoreProgram.run score (dirApproxV3KLCoarseProgram (schedParams S h) (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) s h q.1 (dirApproxV3KLToSeeds q.2))).2

/-- **The prescribed score error threshold** (`eq:prescribed-score-error`): the single uniform bound `c_cov √a_h L_h`. -/
def dirKLLitThreshold : ℝ := S.X.cCov * Real.sqrt (S.prec h) * S.tol h

/-- **The score evaluation of the address `e`** at the history `q`. -/
def dirKLEvalEvaluation (e : DirApproxV3KLEval (schedParams S h))
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) : Oracle.ScoreEvaluation (ι := ι) :=
  dirKLEvaluation (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q

/-- **Raw failure**: some executed event of the returned trace, including the cache, has normalized score error above `θ`.
There is no multiplicity and there is no rerun with the exact score. -/
def dirKLLitRawFail : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  {q | rawScoreTraceFailure prior (fun _ => dirKLLitThreshold S h) (dirKLLitTrace S h score s q)}

variable {S h prior score s}

/-- **A1 and A2: an event is in the executed trace iff it is the evaluation of a reached address.** -/
theorem mem_dirKLLitTrace_iff (ha : 0 < S.prec h) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι)
    (ev : ScoreEvent ι) :
    ev ∈ dirKLLitTrace S h score s q ↔
      ∃ e : DirApproxV3KLEval (schedParams S h),
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score e.1 ∧
        ev = scoreEvent score (dirKLEvalEvaluation S h score s e q) := by
  unfold dirKLLitTrace
  rw [run_dirApproxV3KLCoarseProgram (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
    q.1 (dirApproxV3KLToSeeds q.2) score ha]
  exact mem_dirApproxV3KLCoarseEvents_iff (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
    s h score ha q.1 q.2 ev

/-- **The normalized score error of the event of an address** is the score error `‖m̂_t(x) - m_t(x)‖` at its time `t` and query
point `x` (`Tests.meanHistoryScoreError`): the physical score reply is not the normalized one, and the normalization is
`x + noiseScale t • raw`. -/
theorem scoreEventNormalizedError_scoreEvent (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (q : Oracle.ScoreEvaluation (ι := ι)) :
    scoreEventNormalizedError prior (scoreEvent score q) =
      ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score) q.time q.point‖ := rfl

theorem scoreEventNormalizedError_eval
    (e : DirApproxV3KLEval (schedParams S h)) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :
    scoreEventNormalizedError prior (scoreEvent score (dirKLEvalEvaluation S h score s e q)) =
      ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
        (dirApproxV3KLEvalTime (schedParams S h).a
          (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
        (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ :=
  rfl

/-- **Raw failure as a union over the reached addresses**: some reached address has score error above `θ` at its query
point.  (Equal to `dirKLLitAddrFail S h prior score s (dirKLLitThreshold S h)` by definition.) -/
theorem dirKLLitRawFail_eq_iUnion (ha : 0 < S.prec h) :
    dirKLLitRawFail S h prior score s =
      ⋃ e : DirApproxV3KLEval (schedParams S h),
        dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score e.1 ∩
          {q | dirKLLitThreshold S h <
            ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
              (dirApproxV3KLEvalTime (schedParams S h).a
                (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
              (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
                score e q)‖} := by
  ext q
  simp only [dirKLLitRawFail, rawScoreTraceFailure, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨ev, hev, hlt⟩
    obtain ⟨e, hr, rfl⟩ := (mem_dirKLLitTrace_iff ha q ev).1 hev
    exact ⟨e, hr, hlt⟩
  · rintro ⟨e, hr, hlt⟩
    exact ⟨_, (mem_dirKLLitTrace_iff ha q _).2 ⟨e, hr, rfl⟩, hlt⟩

/-- **The cache is always executed**: its event is in the trace, before any rejection. -/
theorem cache_mem_dirKLLitTrace (ha : 0 < S.prec h)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :
    scoreEvent score (dirApproxV3CacheEvaluation s q.1) ∈ dirKLLitTrace S h score s q := by
  refine (mem_dirKLLitTrace_iff ha q _).2 ⟨⟨.cache, ⟨0, by simp [dirApproxV3KLEvalCount]⟩⟩,
    dirKL_reach_cache q, ?_⟩
  exact congrArg (scoreEvent score)
    (dirKLEvaluation_cache (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      ⟨0, by simp [dirApproxV3KLEvalCount]⟩ q).symm

/-- **Early rejection excludes the later addresses**: an address after a rejected test is not reached, and so no event of the
trace comes from it. -/
theorem not_reached_of_rejected {τ : DirApproxV3KLSlot (schedParams S h)}
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hτ : q ∉ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score τ)
    {e : DirApproxV3KLEval (schedParams S h)} (hlt : τ < e.1) :
    q ∉ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score e.1 :=
  fun hr => hτ (hr τ hlt)

/-- **Early rejection**: after a rejected test at `τ`, every event of the trace is the evaluation of an address at or before
`τ`; in particular no address after `τ` contributes. -/
theorem mem_dirKLLitTrace_le_of_rejected (ha : 0 < S.prec h) {τ : DirApproxV3KLSlot (schedParams S h)}
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hτ : q ∉ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score τ)
    {ev : ScoreEvent ι} (hev : ev ∈ dirKLLitTrace S h score s q) :
    ∃ e : DirApproxV3KLEval (schedParams S h), e.1 ≤ τ ∧
      q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score e.1 ∧
      ev = scoreEvent score (dirKLEvalEvaluation S h score s e q) := by
  obtain ⟨e, hr, rfl⟩ := (mem_dirKLLitTrace_iff ha q ev).1 hev
  refine ⟨e, ?_, hr, rfl⟩
  by_contra hlt
  exact not_reached_of_rejected hτ (not_le.1 hlt) hr

/-- **Raw failure after a rejected starting test** involves only the cache and the starting probes. -/
theorem dirKLLitRawFail_of_startRejected (ha : 0 < S.prec h)
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hq : q ∉ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score .startCov) :
    q ∈ dirKLLitRawFail S h prior score s ↔
      dirKLLitThreshold S h < ‖Oracle.normalizedField score s q.1 - Channel.posteriorMean prior s q.1‖ ∨
      ∃ i : Fin (2 * (schedParams S h).Jcov), dirKLLitThreshold S h <
        ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (s + Real.log (Oracle.queryScale (schedParams S h).a))
          (dirKLProbeQuery (schedParams S h).a q.1 (Oracle.normalizedField score s q.1) (q.2 .startCov) i)‖ := by
  have hnot : ∀ (σ : DirApproxV3KLSlot (schedParams S h)),
      σ ≠ .cache → σ ≠ .startCov →
      q ∉ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ := by
    intro σ h1 h2 hr
    exact hq (hr .startCov (by
      cases σ with
      | cache => exact absurd rfl h1
      | startCov => exact absurd rfl h2
      | eulerCov l => exact (dirKL_slot_lt_eulerCov_iff _ _).2 (Or.inr (Or.inl rfl))
      | node kk i j => exact (dirKL_slot_lt_node_iff _ _ _ _).2 (Or.inr (Or.inl rfl))
      | auxCov kk p => exact (dirKL_slot_lt_auxCov_iff _ _ _).2 (Or.inr (Or.inl rfl))
      | validation i j => exact (dirKL_slot_lt_validation_iff _ _ _).2 (Or.inr (Or.inl rfl))))
  have hu := dirKLLitRawFail_eq_iUnion (S := S) (h := h) (prior := prior) (score := score) (s := s) ha
  rw [hu]
  simp only [mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨σ, idx⟩, hr, hlt⟩
    by_cases h1 : σ = .cache
    · subst h1
      left
      simpa [dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery, Tests.meanHistoryScoreError]
        using hlt
    · by_cases h2 : σ = .startCov
      · subst h2
        right
        refine ⟨idx, ?_⟩
        simpa [dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery, dirApproxV3Cache]
          using hlt
      · exact absurd hr (hnot σ h1 h2)
  · rintro (hlt | ⟨i, hlt⟩)
    · refine ⟨⟨.cache, ⟨0, by simp [dirApproxV3KLEvalCount]⟩⟩, dirKL_reach_cache q, ?_⟩
      simpa [dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery, Tests.meanHistoryScoreError]
        using hlt
    · refine ⟨⟨.startCov, i⟩, dirKL_reach_startCov q, ?_⟩
      simpa [dirApproxV3KLEvalTime, dirApproxV3KLSlotTime, dirKLAsmEvalQuery, dirApproxV3Cache]
        using hlt

open Classical in
/-- **The number of events of the trace is the number of reached addresses**, counted with multiplicity: two addresses with
the same time and query point (a vanishing probe direction) are two events, and a shared panel endpoint, which has no
address, is no event. -/
theorem length_trace_eq_card_reached (ha : 0 < S.prec h)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :
    (dirKLLitTrace S h score s q).length =
      (Finset.univ.filter fun e : DirApproxV3KLEval (schedParams S h) =>
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score e.1).card := by
  unfold dirKLLitTrace
  rw [run_dirApproxV3KLCoarseProgram (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
    q.1 (dirApproxV3KLToSeeds q.2) score ha]
  exact length_dirApproxV3KLCoarseEvents_eq_card (schedParams S h) (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) s h score q.1 q.2 (by have := schedParams_two_le_J S h; omega) ha

open Classical in
/-- **After a rejected test at `τ` the trace has at most the events of the addresses up to `τ`.** -/
theorem length_trace_le_of_rejected (ha : 0 < S.prec h) {τ : DirApproxV3KLSlot (schedParams S h)}
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hτ : q ∉ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score τ) :
    (dirKLLitTrace S h score s q).length ≤
      (Finset.univ.filter fun e : DirApproxV3KLEval (schedParams S h) => e.1 ≤ τ).card := by
  rw [length_trace_eq_card_reached ha]
  refine Finset.card_le_card fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  by_contra hlt
  exact not_reached_of_rejected hτ (not_le.1 hlt) he

/-- **Early rejection excludes later queries**: a rejected test at `τ` leaves the events of later addresses out of the trace,
unless an address up to `τ` has the same evaluation (equal values at distinct addresses are distinct events but the same
value). -/
theorem not_mem_trace_of_rejected (ha : 0 < S.prec h) {τ : DirApproxV3KLSlot (schedParams S h)}
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hτ : q ∉ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score τ)
    {e : DirApproxV3KLEval (schedParams S h)} (_hlt : τ < e.1)
    (hdist : ∀ e' : DirApproxV3KLEval (schedParams S h), e'.1 ≤ τ →
      q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score e'.1 →
      scoreEvent score (dirKLEvalEvaluation S h score s e' q) ≠
        scoreEvent score (dirKLEvalEvaluation S h score s e q)) :
    scoreEvent score (dirKLEvalEvaluation S h score s e q) ∉ dirKLLitTrace S h score s q := by
  intro hmem
  obtain ⟨e', he', hr', hev'⟩ := mem_dirKLLitTrace_le_of_rejected ha hτ hmem
  exact hdist e' he' hr' hev'.symm


/-- **A step whose tests all accept has every address executed**: its trace has exactly the allowance
`dirApproxV3KLCoarseAllowance` of events (cache, validation included; no over-count at the shared panel endpoints). -/
theorem length_trace_eq_allowance_of_accepted (ha : 0 < S.prec h)
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hall : ∀ σ : DirApproxV3KLSlot (schedParams S h),
      q ∈ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score σ) :
    (dirKLLitTrace S h score s q).length = dirApproxV3KLCoarseAllowance (schedParams S h) := by
  classical
  rw [length_trace_eq_card_reached ha]
  have hfilt : (Finset.univ.filter fun e : DirApproxV3KLEval (schedParams S h) =>
      q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score e.1) = Finset.univ := by
    refine Finset.filter_true_of_mem fun e _ τ _ => hall τ
  convert (congrArg Finset.card hfilt).trans (Finset.card_univ.trans
    (dirApproxV3KLEval_card (schedParams S h) (by have := schedParams_two_le_J S h; omega))) using 2

/-- **Repeated identical query values**: when a starting direction vanishes, two reached addresses have the same evaluation
and both are executed, so the trace has at least two events. -/
theorem two_le_length_trace_of_zero_direction (ha : 0 < S.prec h) (hc : 0 < (schedParams S h).Jcov)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) (h0 : q.2 .startCov ⟨0, hc⟩ = 0) :
    2 ≤ (dirKLLitTrace S h score s q).length := by
  classical
  obtain ⟨e₁, e₂, hne, hr₁, hr₂, -⟩ := dirKL_exists_distinct_addresses_same_evaluation
    (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score hc q h0
  rw [length_trace_eq_card_reached ha]
  refine (Finset.card_pair hne).symm.le.trans (Finset.card_le_card ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> simp [hr₁, hr₂]


end Sched

end SqrtDiffusion.Algorithm.DirectApprox
