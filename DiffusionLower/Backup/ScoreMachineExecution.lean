import DiffusionLower.Backup.ScoreMachineControl

/-!
# Literal execution of the score machine

The finite oracle iteration below is proved equal to the existing Algorithm
transcript. Within-batch and first-accept comparisons are developed on this
actual iteration, preserving every requested score evaluation.
-/

noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Backup
variable {d K : ℕ}

def scoreMachineAdvance (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (c : ScoreMachineControl d K) : ScoreMachineControl d K :=
  scoreMachineConsume (d := d) S seed c (f (scoreMachineQuery (d := d) S seed c))

def scoreMachineIterate (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) : ℕ → ScoreMachineControl d K → ScoreMachineControl d K
  | 0, c => c
  | n+1, c => scoreMachineAdvance S f seed (scoreMachineIterate S f seed n c)

@[simp] theorem scoreMachineIterate_zero (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (c : ScoreMachineControl d K) :
    scoreMachineIterate S f seed 0 c = c := rfl

theorem scoreMachineIterate_add (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (m n : ℕ) (c : ScoreMachineControl d K) :
    scoreMachineIterate S f seed (m+n) c =
      scoreMachineIterate S f seed n (scoreMachineIterate S f seed m c) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (scoreMachineAdvance S f seed) ih

theorem scoreMachineRun_eq_iterate (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (n : ℕ) :
    scoreMachineRun S f seed n =
      scoreMachineIterate S f seed n (scoreMachineInitial (d := d) S seed) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scoreMachineRun_succ, ih]; rfl

@[simp] theorem scoreMachineIterate_done (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (n : ℕ) (x : Euc d) :
    scoreMachineIterate S f seed n (Sum.inl x) = Sum.inl x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scoreMachineIterate, ih]; rfl

theorem scoreMachineStopped_iff (c : ScoreMachineControl d K) :
    scoreMachineStopped c = true ↔ ∃ x, c = Sum.inl x := by
  rcases c with x | c
  · simp [scoreMachineStopped]
  · simp [scoreMachineStopped]

theorem scoreSamplerAlgorithm_halts_iff (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) :
    (scoreSamplerAlgorithm S).Halts f seed ↔
      ∃ n x, scoreMachineIterate S f seed n (scoreMachineInitial (d := d) S seed) = Sum.inl x := by
  change (∃ n, scoreMachineStopped (scoreMachineRun S f seed n) = true) ↔ _
  simp only [scoreMachineStopped_iff, scoreMachineRun_eq_iterate]

theorem scoreSamplerAlgorithm_queryCount_eq_top_of_no_done (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (seed : ScoreSamplerSeed d K)
    (h : ¬ ∃ n x, scoreMachineIterate S f seed n
      (scoreMachineInitial (d := d) S seed) = Sum.inl x) :
    (scoreSamplerAlgorithm S).queryCount f seed = ⊤ :=
  Algorithm.queryCount_eq_top_of_not_halts _
    (fun hh => h ((scoreSamplerAlgorithm_halts_iff S f seed).mp hh))

def scorePendingRow (k : Fin K) (s : ScoreCachedState d) (attempt J : ℕ)
    (i : Fin J) (x : Euc d) (product : ℝ) : ScoreMachineControl d K :=
  Sum.inr (Sum.inr (⟨k,attempt,J,i⟩, (s.1,s.2,x,product)))

def scoreRowFactor (P : ScoreStepParameters) (f : Query d → Euc d)
    (s : ScoreCachedState d) (x : Euc d) (a : ScoreRowSeed d) : ℝ :=
  (P.clipping + oracleRowWeight (d := d) P f ((s,x),a))/(2*P.clipping)

def scoreAttemptPrefixProduct (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d)
    (attempt : ℕ) (x : Euc d) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, scoreRowFactor (d := d) (S.params k) f s x
    ((seed.2 k attempt).2.2.1 j)

@[simp] theorem scoreAttemptPrefixProduct_zero (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d)
    (attempt : ℕ) (x : Euc d) : scoreAttemptPrefixProduct S f seed k s attempt x 0 = 1 := by
  simp [scoreAttemptPrefixProduct]

theorem scoreAttemptPrefixProduct_succ (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d)
    (attempt : ℕ) (x : Euc d) (n : ℕ) :
    scoreAttemptPrefixProduct S f seed k s attempt x (n+1) =
      scoreAttemptPrefixProduct S f seed k s attempt x n *
        scoreRowFactor (d := d) (S.params k) f s x ((seed.2 k attempt).2.2.1 n) := by
  exact Finset.prod_range_succ _ _

theorem scoreMachineAdvance_row (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d)
    (attempt J : ℕ) (i : Fin J) (x : Euc d) (product : ℝ) :
    scoreMachineAdvance S f seed (scorePendingRow k s attempt J i x product) =
      let product' := product * scoreRowFactor (d := d) (S.params k) f s x
        ((seed.2 k attempt).2.2.1 i.val)
      if hi : i.val+1 < J then scorePendingRow k s attempt J ⟨i.val+1,hi⟩ x product'
      else if clampCoin (seed.2 k attempt).2.2.2 ≤ product' then scoreMachineFinish (d := d) S k x
      else scoreMachineBegin (d := d) S seed k s.1 s.2 (attempt+1) := rfl

/-- Every strict batch prefix has made exactly its indicated number of row evaluations. -/
theorem scoreMachineIterate_row_prefix (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d)
    (attempt J : ℕ) (hJ : 0 < J) (x : Euc d) (n : ℕ) (hn : n < J) :
    scoreMachineIterate S f seed n (scorePendingRow k s attempt J ⟨0,hJ⟩ x 1) =
      scorePendingRow k s attempt J ⟨n,hn⟩ x
        (scoreAttemptPrefixProduct S f seed k s attempt x n) := by
  induction n with
  | zero => simp only [scoreMachineIterate_zero, scoreAttemptPrefixProduct_zero]
  | succ n ih =>
    have hn' : n < J := by omega
    rw [scoreMachineIterate, ih hn', scoreMachineAdvance_row]
    simp only [dite_eq_left hn]
    rw [scoreAttemptPrefixProduct_succ]

theorem scoreMachineIterate_batch (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d)
    (attempt J : ℕ) (hJ : 0 < J) (x : Euc d) :
    scoreMachineIterate S f seed J (scorePendingRow k s attempt J ⟨0,hJ⟩ x 1) =
      if clampCoin (seed.2 k attempt).2.2.2 ≤ scoreAttemptPrefixProduct S f seed k s attempt x J
      then scoreMachineFinish (d := d) S k x
      else scoreMachineBegin (d := d) S seed k s.1 s.2 (attempt+1) := by
  let c := scorePendingRow k s attempt J ⟨0,hJ⟩ x 1
  have hadd : J-1+1 = J := by omega
  have hstep : scoreMachineIterate S f seed J c =
      scoreMachineAdvance S f seed (scoreMachineIterate S f seed (J-1) c) := by
    calc
      _ = scoreMachineIterate S f seed (J-1+1) c := by rw [hadd]
      _ = _ := rfl
  rw [hstep, scoreMachineIterate_row_prefix S f seed k s attempt J hJ x (J-1) (by omega),
    scoreMachineAdvance_row]
  simp only [dite_eq_right (by omega : ¬ J-1+1 < J)]
  rw [← scoreAttemptPrefixProduct_succ, hadd]

def scoreAttemptAccepted (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d) (attempt : ℕ) : Prop :=
  safeAttemptTransport (d := d) (S.params k) s (seed.2 k attempt) ∈
    sourceAccepted (d := d) (S.params k) f s

theorem scoreAttemptAccepted_iff (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d) (attempt : ℕ) :
    scoreAttemptAccepted S f seed k s attempt ↔
      clampCoin (seed.2 k attempt).2.2.2 ≤ scoreAttemptPrefixProduct S f seed k s attempt
        (scoreProposal (d := d) (S.params k) s (seed.2 k attempt).1) (seed.2 k attempt).2.1 := by
  unfold scoreAttemptAccepted sourceAccepted PoissonRejection.accepted safeAttemptTransport
  simp only [Set.mem_ofPred_eq]
  change clampCoin (seed.2 k attempt).2.2.2 ≤
    (∏ j : Fin (seed.2 k attempt).2.1, scoreRowFactor (d := d) (S.params k) f s
      (scoreProposal (d := d) (S.params k) s (seed.2 k attempt).1)
      ((seed.2 k attempt).2.2.1 j.val)) ↔ _
  rw [Fin.prod_univ_eq_prod_range (fun j => scoreRowFactor (d := d) (S.params k) f s
    (scoreProposal (d := d) (S.params k) s (seed.2 k attempt).1)
      ((seed.2 k attempt).2.2.1 j)) (seed.2 k attempt).2.1]
  rfl

-- Each full attempt consumes exactly its sampled number of row scores.
open Classical in
theorem scoreMachineIterate_attempt (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d) (attempt : ℕ) :
    scoreMachineIterate S f seed (seed.2 k attempt).2.1
        (scoreMachineBegin (d := d) S seed k s.1 s.2 attempt) =
      if scoreAttemptAccepted S f seed k s attempt then scoreMachineFinish (d := d) S k
        (scoreProposal (d := d) (S.params k) s (seed.2 k attempt).1)
      else scoreMachineBegin (d := d) S seed k s.1 s.2 (attempt+1) := by
  classical
  by_cases hJ : 0 < (seed.2 k attempt).2.1
  · have hb : scoreMachineBegin (d := d) S seed k s.1 s.2 attempt =
        scorePendingRow k s attempt (seed.2 k attempt).2.1 ⟨0,hJ⟩
          (scoreProposal (d := d) (S.params k) s (seed.2 k attempt).1) 1 := by
      simp only [scoreMachineBegin, dite_eq_left hJ, scorePendingRow]
    rw [hb, scoreMachineIterate_batch, scoreAttemptAccepted_iff]
  · have hz : (seed.2 k attempt).2.1 = 0 := by omega
    have ha : scoreAttemptAccepted S f seed k s attempt :=
      zero_count_accepts (S.params k) f s (seed.2 k attempt) hz
    rw [hz, scoreMachineIterate_zero, scoreMachineBegin_zero S seed k s.1 s.2 attempt hz,
      ite_eq_left ha]

def scoreAttemptPrefixCount (seed : ScoreSamplerSeed d K) (k : Fin K) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (seed.2 k j).2.1

theorem scoreMachineIterate_failed_prefix (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d) (n : ℕ)
    (hprev : ∀ j < n, ¬ scoreAttemptAccepted S f seed k s j) :
    scoreMachineIterate S f seed (scoreAttemptPrefixCount seed k n)
        (scoreMachineBegin (d := d) S seed k s.1 s.2 0) =
      scoreMachineBegin (d := d) S seed k s.1 s.2 n := by
  induction n with
  | zero => simp [scoreAttemptPrefixCount]
  | succ n ih =>
    have hp : ∀ j < n, ¬ scoreAttemptAccepted S f seed k s j :=
      fun j hj => hprev j (by omega)
    have hc : scoreAttemptPrefixCount seed k (n+1) =
        scoreAttemptPrefixCount seed k n + (seed.2 k n).2.1 := Finset.sum_range_succ _ _
    rw [hc, scoreMachineIterate_add, ih hp, scoreMachineIterate_attempt,
      ite_eq_right (hprev n (by omega))]

theorem scoreMachineIterate_first_accept (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d) (n : ℕ)
    (hprev : ∀ j < n, ¬ scoreAttemptAccepted S f seed k s j)
    (hhit : scoreAttemptAccepted S f seed k s n) :
    scoreMachineIterate S f seed (scoreAttemptPrefixCount seed k (n+1))
        (scoreMachineBegin (d := d) S seed k s.1 s.2 0) =
      scoreMachineFinish (d := d) S k
        (scoreProposal (d := d) (S.params k) s (seed.2 k n).1) := by
  have hc : scoreAttemptPrefixCount seed k (n+1) =
      scoreAttemptPrefixCount seed k n + (seed.2 k n).2.1 := Finset.sum_range_succ _ _
  rw [hc, scoreMachineIterate_add, scoreMachineIterate_failed_prefix S f seed k s n hprev,
    scoreMachineIterate_attempt, ite_eq_left hhit]

private theorem totalCost_eq_sum_first_hit {Y : Type*} (A : Set Y) (c : Y → ℝ≥0∞)
    (w : ℕ → Y) (n : ℕ) (hprev : ∀ j < n, w j ∉ A) (hhit : w n ∈ A) :
    PoissonRejection.totalCost A c w = ∑ j ∈ Finset.range (n+1), c (w j) := by
  classical
  unfold PoissonRejection.totalCost
  have hzero : ∀ j ∉ Finset.range (n+1),
      (if ∀ i < j, w i ∉ A then c (w j) else 0) = 0 := by
    intro j hj
    have hnj : n < j := by
      have hle : n+1 ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
      omega
    exact ite_eq_right (fun h => h n hnj hhit)
  rw [tsum_eq_sum hzero]
  apply Finset.sum_congr rfl
  intro j hj
  exact ite_eq_left (fun i hi => hprev i (by have := Finset.mem_range.mp hj; omega))

theorem scoreCallEstimatorCount_first_accept (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d) (n : ℕ)
    (hprev : ∀ j < n, ¬ scoreAttemptAccepted S f seed k s j)
    (hhit : scoreAttemptAccepted S f seed k s n) :
    scoreCallEstimatorCount (d := d) (S.params k) f s (seed.2 k) =
      (scoreAttemptPrefixCount seed k (n+1) : ℝ≥0∞) := by
  rw [scoreCallEstimatorCount, totalCost_eq_sum_first_hit
    (sourceAccepted (d := d) (S.params k) f s)
    (fun a : ScoreAttemptSeed d => (a.2.1 : ℝ≥0∞))
    (callTransport (d := d) (S.params k) s (seed.2 k)) n hprev hhit]
  simp only [callTransport, safeAttemptTransport, scoreAttemptPrefixCount, Nat.cast_sum]

theorem scoreCallResult_first_accept (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (s : ScoreCachedState d) (n : ℕ)
    (hprev : ∀ j < n, ¬ scoreAttemptAccepted S f seed k s j)
    (hhit : scoreAttemptAccepted S f seed k s n) :
    scoreCallResult (d := d) (S.params k) f s (seed.2 k) =
      scoreProposal (d := d) (S.params k) s (seed.2 k n).1 := by
  unfold scoreCallResult
  rw [PoissonRejection.firstOutput_on_hit (sourceAccepted (d := d) (S.params k) f s)
    Prod.fst 0 (callTransport (d := d) (S.params k) s (seed.2 k)) n hprev hhit]
  rfl

theorem scoreMachineIterate_call_first_accept (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (xPlus : Euc d) (n : ℕ)
    (hprev : ∀ j < n, ¬ scoreAttemptAccepted S f seed k
      (stepCachedState (d := d) (S.params k) f xPlus) j)
    (hhit : scoreAttemptAccepted S f seed k (stepCachedState (d := d) (S.params k) f xPlus) n) :
    scoreMachineIterate S f seed (1+scoreAttemptPrefixCount seed k (n+1))
        (Sum.inr (Sum.inl (k,xPlus))) =
      scoreMachineFinish (d := d) S k (scoreStepResult (d := d) (S.params k) f (xPlus,seed.2 k)) := by
  rw [scoreMachineIterate_add]
  change scoreMachineIterate S f seed (scoreAttemptPrefixCount seed k (n+1))
    (scoreMachineBegin (d := d) S seed k xPlus (f (cacheQuery (d := d) (S.params k) xPlus)) 0) = _
  have hrows := scoreMachineIterate_first_accept S f seed k
    (stepCachedState (d := d) (S.params k) f xPlus) n hprev hhit
  rw [show scoreStepResult (d := d) (S.params k) f (xPlus,seed.2 k) =
      scoreCallResult (d := d) (S.params k) f
        (stepCachedState (d := d) (S.params k) f xPlus) (seed.2 k) from rfl,
    scoreCallResult_first_accept S f seed k _ n hprev hhit]
  exact hrows

/-- Actual local halting yields finite transcript progress with the literal score count. -/
theorem scoreMachine_call_progress (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (xPlus : Euc d)
    (h : scoreStepHalts (d := d) (S.params k) f (xPlus,seed.2 k)) :
    ∃ N : ℕ, scoreStepCount (d := d) (S.params k) f xPlus (seed.2 k) = (N : ℝ≥0∞) ∧
      scoreMachineIterate S f seed N (Sum.inr (Sum.inl (k,xPlus))) =
        scoreMachineFinish (d := d) S k (scoreStepResult (d := d) (S.params k) f (xPlus,seed.2 k)) := by
  classical
  have h' : ∃ n, scoreAttemptAccepted S f seed k
      (stepCachedState (d := d) (S.params k) f xPlus) n := h
  let n := Nat.find h'
  have hprev : ∀ j < n, ¬ scoreAttemptAccepted S f seed k
      (stepCachedState (d := d) (S.params k) f xPlus) j := fun j hj => Nat.find_min h' hj
  have hhit : scoreAttemptAccepted S f seed k
      (stepCachedState (d := d) (S.params k) f xPlus) n := Nat.find_spec h'
  refine ⟨1+scoreAttemptPrefixCount seed k (n+1), ?_,
    scoreMachineIterate_call_first_accept S f seed k xPlus n hprev hhit⟩
  unfold scoreStepCount
  rw [scoreCallEstimatorCount_first_accept S f seed k _ n hprev hhit]
  norm_cast

private theorem scoreAttemptPrefixCount_interval (seed : ScoreSamplerSeed d K)
    (k : Fin K) (m n : ℕ) (hm : m < scoreAttemptPrefixCount seed k (n+1)) :
    ∃ j ≤ n, scoreAttemptPrefixCount seed k j ≤ m ∧
      m < scoreAttemptPrefixCount seed k (j+1) := by
  have h : ∃ u, m < scoreAttemptPrefixCount seed k u := ⟨n+1,hm⟩
  let u := Nat.find h
  have hu : 0 < u := by
    by_contra hc
    have hz : u = 0 := by omega
    have ht := Nat.find_spec h
    change m < scoreAttemptPrefixCount seed k u at ht
    simp [hz, scoreAttemptPrefixCount] at ht
  have hun : u ≤ n+1 := Nat.find_le hm
  refine ⟨u-1, by omega, ?_, ?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min h (by omega : u-1 < u))
  · have ht := Nat.find_spec h
    change m < scoreAttemptPrefixCount seed k u at ht
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ u)] using ht

/-- Before the end of the first accepted batch, every row query is still active. -/
theorem scoreMachineIterate_attempt_prefix_active (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (seed : ScoreSamplerSeed d K) (k : Fin K)
    (s : ScoreCachedState d) (n : ℕ)
    (hprev : ∀ j < n, ¬ scoreAttemptAccepted S f seed k s j)
    (m : ℕ) (hm : m < scoreAttemptPrefixCount seed k (n+1)) :
    scoreMachineStopped (scoreMachineIterate S f seed m
      (scoreMachineBegin (d := d) S seed k s.1 s.2 0)) = false := by
  obtain ⟨j,hjn,hleft,hright⟩ := scoreAttemptPrefixCount_interval seed k m n hm
  have hp : ∀ a < j, ¬ scoreAttemptAccepted S f seed k s a := fun a ha => hprev a (by omega)
  have hc : scoreAttemptPrefixCount seed k (j+1) =
      scoreAttemptPrefixCount seed k j + (seed.2 k j).2.1 := Finset.sum_range_succ _ _
  have hi : m-scoreAttemptPrefixCount seed k j < (seed.2 k j).2.1 := by omega
  have hJ : 0 < (seed.2 k j).2.1 := by omega
  have hm' : m = scoreAttemptPrefixCount seed k j + (m-scoreAttemptPrefixCount seed k j) := by omega
  rw [hm', scoreMachineIterate_add, scoreMachineIterate_failed_prefix S f seed k s j hp]
  have hb : scoreMachineBegin (d := d) S seed k s.1 s.2 j =
      scorePendingRow k s j (seed.2 k j).2.1 ⟨0,hJ⟩
        (scoreProposal (d := d) (S.params k) s (seed.2 k j).1) 1 := by
    simp only [scoreMachineBegin, dite_eq_left hJ, scorePendingRow]
  rw [hb, scoreMachineIterate_row_prefix S f seed k s j _ hJ _ _ hi]
  rfl

theorem scoreMachineIterate_call_prefix_active (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (seed : ScoreSamplerSeed d K) (k : Fin K) (xPlus : Euc d)
    (n : ℕ) (hprev : ∀ j < n, ¬ scoreAttemptAccepted S f seed k
      (stepCachedState (d := d) (S.params k) f xPlus) j)
    (m : ℕ) (hm : m < 1+scoreAttemptPrefixCount seed k (n+1)) :
    scoreMachineStopped (scoreMachineIterate S f seed m (Sum.inr (Sum.inl (k,xPlus)))) = false := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [show m+1 = 1+m by omega, scoreMachineIterate_add]
    change scoreMachineStopped (scoreMachineIterate S f seed m
      (scoreMachineBegin (d := d) S seed k xPlus (f (cacheQuery (d := d) (S.params k) xPlus)) 0)) = false
    exact scoreMachineIterate_attempt_prefix_active S f seed k
      (stepCachedState (d := d) (S.params k) f xPlus) n hprev m (by omega)

theorem scoreMachine_call_progress_strict (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (xPlus : Euc d)
    (h : scoreStepHalts (d := d) (S.params k) f (xPlus,seed.2 k)) :
    ∃ N : ℕ, scoreStepCount (d := d) (S.params k) f xPlus (seed.2 k) = (N : ℝ≥0∞) ∧
      scoreMachineIterate S f seed N (Sum.inr (Sum.inl (k,xPlus))) =
        scoreMachineFinish (d := d) S k (scoreStepResult (d := d) (S.params k) f (xPlus,seed.2 k)) ∧
      ∀ m < N, scoreMachineStopped (scoreMachineIterate S f seed m (Sum.inr (Sum.inl (k,xPlus)))) = false := by
  classical
  have h' : ∃ n, scoreAttemptAccepted S f seed k
      (stepCachedState (d := d) (S.params k) f xPlus) n := h
  let n := Nat.find h'
  have hprev : ∀ j < n, ¬ scoreAttemptAccepted S f seed k
      (stepCachedState (d := d) (S.params k) f xPlus) j := fun j hj => Nat.find_min h' hj
  have hhit := Nat.find_spec h'
  refine ⟨1+scoreAttemptPrefixCount seed k (n+1), ?_,
    scoreMachineIterate_call_first_accept S f seed k xPlus n hprev hhit,
    scoreMachineIterate_call_prefix_active S f seed k xPlus n hprev⟩
  unfold scoreStepCount
  rw [scoreCallEstimatorCount_first_accept S f seed k _ n hprev hhit]
  norm_cast

theorem scoreMachine_call_nonhalting (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (k : Fin K) (xPlus : Euc d)
    (h : ¬ scoreStepHalts (d := d) (S.params k) f (xPlus,seed.2 k)) (m : ℕ) :
    scoreMachineStopped (scoreMachineIterate S f seed m (Sum.inr (Sum.inl (k,xPlus)))) = false := by
  have hn : ∀ j, ¬ scoreAttemptAccepted S f seed k
      (stepCachedState (d := d) (S.params k) f xPlus) j := fun j hj => h ⟨j,hj⟩
  have hJ : ∀ j, 1 ≤ (seed.2 k j).2.1 := by
    intro j
    by_contra hc
    have hz : (seed.2 k j).2.1 = 0 := by omega
    exact hn j (zero_count_accepts (S.params k) f _ _ hz)
  have hsum : ∀ n, n ≤ scoreAttemptPrefixCount seed k n := by
    intro n
    induction n with
    | zero => simp [scoreAttemptPrefixCount]
    | succ n ih =>
      have he : scoreAttemptPrefixCount seed k (n+1) =
          scoreAttemptPrefixCount seed k n + (seed.2 k n).2.1 := Finset.sum_range_succ _ _
      have hj := hJ n
      omega
  exact scoreMachineIterate_call_prefix_active S f seed k xPlus m
    (fun j _ => hn j) m (by have hh := hsum (m+1); omega)

/-- The control with exactly `j` forward-indexed transitions remaining. -/
def scoreMachineStart (S : ScoreMachineProgram K) (j : ℕ) (hj : j ≤ K) (x : Euc d) :
    ScoreMachineControl d K :=
  if h : j = 0 then Sum.inl (S.outputScale • x)
  else Sum.inr (Sum.inl (⟨j-1, by omega⟩,x))

@[simp] theorem scoreMachineStart_zero (S : ScoreMachineProgram K) (x : Euc d) :
    scoreMachineStart (d := d) S 0 (Nat.zero_le K) x = Sum.inl (S.outputScale • x) := by
  simp [scoreMachineStart]

@[simp] theorem scoreMachineStart_succ (S : ScoreMachineProgram K) (j : ℕ)
    (hj : j+1 ≤ K) (x : Euc d) :
    scoreMachineStart (d := d) S (j+1) hj x = Sum.inr (Sum.inl (⟨j,by omega⟩,x)) := by
  simp [scoreMachineStart]

theorem scoreMachineFinish_eq_start (S : ScoreMachineProgram K) (k : Fin K) (x : Euc d) :
    scoreMachineFinish (d := d) S k x = scoreMachineStart (d := d) S k.val (by omega) x := by
  by_cases h : k.val = 0 <;> simp [scoreMachineFinish, scoreMachineStart, h]

/-- Direct composition is used only to analyze the field-free machine. -/
def scoreDirectResult (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) : (j : ℕ) → j ≤ K → Euc d → Euc d
  | 0, _, x => S.outputScale • x
  | j+1, hj, x => scoreDirectResult S f seed j (by omega)
      (scoreStepResult (d := d) (S.params ⟨j,by omega⟩) f (x,seed.2 ⟨j,by omega⟩))

def scoreDirectCount (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) : (j : ℕ) → j ≤ K → Euc d → ℝ≥0∞
  | 0, _, _ => 0
  | j+1, hj, x => scoreStepCount (d := d) (S.params ⟨j,by omega⟩) f x (seed.2 ⟨j,by omega⟩) +
      scoreDirectCount S f seed j (by omega)
        (scoreStepResult (d := d) (S.params ⟨j,by omega⟩) f (x,seed.2 ⟨j,by omega⟩))

def scoreDirectHalts (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) : (j : ℕ) → j ≤ K → Euc d → Prop
  | 0, _, _ => True
  | j+1, hj, x => scoreStepHalts (d := d) (S.params ⟨j,by omega⟩) f (x,seed.2 ⟨j,by omega⟩) ∧
      scoreDirectHalts S f seed j (by omega)
        (scoreStepResult (d := d) (S.params ⟨j,by omega⟩) f (x,seed.2 ⟨j,by omega⟩))

theorem scoreMachine_direct_progress (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (j : ℕ) (hj : j ≤ K) (x : Euc d)
    (h : scoreDirectHalts S f seed j hj x) :
    ∃ N : ℕ, scoreDirectCount S f seed j hj x = (N : ℝ≥0∞) ∧
      scoreMachineIterate S f seed N (scoreMachineStart (d := d) S j hj x) =
        Sum.inl (scoreDirectResult S f seed j hj x) ∧
      ∀ m < N, scoreMachineStopped (scoreMachineIterate S f seed m
        (scoreMachineStart (d := d) S j hj x)) = false := by
  induction j generalizing x with
  | zero => refine ⟨0,by simp [scoreDirectCount],?_,by simp⟩; simp [scoreDirectResult]
  | succ j ih =>
    rcases h with ⟨hlocal,htail⟩
    obtain ⟨N,hcount,hend,hactive⟩ := scoreMachine_call_progress_strict S f seed ⟨j,by omega⟩ x hlocal
    rw [scoreMachineFinish_eq_start] at hend
    obtain ⟨M,hcount',hend',hactive'⟩ := ih (by omega) _ htail
    refine ⟨N+M,?_,?_,?_⟩
    · change _ + _ = _
      rw [hcount,hcount',Nat.cast_add]
    · rw [scoreMachineStart_succ,scoreMachineIterate_add,hend]
      exact hend'
    · intro m hm
      rw [scoreMachineStart_succ]
      by_cases hmn : m < N
      · exact hactive m hmn
      · have he : m = N + (m-N) := by omega
        rw [he,scoreMachineIterate_add,hend]
        exact hactive' (m-N) (by omega)

theorem scoreMachine_direct_nonhalting (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (j : ℕ) (hj : j ≤ K) (x : Euc d)
    (h : ¬ scoreDirectHalts S f seed j hj x) :
    scoreDirectCount S f seed j hj x = ⊤ ∧ ∀ m : ℕ,
      scoreMachineStopped (scoreMachineIterate S f seed m
        (scoreMachineStart (d := d) S j hj x)) = false := by
  induction j generalizing x with
  | zero => exact (h trivial).elim
  | succ j ih =>
    by_cases hlocal : scoreStepHalts (d := d) (S.params ⟨j,by omega⟩) f (x,seed.2 ⟨j,by omega⟩)
    · have htail : ¬ scoreDirectHalts S f seed j (by omega)
          (scoreStepResult (d := d) (S.params ⟨j,by omega⟩) f (x,seed.2 ⟨j,by omega⟩)) :=
        fun ht => h ⟨hlocal,ht⟩
      obtain ⟨hc,ha⟩ := ih (by omega) _ htail
      refine ⟨by change _ + _ = ⊤; rw [hc,add_top],?_⟩
      obtain ⟨N,_,hend,hactive⟩ := scoreMachine_call_progress_strict S f seed ⟨j,by omega⟩ x hlocal
      rw [scoreMachineFinish_eq_start] at hend
      intro m
      rw [scoreMachineStart_succ]
      by_cases hmn : m < N
      · exact hactive m hmn
      · rw [show m = N+(m-N) by omega,scoreMachineIterate_add,hend]
        exact ha (m-N)
    · refine ⟨?_,?_⟩
      · change _ + _ = ⊤
        rw [scoreStepCount_eq_top_of_not_halts (S.params ⟨j,by omega⟩) f x _ hlocal,top_add]
      · intro m
        rw [scoreMachineStart_succ]
        exact scoreMachine_call_nonhalting S f seed ⟨j,by omega⟩ x hlocal m

theorem scoreMachineInitial_eq_start (S : ScoreMachineProgram K) (seed : ScoreSamplerSeed d K) :
    scoreMachineInitial (d := d) S seed = scoreMachineStart (d := d) S K (le_refl K)
      (Real.sqrt S.initialVariance • seed.1) := by
  by_cases h : K = 0
  · simp [scoreMachineInitial,scoreMachineStart,h]
  · simp [scoreMachineInitial,scoreMachineStart,h,show 0 < K by omega]

theorem scoreSamplerAlgorithm_stopped_eq_iterate (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (seed : ScoreSamplerSeed d K) (n : ℕ) :
    (scoreSamplerAlgorithm S).stopped f seed n =
      scoreMachineStopped (scoreMachineIterate S f seed n (scoreMachineInitial (d := d) S seed)) := by
  change scoreMachineStopped (scoreMachineRun S f seed n) = _
  rw [scoreMachineRun_eq_iterate]

theorem scoreSamplerAlgorithm_direct_halts_iff (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (seed : ScoreSamplerSeed d K) :
    (scoreSamplerAlgorithm S).Halts f seed ↔ scoreDirectHalts S f seed K (le_refl K)
      (Real.sqrt S.initialVariance • seed.1) := by
  constructor
  · intro h
    by_contra hc
    have hn := (scoreMachine_direct_nonhalting S f seed K (le_refl K) _ hc).2
    obtain ⟨n,hs⟩ := h
    rw [scoreSamplerAlgorithm_stopped_eq_iterate,scoreMachineInitial_eq_start,hn n] at hs
    cases hs
  · intro h
    obtain ⟨N,_,he,_⟩ := scoreMachine_direct_progress S f seed K (le_refl K) _ h
    refine ⟨N,?_⟩
    rw [scoreSamplerAlgorithm_stopped_eq_iterate,scoreMachineInitial_eq_start,he]
    rfl

theorem scoreSamplerAlgorithm_haltTime_of_progress (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (seed : ScoreSamplerSeed d K) (N : ℕ) (x : Euc d)
    (hend : scoreMachineIterate S f seed N (scoreMachineInitial (d := d) S seed) = Sum.inl x)
    (hactive : ∀ m < N, scoreMachineStopped (scoreMachineIterate S f seed m
      (scoreMachineInitial (d := d) S seed)) = false) :
    (scoreSamplerAlgorithm S).haltTime f seed = N := by
  have hstop : (scoreSamplerAlgorithm S).stopped f seed N = true := by
    rw [scoreSamplerAlgorithm_stopped_eq_iterate,hend]; rfl
  have h : (scoreSamplerAlgorithm S).Halts f seed := ⟨N,hstop⟩
  rw [Algorithm.haltTime,dite_eq_left h]
  apply le_antisymm (Nat.find_le hstop)
  by_contra hc
  have hs := Nat.find_spec h
  rw [scoreSamplerAlgorithm_stopped_eq_iterate,hactive (Nat.find h) (by omega)] at hs
  cases hs

/-- Equality counts every actual score evaluation, including infinity on a reached failed call. -/
theorem scoreSamplerAlgorithm_queryCount_eq_direct (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (seed : ScoreSamplerSeed d K) :
    (scoreSamplerAlgorithm S).queryCount f seed = scoreDirectCount S f seed K (le_refl K)
      (Real.sqrt S.initialVariance • seed.1) := by
  by_cases h : scoreDirectHalts S f seed K (le_refl K) (Real.sqrt S.initialVariance • seed.1)
  · obtain ⟨N,hc,he,ha⟩ := scoreMachine_direct_progress S f seed K (le_refl K) _ h
    have ht := scoreSamplerAlgorithm_haltTime_of_progress S f seed N _
      (by rwa [scoreMachineInitial_eq_start])
      (by simpa only [scoreMachineInitial_eq_start] using ha)
    rw [Algorithm.queryCount_eq_haltTime _ ((scoreSamplerAlgorithm_direct_halts_iff S f seed).mpr h),ht,hc]
  · rw [(scoreMachine_direct_nonhalting S f seed K (le_refl K) _ h).1]
    exact Algorithm.queryCount_eq_top_of_not_halts _
      (fun hh => h ((scoreSamplerAlgorithm_direct_halts_iff S f seed).mp hh))

/-- The machine's output agrees with direct composition whenever all reached calls halt. -/
theorem scoreSamplerAlgorithm_result_eq_direct (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (seed : ScoreSamplerSeed d K)
    (h : scoreDirectHalts S f seed K (le_refl K) (Real.sqrt S.initialVariance • seed.1)) :
    (scoreSamplerAlgorithm S).result f seed = scoreDirectResult S f seed K (le_refl K)
      (Real.sqrt S.initialVariance • seed.1) := by
  obtain ⟨N,_,he,ha⟩ := scoreMachine_direct_progress S f seed K (le_refl K) _ h
  have ht := scoreSamplerAlgorithm_haltTime_of_progress S f seed N _
    (by rwa [scoreMachineInitial_eq_start])
    (by simpa only [scoreMachineInitial_eq_start] using ha)
  unfold Algorithm.result
  rw [ht]
  change scoreMachineOutput (scoreMachineRun S f seed N) = _
  rw [scoreMachineRun_eq_iterate,scoreMachineInitial_eq_start,he]
  rfl

end DiffusionLower.Backup
