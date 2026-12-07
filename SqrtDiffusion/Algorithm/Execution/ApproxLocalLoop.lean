import SqrtDiffusion.Algorithm.Execution.ApproxLocalStep

/-! # Picard rounds with auxiliary tests, residual validation, and the whole coarse step

The loop of Algorithm `approximate-coarse-step`: round `k` computes the Picard update (all nodal
estimates), then tests all `2 M J` auxiliary points of that update; the first rejection stops the
step.  After `K_Pic` accepted rounds the residual test of the final candidate decides acceptance.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The interpreted `untilReject` execution, from the interpreted instructions. -/
theorem approxRun_untilReject {X : Type*} (score : ℝ → E → E) (accept : X → Bool) (n : ℕ)
    (p : Fin n → ScoreProgram ι X) (v : Fin n → X) (e : Fin n → List (ScoreEvent ι))
    (hp : ∀ i, run score (p i) = (v i, e i)) :
    run score (untilReject accept n p) =
      (untilRejectValues accept n v,
        ((List.ofFn e).take (untilRejectValues accept n v).2.length).flatten) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_untilReject_succ, hp 0]
    by_cases hx : accept (v 0) = true
    · have ht := ih (fun i => p i.succ) (fun i => v i.succ) (fun i => e i.succ) (fun i => hp i.succ)
      simp only [hx, ite_true, untilRejectValues, ht, List.ofFn_succ, List.length_cons,
        List.take_succ_cons, List.flatten_cons]
    · simp [hx, untilRejectValues, List.ofFn_succ]

/-! ### One auxiliary block, interpreted -/

variable {N M : ℕ} (hN : 0 < N) (P : ApproxStepParams) (s h : ℝ) (mesh : Fin (M + 1) → ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The block result: the reached records, and whether all `2 M J` tests passed. -/
def approxAuxBlockPotential (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E)
    (gc : ApproxAuxIndex M N → E × (Fin P.Jcov → E × E)) (ge : ApproxAuxIndex M N → E × E) :
    Bool × List (ApproxAuxRecord P.Jcov N M ι) :=
  untilRejectValues (approxAuxAccept P) (approxAuxCount M N) fun l =>
    approxAuxPotentialRecord hN P s h mesh score zE eulerEst d
      (gc ((approxAuxOrdinal M N).symm l)) (ge ((approxAuxOrdinal M N).symm l))
      ((approxAuxOrdinal M N).symm l)

/-- The raw events of the reached auxiliary tests, in order. -/
def approxAuxBlockEvents (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E)
    (gc : ApproxAuxIndex M N → E × (Fin P.Jcov → E × E)) (ge : ApproxAuxIndex M N → E × E) :
    List (ScoreEvent ι) :=
  ((List.ofFn fun l : Fin (approxAuxCount M N) =>
      approxAuxEvents hN P s h mesh score zE d
        (gc ((approxAuxOrdinal M N).symm l)) (ge ((approxAuxOrdinal M N).symm l))
        ((approxAuxOrdinal M N).symm l)).take
    (approxAuxBlockPotential hN P s h mesh score zE eulerEst d gc ge).2.length).flatten

theorem run_approxAuxBlockProgram (ha : 0 < P.a) (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E)
    (gc : ApproxAuxIndex M N → E × (Fin P.Jcov → E × E)) (ge : ApproxAuxIndex M N → E × E) :
    run score (approxAuxBlockProgram hN P s h mesh zE eulerEst d gc ge) =
      (approxAuxBlockPotential hN P s h mesh score zE eulerEst d gc ge,
        approxAuxBlockEvents hN P s h mesh score zE eulerEst d gc ge) := by
  unfold approxAuxBlockProgram approxAuxBlockPotential approxAuxBlockEvents
  exact approxRun_untilReject score (approxAuxAccept P) (approxAuxCount M N) _ _ _
    (fun l => run_approxAuxTestProgram hN P s h mesh score ha zE eulerEst d _ _ _)

/-! ### The loop of Picard rounds -/

/-- One Picard round: its nodal data and the block of its auxiliary tests. -/
abbrev ApproxRoundRecord (J N M : ℕ) (ι : Type u) [Fintype ι] :=
  (Fin M → Fin (N + 1) → EuclideanSpace ℝ ι) × (Bool × List (ApproxAuxRecord J N M ι))

/-- Completed, the stored candidate, and the reached rounds. -/
abbrev ApproxLoopResult (J N M : ℕ) (ι : Type u) [Fintype ι] :=
  Bool × ApproxStored N M ι × List (ApproxRoundRecord J N M ι)

variable (z m : EuclideanSpace ℝ ι) (sd : ApproxCoarseSeeds P N M ι)
  (eulerEst : ApproxEstimateRecord ι)

/-- The rounds `k₀, k₀ + 1, …, k₀ + n - 1`, each followed by its auxiliary block; the loop stops
at the first block with a rejection, after storing that round's update. -/
def approxLoopProgram : (n k₀ : ℕ) → ApproxStored N M ι →
    ScoreProgram ι (ApproxLoopResult P.Jcov N M ι)
  | 0, _, previous => .done (true, previous, [])
  | n + 1, k₀, previous =>
    (approxRoundDataProgram hN s mesh z m .coarse P.a previous (sd.rounds k₀)).bind fun d =>
      (approxAuxBlockProgram hN P s h mesh (Tests.cachedEulerPoint z m (Real.exp (3 * h)))
          eulerEst d (sd.auxCov k₀) (sd.auxEst k₀)).bind fun block =>
        if block.1 then
          (approxLoopProgram n (k₀ + 1) (some d)).map fun tail =>
            (tail.1, tail.2.1, (d, block) :: tail.2.2)
        else .done (false, some d, [(d, block)])

/-- Proof denotation of the loop. -/
def approxLoopPotential : (n k₀ : ℕ) → ApproxStored N M ι → ApproxLoopResult P.Jcov N M ι
  | 0, _, previous => (true, previous, [])
  | n + 1, k₀, previous =>
    let d := approxRoundData hN s mesh z m .coarse P.a score previous (sd.rounds k₀)
    let block := approxAuxBlockPotential hN P s h mesh score
      (Tests.cachedEulerPoint z m (Real.exp (3 * h))) eulerEst d (sd.auxCov k₀) (sd.auxEst k₀)
    if block.1 then
      let tail := approxLoopPotential n (k₀ + 1) (some d)
      (tail.1, tail.2.1, (d, block) :: tail.2.2)
    else (false, some d, [(d, block)])

/-- The raw events of the reached rounds: round events, then the reached auxiliary tests. -/
def approxLoopEvents : (n k₀ : ℕ) → ApproxStored N M ι → List (ScoreEvent ι)
  | 0, _, _ => []
  | n + 1, k₀, previous =>
    let d := approxRoundData hN s mesh z m .coarse P.a score previous (sd.rounds k₀)
    let block := approxAuxBlockPotential hN P s h mesh score
      (Tests.cachedEulerPoint z m (Real.exp (3 * h))) eulerEst d (sd.auxCov k₀) (sd.auxEst k₀)
    approxRoundEvents hN s mesh z m .coarse P.a score previous (sd.rounds k₀) ++
      (approxAuxBlockEvents hN P s h mesh score (Tests.cachedEulerPoint z m (Real.exp (3 * h)))
          eulerEst d (sd.auxCov k₀) (sd.auxEst k₀) ++
        if block.1 then approxLoopEvents n (k₀ + 1) (some d) else [])

theorem run_approxLoopProgram (ha : 0 < P.a) (n k₀ : ℕ) (previous : ApproxStored N M ι) :
    run score (approxLoopProgram hN P s h mesh z m sd eulerEst n k₀ previous) =
      (approxLoopPotential hN P s h mesh score z m sd eulerEst n k₀ previous,
        approxLoopEvents hN P s h mesh score z m sd eulerEst n k₀ previous) := by
  induction n generalizing k₀ previous with
  | zero => rfl
  | succ n ih =>
    simp only [approxLoopProgram, run_bind, run_approxRoundDataProgram,
      run_approxAuxBlockProgram hN P s h mesh score ha]
    by_cases hb : (approxAuxBlockPotential hN P s h mesh score
        (Tests.cachedEulerPoint z m (Real.exp (3 * h))) eulerEst
        (approxRoundData hN s mesh z m .coarse P.a score previous (sd.rounds k₀))
        (sd.auxCov k₀) (sd.auxEst k₀)).1 = true
    · simp only [hb, ite_true, run_map, ih]
      simp [approxLoopPotential, approxLoopEvents, hb]
    · simp [approxLoopPotential, approxLoopEvents, hb, ScoreProgram.run]

/-! ### Counts of the loop -/

/-- The number of score evaluations of a reached round: the Picard update (`2 (M N + 1)` coarse
estimates) and the reached auxiliary tests. -/
def approxRoundRecordCount {J : ℕ} (r : ApproxRoundRecord J N M ι) : ℕ :=
  2 * (M * N + 1) + (r.2.2.map approxAuxRecordCount).sum

theorem approxLoopProgram_atMost (hM : 0 < M) (n k₀ : ℕ) (previous : ApproxStored N M ι) :
    CallsAtMost (n * (2 * (M * N + 1) + approxAuxCount M N * (1 + 2 * P.Jcov + 2)))
      (approxLoopProgram hN P s h mesh z m sd eulerEst n k₀ previous) := by
  induction n generalizing k₀ previous with
  | zero => exact .done _ _
  | succ n ih =>
    have hr := approxRoundDataProgram_exactCalls hN s mesh z m .coarse P.a hM previous (sd.rounds k₀)
    simp only [approxBranchCount] at hr
    have hnext (d : Fin M → Fin (N + 1) → E) :
        CallsAtMost (approxAuxCount M N * (1 + 2 * P.Jcov + 2) +
          n * (2 * (M * N + 1) + approxAuxCount M N * (1 + 2 * P.Jcov + 2)))
          ((approxAuxBlockProgram hN P s h mesh (Tests.cachedEulerPoint z m (Real.exp (3 * h)))
              eulerEst d (sd.auxCov k₀) (sd.auxEst k₀)).bind fun block =>
            if block.1 then
              (approxLoopProgram hN P s h mesh z m sd eulerEst n (k₀ + 1) (some d)).map fun tail =>
                (tail.1, tail.2.1, (d, block) :: tail.2.2)
            else .done (false, some d, [(d, block)])) := by
      refine CallsAtMost.bind (approxAuxBlockProgram_atMost hN P s h mesh _ eulerEst d _ _) _ ?_
      intro block
      split
      · exact (ih (k₀ + 1) (some d)).map _
      · exact .done _ _
    have := CallsAtMost.bind hr.atMost _ hnext
    unfold approxLoopProgram
    convert this using 1
    ring

theorem approxLoopProgram_replies_length (hM : 0 < M) (n k₀ : ℕ)
    (previous : ApproxStored N M ι) {r : ApproxLoopResult P.Jcov N M ι}
    {t : List (ScoreEvent ι)}
    (hr : Replies (approxLoopProgram hN P s h mesh z m sd eulerEst n k₀ previous) r t) :
    t.length = (r.2.2.map approxRoundRecordCount).sum ∧ r.2.2.length ≤ n ∧
      (r.1 = true → r.2.2.length = n) := by
  induction n generalizing k₀ previous r t with
  | zero =>
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp
  | succ n ih =>
    unfold approxLoopProgram at hr
    obtain ⟨d, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
    have hl0 := (approxRoundDataProgram_exactCalls hN s mesh z m .coarse P.a hM previous
      (sd.rounds k₀)).replies_length h₀
    simp only [approxBranchCount] at hl0
    obtain ⟨block, t₂, t₃, h₂, h₃, rfl⟩ := (replies_bind_iff _ _ _ _).mp h₁
    have hl2 := approxAuxBlockProgram_replies_length hN P s h mesh _ eulerEst d _ _ h₂
    by_cases hb : block.1 = true
    · simp only [hb, ite_true] at h₃
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp h₃
      obtain ⟨c1, c2, c3⟩ := ih (k₀ + 1) (some d) ht
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, hl0, hl2, c1, List.map_cons, List.sum_cons,
          approxRoundRecordCount]
        ring
      · simp only [List.length_cons]; omega
      · intro hh
        simp only [List.length_cons]
        have := c3 hh
        omega
    · simp only [hb] at h₃
      obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp h₃
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, hl0, hl2, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, approxRoundRecordCount, List.append_nil, add_zero]
      · simp
      · intro hh; exact absurd hh (by simp)

end SqrtDiffusion.Algorithm.Execution
