import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgSlots

/-! # `main_upper_v3`: decisions, reach and the actual decision of the coarse step

The virtual chain of `DirApproxV3ProgChain.lean` (records and statistics computed as if all earlier stages had been reached) and
its link to the actual program, in the style of `DirApproxProgVirtual.lean`:

* `dirApproxV3Decision σ` is the acceptance of the test closing at slot `σ` (`true` at slots without a test, in particular at
  the `cache` slot: the raw evaluation has no test);
* `dirApproxV3Reach σ = {(z, f) | every decision at a slot before σ is true}` depends only on `z` and the draws of earlier slots
  (`dirApproxV3_dependsBefore_reach`);
* `dirApproxV3_accepted_iff`: the decision of the actual coarse step is the conjunction of the decisions at all slots and the
  residual test; `dirApproxV3_stored_eq`: on that event the stored curve is `Z^{[K_Pic]}` of the virtual chain.

**Difference from v2.**  The cache slot is ranked first and carries no randomness: the cache `dirApproxV3Cache score s z` is a
function of the starting point alone, so the Euler, mixed-time and auxiliary decisions no longer depend on the draw of the
starting test (in v2 the cache was the first probe of that test, `dirProp_cache_congr_before`).
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory ScoreProgram Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

theorem dirApproxV3Cache_eq {ι : Type u} [Fintype ι] (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (s : ℝ) (z : EuclideanSpace ℝ ι) : dirApproxV3Cache score s z = Oracle.normalizedField score s z := rfl

section Decision

variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3Seeds P ι)

/-- **The decision at slot `σ`**: the acceptance of the test closing at `σ`, computed unconditionally; `true` at slots without a
test. -/
def dirApproxV3Decision (σ : DirApproxV3Slot P) : Bool :=
  match σ with
  | .cache => true
  | .startCov => approxAccepts (dirApproxV3VStart P s score z sd).run.statistic P.κmom P.L
  | .eulerCov => approxAccepts (dirApproxV3VEulerStat P s h score z sd) P.κmom P.L
  | .mixed => approxAccepts (dirApproxV3VMixed P s h score z sd).statistic P.κmix P.ℓmix
  | .node _ _ _ => true
  | .auxCov k p => approxAccepts (dirApproxV3VAuxStat P hJ s h score z sd k p) P.κmom P.L
  | .validation _ _ => true

/-- The decision of the residual test, which follows the validation slots. -/
def dirApproxV3ResidualDecision : Bool :=
  approxAccepts (dirApproxV3VResidualStat P hJ hNv s h score z sd) P.κres P.ε

end Decision

/-! ### Order of the slots -/

section Order
variable {P : DirApproxParams}

theorem dirApproxV3_le_iff (a b : DirApproxV3Slot P) : a ≤ b ↔ dirApproxV3Rank P a ≤ dirApproxV3Rank P b :=
  Iff.rfl

theorem dirApproxV3_lt_iff (a b : DirApproxV3Slot P) : a < b ↔ dirApproxV3Rank P a < dirApproxV3Rank P b :=
  Iff.rfl

/-- The cache slot is the first slot. -/
theorem dirApproxV3_cache_le (σ : DirApproxV3Slot P) : (.cache : DirApproxV3Slot P) ≤ σ := by
  cases σ <;> simp [dirApproxV3_le_iff, dirApproxV3Rank, dirApproxMkRank, Prod.Lex.toLex_le_toLex]

theorem dirApproxV3_startCov_le (σ : DirApproxV3Slot P) (hσ : σ ≠ .cache) :
    (.startCov : DirApproxV3Slot P) ≤ σ := by
  cases σ <;> simp_all [dirApproxV3_le_iff, dirApproxV3Rank, dirApproxMkRank, Prod.Lex.toLex_le_toLex]

theorem dirApproxV3_node_le_auxCov (j k : Fin P.K) (hjk : j ≤ k) (i i' : Fin P.J)
    (p : Posterior.HullIndex P.J) : (.node j i i' : DirApproxV3Slot P) ≤ .auxCov k p := by
  rcases hjk.lt_or_eq with h | rfl
  · simp [dirApproxV3_le_iff, dirApproxV3Rank, dirApproxMkRank, Prod.Lex.toLex_le_toLex, h]
  · simp [dirApproxV3_le_iff, dirApproxV3Rank, dirApproxMkRank, Prod.Lex.toLex_le_toLex]

end Order

/-! ### Which draws each decision reads -/

section FlatCongr
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (f f' : DirApproxV3Flat P ι)

theorem dirApproxV3_toSeeds_rounds_congr (k : Fin P.K) (hk : ∀ i j, f (.node k i j) = f' (.node k i j)) :
    (dirApproxV3ToSeeds f).rounds k = (dirApproxV3ToSeeds f').rounds k := by
  funext i j
  simp [dirApproxV3ToSeeds, k.2, hk i j]

/-- **The decision at slot `σ` reads only `z` and the draws of the slots `≤ σ`.** -/
theorem dirApproxV3_decision_flat_congr (σ : DirApproxV3Slot P) (hff : ∀ u, u ≤ σ → f u = f' u) :
    dirApproxV3Decision P hJ s h score z (dirApproxV3ToSeeds f) σ =
      dirApproxV3Decision P hJ s h score z (dirApproxV3ToSeeds f') σ := by
  cases σ with
  | cache => rfl
  | startCov =>
    have hc : (dirApproxV3ToSeeds f).startCov = (dirApproxV3ToSeeds f').startCov := hff .startCov le_rfl
    simp only [dirApproxV3Decision, dirApproxV3VStart, hc]
  | eulerCov =>
    have he : (dirApproxV3ToSeeds f).eulerCov = (dirApproxV3ToSeeds f').eulerCov := hff .eulerCov le_rfl
    simp only [dirApproxV3Decision, dirApproxV3VEulerStat, dirApproxV3VEuler, he]
  | mixed =>
    have hm : (dirApproxV3ToSeeds f).mixed = (dirApproxV3ToSeeds f').mixed := hff .mixed le_rfl
    simp only [dirApproxV3Decision, dirApproxV3VMixed, hm]
  | node k i j => rfl
  | auxCov k p =>
    have hr : ∀ j, j ≤ k.val → (dirApproxV3ToSeeds f).rounds j = (dirApproxV3ToSeeds f').rounds j := by
      intro j hj
      have hjk : j < P.K := lt_of_le_of_lt hj k.2
      exact dirApproxV3_toSeeds_rounds_congr P f f' ⟨j, hjk⟩
        (fun i i' => hff _ (dirApproxV3_node_le_auxCov ⟨j, hjk⟩ k hj i i' p))
    have ha : (dirApproxV3ToSeeds f).auxCov k p = (dirApproxV3ToSeeds f').auxCov k p := by
      simp [dirApproxV3ToSeeds, k.2]
      exact hff _ le_rfl
    simp only [dirApproxV3Decision, dirApproxV3VAuxStat_congr P hJ s h score z _ _ k hr p ha]
  | validation i j => rfl

end FlatCongr

/-! ### Decision sets, retained reach and dependence -/

section Sets
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The event, in `E × flat seeds`, that the decision at slot `σ` is `true`. -/
def dirApproxV3DecisionSet (σ : DirApproxV3Slot P) :
    Set (EuclideanSpace ℝ ι × DirApproxV3Flat P ι) :=
  {q | dirApproxV3Decision P hJ s h score q.1 (dirApproxV3ToSeeds q.2) σ = true}

/-- **The reach of slot `σ`**: every test closing at a slot before `σ` accepted (and so the program reaches `σ`); the "reached
and all earlier tests accepted" part of the retained set of stage `σ`. -/
def dirApproxV3Reach (σ : DirApproxV3Slot P) : Set (EuclideanSpace ℝ ι × DirApproxV3Flat P ι) :=
  {q | ∀ τ, τ < σ → q ∈ dirApproxV3DecisionSet P hJ s h score τ}

theorem dirApproxV3_dependsThrough_decisionSet (σ : DirApproxV3Slot P) :
    ApproxAsmDependsThrough σ (dirApproxV3DecisionSet P hJ s h score σ) := by
  intro x f f' hff
  have := dirApproxV3_decision_flat_congr P hJ s h score x f f' σ hff
  simp only [dirApproxV3DecisionSet, Set.mem_ofPred_eq, this]

/-- **The reach of `σ` depends only on the starting point and the draws of earlier slots.** -/
theorem dirApproxV3_dependsBefore_reach (σ : DirApproxV3Slot P) :
    ApproxAsmDependsBefore σ (dirApproxV3Reach P hJ s h score σ) := by
  intro x f f' hff
  simp only [dirApproxV3Reach, Set.mem_ofPred_eq]
  refine forall_congr' fun τ => forall_congr' fun hτ => ?_
  exact dirApproxV3_dependsThrough_decisionSet P hJ s h score τ x f f'
    fun u hu => hff u (lt_of_le_of_lt hu hτ)

end Sets

/-! ### The decisions are the actual program's decisions -/

section Actual

theorem dirApproxV3_untilRejectValues_flag {X : Type*} (accept : X → Bool) (n : ℕ) (v : Fin n → X) :
    (untilRejectValues accept n v).1 = true ↔ ∀ i, accept (v i) = true := by
  induction n with
  | zero => simp [untilRejectValues]
  | succ n ih =>
    by_cases h0 : accept (v 0) = true
    · simp only [untilRejectValues, h0, ite_true, ih, Fin.forall_fin_succ, true_and]
    · simp only [untilRejectValues, h0, ite_false, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨0, h0⟩

variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3Seeds P ι)

/-- The acceptance of the second moment test at the auxiliary point `(k, p)`. -/
abbrev dirApproxV3AccAux (k : ℕ) (p : Posterior.HullIndex P.J) : Prop :=
  approxAccepts (dirApproxV3VAuxStat P hJ s h score z sd k p) P.κmom P.L = true

/-- The auxiliary block of round `k` passes iff the second moment test accepts at every auxiliary point. -/
theorem dirApproxV3_auxBlock_flag_iff (k : ℕ) :
    (dirApproxV3AuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
      (dirApproxV3VRoundData P hJ s h score z sd k) score (sd.auxCov k)).1 = true ↔
    ∀ p, dirApproxV3AccAux P hJ s h score z sd k p := by
  unfold dirApproxV3AuxBlockPotential
  rw [dirApproxV3_untilRejectValues_flag]
  rw [← (coarseAuxOrdinal P.J).symm.forall_congr_right]
  exact forall_congr' fun p => Iff.rfl

/-- **The loop of the actual program.**  Started at round `k₀` from the stored curve of the unconditional chain, the loop
completes iff the second moment test accepts at every auxiliary point of each of its rounds, and then it returns the stored
curve of the unconditional chain. -/
theorem dirApproxV3_loopPotential_spec (n k₀ : ℕ) :
    ((dirApproxV3LoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score n k₀
        (dirApproxV3VStoredBefore P hJ s h score z sd k₀)).1 = true ↔
      ∀ k, k₀ ≤ k → k < k₀ + n → ∀ p, dirApproxV3AccAux P hJ s h score z sd k p) ∧
    ((dirApproxV3LoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score n k₀
        (dirApproxV3VStoredBefore P hJ s h score z sd k₀)).1 = true →
      (dirApproxV3LoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score n k₀
        (dirApproxV3VStoredBefore P hJ s h score z sd k₀)).2.1 =
          dirApproxV3VStoredBefore P hJ s h score z sd (k₀ + n)) := by
  induction n generalizing k₀ with
  | zero =>
    refine ⟨?_, fun _ => ?_⟩
    · simp only [dirApproxV3LoopPotential, true_iff]
      intro k h1 h2; omega
    · simp [dirApproxV3LoopPotential]
  | succ n ih =>
    have hflag := dirApproxV3_auxBlock_flag_iff P hJ s h score z sd k₀
    have hnext : dirApproxV3VStoredBefore P hJ s h score z sd (k₀ + 1) =
        some (dirApproxV3VRoundData P hJ s h score z sd k₀) := rfl
    have ih' := ih (k₀ + 1)
    rw [hnext] at ih'
    by_cases hb : (dirApproxV3AuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
      (dirApproxV3VRoundData P hJ s h score z sd k₀) score (sd.auxCov k₀)).1 = true
    · have hloop : dirApproxV3LoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score (n + 1)
          k₀ (dirApproxV3VStoredBefore P hJ s h score z sd k₀) =
          (let tail := dirApproxV3LoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score n
            (k₀ + 1) (some (dirApproxV3VRoundData P hJ s h score z sd k₀))
           (tail.1, tail.2.1, (dirApproxV3VRoundData P hJ s h score z sd k₀,
             dirApproxV3AuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
              (dirApproxV3VRoundData P hJ s h score z sd k₀) score (sd.auxCov k₀)) :: tail.2.2)) := by
        simp only [dirApproxV3LoopPotential]
        split_ifs with hb'
        · rfl
        · exact absurd hb hb'
      rw [hloop]
      refine ⟨?_, fun hl => ?_⟩
      · simp only
        rw [ih'.1]
        constructor
        · intro hall k hk1 hk2 p
          by_cases hk : k = k₀
          · subst hk; exact (hflag.1 hb) p
          · exact hall k (by omega) (by omega) p
        · intro hall k hk1 hk2 p
          exact hall k (by omega) (by omega) p
      · have := ih'.2 hl
        simp only at this ⊢
        rw [this]
        show dirApproxV3VStoredBefore P hJ s h score z sd (k₀ + 1 + n) = _
        rw [show k₀ + 1 + n = k₀ + (n + 1) by omega]
    · have hloop : dirApproxV3LoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score (n + 1)
          k₀ (dirApproxV3VStoredBefore P hJ s h score z sd k₀) =
          (false, some (dirApproxV3VRoundData P hJ s h score z sd k₀),
            [(dirApproxV3VRoundData P hJ s h score z sd k₀,
             dirApproxV3AuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
              (dirApproxV3VRoundData P hJ s h score z sd k₀) score (sd.auxCov k₀))]) := by
        simp only [dirApproxV3LoopPotential]
        split_ifs with hb'
        · exact absurd hb' hb
        · rfl
      rw [hloop]
      refine ⟨?_, fun hl => absurd hl (by simp)⟩
      simp only [Bool.false_eq_true, false_iff, not_forall]
      have : ¬ ∀ p, dirApproxV3AccAux P hJ s h score z sd k₀ p := fun hall => hb (hflag.2 hall)
      rw [not_forall] at this
      obtain ⟨p, hp⟩ := this
      exact ⟨k₀, le_rfl, by omega, p, hp⟩

/-- The three prefix tests of the actual program accept iff the decisions at the slots `startCov`, `eulerCov`, `mixed` are
`true`. -/
theorem dirApproxV3_prefix_ready_iff :
    (dirApproxV3PrefixPotential P s h z sd score).isReady = true ↔
      dirApproxV3Decision P hJ s h score z sd .startCov = true ∧
      dirApproxV3Decision P hJ s h score z sd .eulerCov = true ∧
      dirApproxV3Decision P hJ s h score z sd .mixed = true := by
  simp only [dirApproxV3PrefixPotential, dirApproxV3Decision, dirApproxV3VStart, dirApproxV3Cache,
    dirApproxV3VEulerPoint, dirApproxV3VEuler, dirApproxV3VEulerStat, dirApproxV3VMixed]
  split_ifs <;> simp_all [DirApproxV3PrefixResult.isReady]

/-- All decisions are `true` iff the three prefix tests and the tests at all auxiliary points of the `K_Pic` rounds accept. -/
theorem dirApproxV3_forall_decision_iff :
    (∀ σ : DirApproxV3Slot P, dirApproxV3Decision P hJ s h score z sd σ = true) ↔
      (dirApproxV3Decision P hJ s h score z sd .startCov = true ∧
       dirApproxV3Decision P hJ s h score z sd .eulerCov = true ∧
       dirApproxV3Decision P hJ s h score z sd .mixed = true) ∧
      ∀ k, k < P.K → ∀ p, dirApproxV3AccAux P hJ s h score z sd k p := by
  constructor
  · intro hall
    exact ⟨⟨hall .startCov, hall .eulerCov, hall .mixed⟩,
      fun k hk p => hall (.auxCov ⟨k, hk⟩ p)⟩
  · rintro ⟨⟨h0, h1, h2⟩, haux⟩ σ
    cases σ with
    | cache => rfl
    | startCov => exact h0
    | eulerCov => exact h1
    | mixed => exact h2
    | node k i j => rfl
    | auxCov k p => exact haux k k.2 p
    | validation i j => rfl

/-- **The decision of the actual coarse step is the conjunction of the decisions at all slots and the residual test.** -/
theorem dirApproxV3_accepted_iff :
    (dirApproxV3CoarsePotential P hJ hNv s h z sd score).accepted = true ↔
      (∀ σ : DirApproxV3Slot P, dirApproxV3Decision P hJ s h score z sd σ = true) ∧
        dirApproxV3ResidualDecision P hJ hNv s h score z sd = true := by
  rw [dirApproxV3_forall_decision_iff, dirApproxV3CoarsePotential_accepted_eq]
  have hloop := dirApproxV3_loopPotential_spec P hJ s h score z sd P.K 0
  have h0 : dirApproxV3VStoredBefore P hJ s h score z sd 0 = none := rfl
  rw [h0] at hloop
  simp only [zero_add, Nat.zero_le, true_imp_iff] at hloop
  have e1 : Oracle.normalizedField score s z = dirApproxV3Cache score s z := rfl
  simp only [e1]
  obtain ⟨hl1, hl2⟩ := hloop
  simp only [dirApproxV3Decision, dirApproxV3ResidualDecision, dirApproxV3VResidualStat, dirApproxV3VStart,
    dirApproxV3VEulerStat, dirApproxV3VEuler, dirApproxV3VMixed, dirApproxV3VEulerPoint]
  by_cases a0 : approxAccepts (dirApproxV3CovRecordOf score s P.a z (dirApproxV3Cache score s z) P.Jcov
      sd.startCov).run.statistic P.κmom P.L = true <;>
  by_cases a1 : approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) (dirApproxV3Cache score s z)
      (dirApproxV3CovRecordOf score (s + 3 * h) P.a
        (Tests.cachedEulerPoint z (dirApproxV3Cache score s z) (Real.exp (3 * h)))
        (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) P.Jcov sd.eulerCov).run)
      P.κmom P.L = true <;>
  by_cases a3 : approxAccepts (approxMixedRecordOf score s z (dirApproxV3Cache score s z)
      (Real.exp (3 * h)) P.a sd.mixed).statistic P.κmix P.ℓmix = true <;>
  by_cases a4 : (dirApproxV3LoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score P.K 0
      none).1 = true <;>
  simp_all
  intro _
  exact hl1

/-- On the event that all three prefix tests accept, the prefix record of the actual program is the unconditional chain. -/
theorem dirApproxV3_prefixPotential_ready
    (h0 : dirApproxV3Decision P hJ s h score z sd .startCov = true)
    (h1 : dirApproxV3Decision P hJ s h score z sd .eulerCov = true)
    (h2 : dirApproxV3Decision P hJ s h score z sd .mixed = true) :
    dirApproxV3PrefixPotential P s h z sd score =
      .ready (dirApproxV3Cache score s z) (dirApproxV3VStart P s score z sd) (dirApproxV3VEuler P s h score z sd)
        (dirApproxV3VMixed P s h score z sd) := by
  simp only [dirApproxV3Decision, dirApproxV3VStart, dirApproxV3VEulerStat, dirApproxV3VEuler,
    dirApproxV3VEulerPoint, dirApproxV3Cache, dirApproxV3VMixed] at h0 h1 h2 ⊢
  simp only [dirApproxV3PrefixPotential]
  simp [h0, h1, h2]

/-- On the event that all decisions are `true`, the stored curve of the actual coarse step is the stored curve `Z^{[K_Pic]}` of
the unconditional chain. -/
theorem dirApproxV3_stored_eq
    (hall : ∀ σ : DirApproxV3Slot P, dirApproxV3Decision P hJ s h score z sd σ = true) :
    (dirApproxV3CoarsePotential P hJ hNv s h z sd score).stored =
      dirApproxV3VStoredBefore P hJ s h score z sd P.K := by
  obtain ⟨⟨a0, a1, a2⟩, haux⟩ := (dirApproxV3_forall_decision_iff P hJ s h score z sd).1 hall
  have hloop := dirApproxV3_loopPotential_spec P hJ s h score z sd P.K 0
  have h0 : dirApproxV3VStoredBefore P hJ s h score z sd 0 = none := rfl
  rw [h0] at hloop
  simp only [zero_add, Nat.zero_le, true_imp_iff] at hloop
  have hl1 := hloop.1.2 (fun k hk p => haux k hk p)
  have hl2 := hloop.2 hl1
  rw [dirApproxV3CoarsePotential_stored_eq]
  have e1 : Oracle.normalizedField score s z = dirApproxV3Cache score s z := rfl
  simp only [e1]
  simp only [dirApproxV3Decision, dirApproxV3VStart, dirApproxV3VEulerStat, dirApproxV3VEuler,
    dirApproxV3VMixed, dirApproxV3VEulerPoint] at a0 a1 a2
  simp [a0, a1, a2, hl2]

end Actual

end SqrtDiffusion.Algorithm.Execution
