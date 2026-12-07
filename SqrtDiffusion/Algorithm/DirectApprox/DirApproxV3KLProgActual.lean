import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgVirtual

/-! # `main_upper_v3` with the forward KL stage: the decisions are the actual program's decisions

* `dirApproxV3KL_prefix_ready_iff`: the prefix of the actual program is ready iff the decisions at the slots `startCov` and
  `eulerCov l`, `l ≤ J`, are `true` (the last one includes the forward KL test);
* `dirApproxV3KL_accepted_iff`: the decision of the actual coarse step is the conjunction of the decisions at all slots and the
  residual test;
* `dirApproxV3KL_stored_eq`: on that event the stored curve is `Z^{[K_Pic]}` of the unconditional (virtual) chain.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory ScoreProgram Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

@[simp] theorem DirApproxV3KLSeeds.toV3_residual {P : DirApproxParams} {ι : Type u} [Fintype ι]
    (sd : DirApproxV3KLSeeds P ι) : sd.toV3.residual = sd.residual := rfl

@[simp] theorem DirApproxV3KLSeeds.toV3_rounds {P : DirApproxParams} {ι : Type u} [Fintype ι]
    (sd : DirApproxV3KLSeeds P ι) : sd.toV3.rounds = sd.rounds := rfl

section Actual
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)

/-- The acceptance of the second moment test at the auxiliary point `(k, p)`. -/
abbrev dirApproxV3KLAccAux (k : ℕ) (p : Posterior.HullIndex P.J) : Prop :=
  approxAccepts (dirApproxV3KLVAuxStat P s h score z sd hJ k p) P.κmom P.L = true

/-- The auxiliary block of round `k` passes iff the second moment test accepts at every auxiliary point. -/
theorem dirApproxV3KL_auxBlock_flag_iff (k : ℕ) :
    (dirApproxV3KLAuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
      (dirApproxV3VRoundData P hJ s h score z sd.toV3 k) score (sd.auxGauss k)).1 = true ↔
    ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k p := by
  unfold dirApproxV3KLAuxBlockPotential
  rw [dirApproxV3_untilRejectValues_flag]
  rw [← (coarseAuxOrdinal P.J).symm.forall_congr_right]
  exact forall_congr' fun p => Iff.rfl

/-- **The loop of the actual program.**  Started at round `k₀` from the stored curve of the unconditional chain, the loop
completes iff the second moment test accepts at every auxiliary point of each of its rounds, and then it returns the stored
curve of the unconditional chain. -/
theorem dirApproxV3KL_loopPotential_spec (n k₀ : ℕ) :
    ((dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score n k₀
        (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀)).1 = true ↔
      ∀ k, k₀ ≤ k → k < k₀ + n → ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k p) ∧
    ((dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score n k₀
        (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀)).1 = true →
      (dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score n k₀
        (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀)).2.1 =
          dirApproxV3VStoredBefore P hJ s h score z sd.toV3 (k₀ + n)) := by
  induction n generalizing k₀ with
  | zero =>
    refine ⟨?_, fun _ => ?_⟩
    · simp only [dirApproxV3KLLoopPotential, true_iff]
      intro k h1 h2; omega
    · simp [dirApproxV3KLLoopPotential]
  | succ n ih =>
    have hflag := dirApproxV3KL_auxBlock_flag_iff P hJ s h score z sd k₀
    have hnext : dirApproxV3VStoredBefore P hJ s h score z sd.toV3 (k₀ + 1) =
        some (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) := rfl
    have ih' := ih (k₀ + 1)
    rw [hnext] at ih'
    by_cases hb : (dirApproxV3KLAuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
      (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) score (sd.auxGauss k₀)).1 = true
    · have hloop : dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score (n + 1)
          k₀ (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀) =
          (let tail := dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score n
            (k₀ + 1) (some (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀))
           (tail.1, tail.2.1, (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀,
             dirApproxV3KLAuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
              (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) score (sd.auxGauss k₀)) :: tail.2.2)) := by
        simp only [dirApproxV3KLLoopPotential]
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
        show dirApproxV3VStoredBefore P hJ s h score z sd.toV3 (k₀ + 1 + n) = _
        rw [show k₀ + 1 + n = k₀ + (n + 1) by omega]
    · have hloop : dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score (n + 1)
          k₀ (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k₀) =
          (false, some (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀),
            [(dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀,
             dirApproxV3KLAuxBlockPotential P hJ s h z (dirApproxV3Cache score s z)
              (dirApproxV3VRoundData P hJ s h score z sd.toV3 k₀) score (sd.auxGauss k₀))]) := by
        simp only [dirApproxV3KLLoopPotential]
        split_ifs with hb'
        · exact absurd hb' hb
        · rfl
      rw [hloop]
      refine ⟨?_, fun hl => absurd hl (by simp)⟩
      simp only [Bool.false_eq_true, false_iff, not_forall]
      have : ¬ ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k₀ p := fun hall => hb (hflag.2 hall)
      rw [not_forall] at this
      obtain ⟨p, hp⟩ := this
      exact ⟨k₀, le_rfl, by omega, p, hp⟩


/-- The acceptance of the second moment test at the Euler point `j = l + 1`. -/
abbrev dirApproxV3KLAccEuler (l : Fin (P.J + 1)) : Prop :=
  approxAccepts (dirApproxV3KLVEulerStat P s h score z sd l) P.κmom P.L = true

/-- **The decisions at the Euler slots are the second moment tests at all points together with the forward KL test.** -/
theorem dirApproxV3KL_euler_decisions_iff :
    (∀ l : Fin (P.J + 1), dirApproxV3KLDecision P hJ s h score z sd (.eulerCov l) = true) ↔
      (∀ l, dirApproxV3KLAccEuler P s h score z sd l) ∧ dirApproxV3KLVKLDecision P s h score z sd = true := by
  constructor
  · intro hall
    refine ⟨fun l => ?_, ?_⟩
    · have := hall l
      simp only [dirApproxV3KLDecision, Bool.and_eq_true] at this
      exact this.1
    · have := hall (Fin.last P.J)
      simp only [dirApproxV3KLDecision, Bool.and_eq_true, ite_true] at this
      exact this.2
  · rintro ⟨h1, h2⟩ l
    simp only [dirApproxV3KLDecision, Bool.and_eq_true]
    refine ⟨h1 l, ?_⟩
    split_ifs
    · exact h2
    · rfl

/-- All decisions are `true` iff the starting test, the tests at all Euler points together with the forward KL test, and the
tests at all auxiliary points of the `K_Pic` rounds accept. -/
theorem dirApproxV3KL_forall_decision_iff :
    (∀ σ : DirApproxV3KLSlot P, dirApproxV3KLDecision P hJ s h score z sd σ = true) ↔
      (dirApproxV3KLDecision P hJ s h score z sd .startCov = true ∧
       ∀ l : Fin (P.J + 1), dirApproxV3KLDecision P hJ s h score z sd (.eulerCov l) = true) ∧
      ∀ k, k < P.K → ∀ p, dirApproxV3KLAccAux P hJ s h score z sd k p := by
  constructor
  · intro hall
    exact ⟨⟨hall .startCov, fun l => hall (.eulerCov l)⟩, fun k hk p => hall (.auxCov ⟨k, hk⟩ p)⟩
  · rintro ⟨⟨h0, h1⟩, haux⟩ σ
    cases σ with
    | cache => rfl
    | startCov => exact h0
    | eulerCov l => exact h1 l
    | node k i j => rfl
    | auxCov k p => exact haux k k.2 p
    | validation i j => rfl

variable (ha : 0 < P.a)
include ha

/-- The prefix of the actual program is ready iff the starting test, every second moment test of the block and the forward KL
test on the stored arrays accept. -/
theorem dirApproxV3KLPrefixPotential_isReady_iff :
    (dirApproxV3KLPrefixPotential P s h z sd score).isReady = true ↔
      approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z) P.Jcov
          (dirApproxV3KLDirs sd 0)).run.statistic P.κmom P.L = true ∧
        (dirApproxV3KLEulerBlockPotential P s h z (Oracle.normalizedField score s z) sd score).1 = true ∧
        dirApproxV3KLAccept P h z (Oracle.normalizedField score s z)
          (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z) P.Jcov
            (dirApproxV3KLDirs sd 0))
          (dirApproxV3KLEulerBlockPotential P s h z (Oracle.normalizedField score s z) sd score).2 = true := by
  unfold dirApproxV3KLPrefixPotential dirApproxV3KLAfterStartPotential
  dsimp only
  split_ifs <;> simp_all [DirApproxV3KLPrefixResult.isReady]

/-- **The prefix of the actual program is ready iff the decisions at the slots `startCov` and `eulerCov l` are `true`.** -/
theorem dirApproxV3KL_prefix_ready_iff :
    (dirApproxV3KLPrefixPotential P s h z sd score).isReady = true ↔
      dirApproxV3KLDecision P hJ s h score z sd .startCov = true ∧
      ∀ l : Fin (P.J + 1), dirApproxV3KLDecision P hJ s h score z sd (.eulerCov l) = true := by
  rw [dirApproxV3KL_euler_decisions_iff P hJ s h score z sd, dirApproxV3KLPrefixPotential_isReady_iff P s h score z sd ha]
  have hb := dirApproxV3KLEulerBlockPotential_flag_iff P s h z (Oracle.normalizedField score s z) sd score
  have e := dirApproxV3KLEulerBlockPotential_pass P s h z (Oracle.normalizedField score s z) sd score
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun l => hb.1 h1 l, ?_⟩
    rw [e h1 ha] at h2
    exact h2
  · rintro ⟨h0, h1, h2⟩
    have h1' : (dirApproxV3KLEulerBlockPotential P s h z (Oracle.normalizedField score s z) sd score).1 = true :=
      hb.2 (fun l => h1 l)
    refine ⟨h0, h1', ?_⟩
    rw [e h1' ha]
    exact h2

/-- On the event that the starting test and all Euler tests (with the forward KL test) accept, the prefix record of the actual
program is the unconditional chain. -/
theorem dirApproxV3KL_prefixPotential_ready
    (h0 : dirApproxV3KLDecision P hJ s h score z sd .startCov = true)
    (h1 : ∀ l : Fin (P.J + 1), dirApproxV3KLDecision P hJ s h score z sd (.eulerCov l) = true) :
    dirApproxV3KLPrefixPotential P s h z sd score =
      .ready (dirApproxV3Cache score s z) (dirApproxV3KLVStart P s score z sd)
        (dirApproxV3KLVEulerRecords P s h score z sd) := by
  have hr := (dirApproxV3KL_prefix_ready_iff P hJ s h score z sd ha).2 ⟨h0, h1⟩
  cases hpr : dirApproxV3KLPrefixPotential P s h z sd score with
  | startRejected cache c0 => rw [hpr] at hr; simp [DirApproxV3KLPrefixResult.isReady] at hr
  | eulerRejected cache c0 cs => rw [hpr] at hr; simp [DirApproxV3KLPrefixResult.isReady] at hr
  | klRejected cache c0 cs => rw [hpr] at hr; simp [DirApproxV3KLPrefixResult.isReady] at hr
  | ready cache c0 cs =>
    obtain ⟨hc, hc0, hcs, -⟩ := dirApproxV3KLPrefixPotential_ready P s h z sd score ha cache c0 cs hpr
    subst hc0 hcs
    subst hc
    rfl

/-- **The decision of the actual coarse step is the conjunction of the decisions at all slots and the residual test.** -/
theorem dirApproxV3KL_accepted_iff :
    (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).accepted = true ↔
      (∀ σ : DirApproxV3KLSlot P, dirApproxV3KLDecision P hJ s h score z sd σ = true) ∧
        dirApproxV3KLResidualDecision P hJ hNv s h score z sd = true := by
  rw [dirApproxV3KL_forall_decision_iff P hJ s h score z sd, dirApproxV3KL_euler_decisions_iff P hJ s h score z sd,
    dirApproxV3KLCoarsePotential_accepted_eq]
  have hloop := dirApproxV3KL_loopPotential_spec P hJ s h score z sd P.K 0
  have h0 : dirApproxV3VStoredBefore P hJ s h score z sd.toV3 0 = none := rfl
  rw [h0] at hloop
  simp only [zero_add, Nat.zero_le, true_imp_iff] at hloop
  obtain ⟨hl1, hl2⟩ := hloop
  have hb : (dirApproxV3KLEulerBlockPotential P s h z (Oracle.normalizedField score s z) sd score).1 = true ↔
      ∀ l, dirApproxV3KLAccEuler P s h score z sd l :=
    dirApproxV3KLEulerBlockPotential_flag_iff P s h z (Oracle.normalizedField score s z) sd score
  have e := dirApproxV3KLEulerBlockPotential_pass P s h z (Oracle.normalizedField score s z) sd score
  have e1 : Oracle.normalizedField score s z = dirApproxV3Cache score s z := rfl
  simp only [dirApproxV3KLDecision, dirApproxV3KLResidualDecision, dirApproxV3ResidualDecision,
    dirApproxV3VResidualStat, dirApproxV3KLVStart, dirApproxV3KLVKLDecision, dirApproxV3KLVEulerRecords, e1] at *
  by_cases a0 : approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (dirApproxV3Cache score s z) P.Jcov
      (dirApproxV3KLDirs sd 0)).run.statistic P.κmom P.L = true <;>
  by_cases a1 : (dirApproxV3KLEulerBlockPotential P s h z (dirApproxV3Cache score s z) sd score).1 = true <;>
  by_cases a4 : (dirApproxV3KLLoopPotential P hJ s h z (dirApproxV3Cache score s z) sd score P.K 0
      none).1 = true <;>
  simp_all
  all_goals tauto

/-- On the event that all decisions are `true`, the stored curve of the actual coarse step is the stored curve `Z^{[K_Pic]}` of
the unconditional chain. -/
theorem dirApproxV3KL_stored_eq
    (hall : ∀ σ : DirApproxV3KLSlot P, dirApproxV3KLDecision P hJ s h score z sd σ = true) :
    (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).stored =
      dirApproxV3VStoredBefore P hJ s h score z sd.toV3 P.K := by
  obtain ⟨⟨a0, a1⟩, haux⟩ := (dirApproxV3KL_forall_decision_iff P hJ s h score z sd).1 hall
  obtain ⟨a1, a2⟩ := (dirApproxV3KL_euler_decisions_iff P hJ s h score z sd).1 a1
  have hloop := dirApproxV3KL_loopPotential_spec P hJ s h score z sd P.K 0
  have h0 : dirApproxV3VStoredBefore P hJ s h score z sd.toV3 0 = none := rfl
  rw [h0] at hloop
  simp only [zero_add, Nat.zero_le, true_imp_iff] at hloop
  have hl1 := hloop.1.2 (fun k hk p => haux k hk p)
  have hl2 := hloop.2 hl1
  have hb : (dirApproxV3KLEulerBlockPotential P s h z (Oracle.normalizedField score s z) sd score).1 = true :=
    (dirApproxV3KLEulerBlockPotential_flag_iff P s h z (Oracle.normalizedField score s z) sd score).2 a1
  have e := dirApproxV3KLEulerBlockPotential_pass P s h z (Oracle.normalizedField score s z) sd score hb ha
  rw [dirApproxV3KLCoarsePotential_stored_eq]
  have e1 : Oracle.normalizedField score s z = dirApproxV3Cache score s z := rfl
  simp only [e1] at hb e ⊢
  simp only [dirApproxV3KLDecision, dirApproxV3KLVStart] at a0
  have a2' : dirApproxV3KLAccept P h z (dirApproxV3Cache score s z)
      (dirApproxV3KLCovRecordOf score s P.a z (dirApproxV3Cache score s z) P.Jcov (dirApproxV3KLDirs sd 0))
      (dirApproxV3KLEulerBlockPotential P s h z (dirApproxV3Cache score s z) sd score).2 = true := by
    rw [e]
    exact a2
  simp only [a0, hb, a2', ite_true, hl2]

end Actual

end SqrtDiffusion.Algorithm.Execution
