import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgNoninterference
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgVirtual

/-! # `main_upper_v3` with the forward KL stage: decisions, reach and the actual decision of the coarse step

The virtual chain (records and statistics computed as if all earlier stages had been reached) and its link to the actual program,
in the style of `DirApproxV3ProgVirtual.lean`.  The chain of the Picard rounds, the auxiliary tests and the validation is the
unchanged v3 chain, evaluated at the seeds `sd.toV3`.

* `dirApproxV3KLDecision σ` is the acceptance of the test closing at the slot `σ` (`true` at slots without a test, in particular
  at the `cache` slot).  **The forward KL test is not a slot**: it reads the stored arrays of the starting run and of all `J + 1`
  Euler runs only, so it closes at the last Euler slot; the decision at `eulerCov (last)` is the conjunction of the second moment
  test at the look-ahead point and the forward KL test.
* `dirApproxV3KLReach σ` depends only on `z` and the draws of earlier slots (`dirApproxV3KL_dependsBefore_reach`).
* `dirApproxV3KL_accepted_iff`: the decision of the actual coarse step is the conjunction of the decisions at all slots and the
  residual test; `dirApproxV3KL_stored_eq`: on that event the stored curve is `Z^{[K_Pic]}` of the virtual chain.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory ScoreProgram Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Chain
variable (P : DirApproxParams) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)

/-- The starting test (unconditionally computed): probes centred at the cache. -/
def dirApproxV3KLVStart : DirApproxV3CovRecord P.Jcov ι :=
  dirApproxV3KLCovRecordOf score s P.a z (dirApproxV3Cache score s z) P.Jcov (dirApproxV3KLDirs sd 0)

/-- The Euler records `(l + 1, record of the point j = l + 1)`, `l < J + 1` (unconditionally computed). -/
def dirApproxV3KLVEulerRecords : List (DirApproxV3KLEulerRecord P ι) :=
  List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z (dirApproxV3Cache score s z) sd score)

/-- The second moment statistic at the Euler point `j = l + 1`. -/
def dirApproxV3KLVEulerStat (l : Fin (P.J + 1)) : ℝ :=
  dirApproxMomentStatistic (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s z)
    (dirApproxV3KLEulerRecordOf P s h z (dirApproxV3Cache score s z) sd score l.succ).run

/-- The second moment statistic at the auxiliary point `(k, p)` (antithetic probes `±G`, `G = sd.auxGauss k p`); the point is
that of the unchanged v3 chain, which reads only the rounds. -/
def dirApproxV3KLVAuxStat (hJ : 2 ≤ P.J) (k : ℕ) (p : Posterior.HullIndex P.J) : ℝ :=
  dirApproxMomentStatistic (Real.exp (3 * h)) (dirApproxV3Cache score s z)
    (dirApproxV3KLCovRecordOf score (s + 3 * h) P.a (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) P.Jcov (sd.auxGauss k p)).run

/-- The decision of the forward KL test on the stored arrays of the unconditional chain. -/
def dirApproxV3KLVKLDecision : Bool :=
  dirApproxV3KLAccept P h z (dirApproxV3Cache score s z) (dirApproxV3KLVStart P s score z sd)
    (dirApproxV3KLVEulerRecords P s h score z sd)

end Chain

section Decision
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)

/-- **The decision at slot `σ`**: the acceptance of the test closing at `σ`, computed unconditionally; `true` at slots without a
test.  At the last Euler slot the second moment test at the look-ahead point is combined with the forward KL test. -/
def dirApproxV3KLDecision (σ : DirApproxV3KLSlot P) : Bool :=
  match σ with
  | .cache => true
  | .startCov => approxAccepts (dirApproxV3KLVStart P s score z sd).run.statistic P.κmom P.L
  | .eulerCov l =>
    approxAccepts (dirApproxV3KLVEulerStat P s h score z sd l) P.κmom P.L &&
      (if l = Fin.last P.J then dirApproxV3KLVKLDecision P s h score z sd else true)
  | .node _ _ _ => true
  | .auxCov k p => approxAccepts (dirApproxV3KLVAuxStat P s h score z sd hJ k p) P.κmom P.L
  | .validation _ _ => true

/-- The decision of the residual test, which follows the validation slots. -/
def dirApproxV3KLResidualDecision : Bool :=
  dirApproxV3ResidualDecision P hJ hNv s h score z sd.toV3

end Decision

/-! ### Order of the slots -/

section Order
variable {P : DirApproxParams}

theorem dirApproxV3KL_le_iff (a b : DirApproxV3KLSlot P) : a ≤ b ↔ dirApproxV3KLRank P a ≤ dirApproxV3KLRank P b :=
  Iff.rfl

theorem dirApproxV3KL_lt_iff (a b : DirApproxV3KLSlot P) : a < b ↔ dirApproxV3KLRank P a < dirApproxV3KLRank P b :=
  Iff.rfl

/-- The cache slot is the first slot. -/
theorem dirApproxV3KL_cache_le (σ : DirApproxV3KLSlot P) : (.cache : DirApproxV3KLSlot P) ≤ σ := by
  cases σ <;> simp [dirApproxV3KL_le_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_le_toLex]

/-- The starting slot precedes every Euler slot. -/
theorem dirApproxV3KL_startCov_le_eulerCov (l : Fin (P.J + 1)) :
    (.startCov : DirApproxV3KLSlot P) ≤ .eulerCov l := by
  simp [dirApproxV3KL_le_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_le_toLex]

theorem dirApproxV3KL_eulerCov_le_eulerCov {l l' : Fin (P.J + 1)} (hl : l ≤ l') :
    (.eulerCov l : DirApproxV3KLSlot P) ≤ .eulerCov l' := by
  simp [dirApproxV3KL_le_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_le_toLex, Fin.le_def.1 hl]

theorem dirApproxV3KL_node_le_auxCov (j k : Fin P.K) (hjk : j ≤ k) (i i' : Fin P.J)
    (p : Posterior.HullIndex P.J) : (.node j i i' : DirApproxV3KLSlot P) ≤ .auxCov k p := by
  rcases hjk.lt_or_eq with h | rfl
  · simp [dirApproxV3KL_le_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_le_toLex, h]
  · simp [dirApproxV3KL_le_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_le_toLex]

/-- Every Euler slot precedes every node slot. -/
theorem dirApproxV3KL_eulerCov_lt_node (l : Fin (P.J + 1)) (k : Fin P.K) (i j : Fin P.J) :
    (.eulerCov l : DirApproxV3KLSlot P) < .node k i j := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

end Order

/-! ### Which draws each decision reads -/

section FlatCongr
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (f f' : DirApproxV3KLFlat P ι)

theorem dirApproxV3KL_toSeeds_gauss_zero : ∀ i, (dirApproxV3KLToSeeds f).gauss i 0 = f .startCov i := by
  intro i
  simp [dirApproxV3KLToSeeds]

theorem dirApproxV3KL_toSeeds_gauss_succ (l : Fin (P.J + 1)) :
    ∀ i, (dirApproxV3KLToSeeds f).gauss i l.succ = f (.eulerCov l) i := by
  intro i
  simp [dirApproxV3KLToSeeds]

theorem dirApproxV3KL_toSeeds_pair_zero (hs : f .startCov = f' .startCov) :
    dirApproxV3KLDirs (dirApproxV3KLToSeeds f) 0 = dirApproxV3KLDirs (dirApproxV3KLToSeeds f') 0 := by
  funext i
  simp only [dirApproxV3KLDirs, dirApproxV3KL_toSeeds_gauss_zero, hs]

theorem dirApproxV3KL_toSeeds_pair_succ (l : Fin (P.J + 1)) (he : f (.eulerCov l) = f' (.eulerCov l)) :
    dirApproxV3KLDirs (dirApproxV3KLToSeeds f) l.succ = dirApproxV3KLDirs (dirApproxV3KLToSeeds f') l.succ := by
  funext i
  simp only [dirApproxV3KLDirs, dirApproxV3KL_toSeeds_gauss_succ, he]

theorem dirApproxV3KL_toSeeds_rounds_congr (k : Fin P.K) (hk : ∀ i j, f (.node k i j) = f' (.node k i j)) :
    (dirApproxV3KLToSeeds f).toV3.rounds k = (dirApproxV3KLToSeeds f').toV3.rounds k := by
  funext i j
  simp [dirApproxV3KLToSeeds, DirApproxV3KLSeeds.toV3, k.2, hk i j]

/-- The Euler stat at the point `j = l + 1` reads only the draw of the slot `eulerCov l`. -/
theorem dirApproxV3KLVEulerStat_congr (l : Fin (P.J + 1)) (sd sd' : DirApproxV3KLSeeds P ι)
    (hp : dirApproxV3KLDirs sd l.succ = dirApproxV3KLDirs sd' l.succ) :
    dirApproxV3KLVEulerStat P s h score z sd l = dirApproxV3KLVEulerStat P s h score z sd' l := by
  simp only [dirApproxV3KLVEulerStat, dirApproxV3KLEulerRecordOf, hp]

/-- **The decision at slot `σ` reads only `z` and the draws of the slots `≤ σ`.** -/
theorem dirApproxV3KL_decision_flat_congr (σ : DirApproxV3KLSlot P) (hff : ∀ u, u ≤ σ → f u = f' u) :
    dirApproxV3KLDecision P hJ s h score z (dirApproxV3KLToSeeds f) σ =
      dirApproxV3KLDecision P hJ s h score z (dirApproxV3KLToSeeds f') σ := by
  cases σ with
  | cache => rfl
  | startCov =>
    have hs : f .startCov = f' .startCov := hff .startCov le_rfl
    have hp := dirApproxV3KL_toSeeds_pair_zero P f f' hs
    simp only [dirApproxV3KLDecision, dirApproxV3KLVStart, hp]
  | eulerCov l =>
    have hp : ∀ l' : Fin (P.J + 1), l' ≤ l →
        dirApproxV3KLDirs (dirApproxV3KLToSeeds f) l'.succ = dirApproxV3KLDirs (dirApproxV3KLToSeeds f') l'.succ :=
      fun l' hl' => dirApproxV3KL_toSeeds_pair_succ P f f' l'
        (hff _ (dirApproxV3KL_eulerCov_le_eulerCov hl'))
    have hs := dirApproxV3KL_toSeeds_pair_zero P f f' (hff .startCov (dirApproxV3KL_startCov_le_eulerCov l))
    have hstat := dirApproxV3KLVEulerStat_congr P s h score z l _ _ (hp l le_rfl)
    by_cases hl : l = Fin.last P.J
    · subst hl
      have hall : ∀ l' : Fin (P.J + 1),
          dirApproxV3KLDirs (dirApproxV3KLToSeeds f) l'.succ =
            dirApproxV3KLDirs (dirApproxV3KLToSeeds f') l'.succ :=
        fun l' => hp l' (Fin.le_last l')
      have hrec : dirApproxV3KLVEulerRecords P s h score z (dirApproxV3KLToSeeds f) =
          dirApproxV3KLVEulerRecords P s h score z (dirApproxV3KLToSeeds f') := by
        unfold dirApproxV3KLVEulerRecords
        congr 1
        funext l'
        simp only [dirApproxV3KLEulerPotentialRecord, dirApproxV3KLEulerRecordOf, hall l']
      simp only [dirApproxV3KLDecision, dirApproxV3KLVKLDecision, dirApproxV3KLVStart, hrec, hs, hstat,
        ite_true]
    · simp only [dirApproxV3KLDecision, hl, hstat, ite_false]
  | node k i j => rfl
  | auxCov k p =>
    have hr : ∀ j, j ≤ k.val →
        (dirApproxV3KLToSeeds f).toV3.rounds j = (dirApproxV3KLToSeeds f').toV3.rounds j := by
      intro j hj
      have hjk : j < P.K := lt_of_le_of_lt hj k.2
      exact dirApproxV3KL_toSeeds_rounds_congr P f f' ⟨j, hjk⟩
        (fun i i' => hff _ (dirApproxV3KL_node_le_auxCov ⟨j, hjk⟩ k hj i i' p))
    have hv : dirApproxV3KLVAuxStat P s h score z (dirApproxV3KLToSeeds f) hJ k p =
        dirApproxV3KLVAuxStat P s h score z (dirApproxV3KLToSeeds f') hJ k p := by
      unfold dirApproxV3KLVAuxStat dirApproxV3VAuxPoint
      rw [dirApproxV3VRoundData_congr P hJ s h score z _ _ k hr]
      have hg : (dirApproxV3KLToSeeds f).auxGauss k p = (dirApproxV3KLToSeeds f').auxGauss k p := by
        have := hff (.auxCov k p) le_rfl
        simp [dirApproxV3KLToSeeds, k.2, this]
      rw [hg]
    simp only [dirApproxV3KLDecision, hv]
  | validation i j => rfl

end FlatCongr

/-! ### Decision sets, retained reach and dependence -/

section Sets
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The event, in `E × flat seeds`, that the decision at slot `σ` is `true`. -/
def dirApproxV3KLDecisionSet (σ : DirApproxV3KLSlot P) :
    Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | dirApproxV3KLDecision P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) σ = true}

/-- **The reach of slot `σ`**: every test closing at a slot before `σ` accepted (and so the program reaches `σ`); the "reached
and all earlier tests accepted" part of the retained set of stage `σ`. -/
def dirApproxV3KLReach (σ : DirApproxV3KLSlot P) : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | ∀ τ, τ < σ → q ∈ dirApproxV3KLDecisionSet P hJ s h score τ}

theorem dirApproxV3KL_dependsThrough_decisionSet (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirApproxV3KLDecisionSet P hJ s h score σ) := by
  intro x f f' hff
  have := dirApproxV3KL_decision_flat_congr P hJ s h score x f f' σ hff
  simp only [dirApproxV3KLDecisionSet, Set.mem_ofPred_eq, this]

/-- **The reach of `σ` depends only on the starting point and the draws of earlier slots.** -/
theorem dirApproxV3KL_dependsBefore_reach (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsBefore σ (dirApproxV3KLReach P hJ s h score σ) := by
  intro x f f' hff
  simp only [dirApproxV3KLReach, Set.mem_ofPred_eq]
  refine forall_congr' fun τ => forall_congr' fun hτ => ?_
  exact dirApproxV3KL_dependsThrough_decisionSet P hJ s h score τ x f f'
    fun u hu => hff u (lt_of_le_of_lt hu hτ)

end Sets

end SqrtDiffusion.Algorithm.Execution
