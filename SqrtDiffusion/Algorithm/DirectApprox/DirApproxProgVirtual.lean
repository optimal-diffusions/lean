import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgSlots

/-! # The virtual chain of the direct approximate coarse step, in the style of N0

For a starting point `z` and actual seeds `sd` the *unconditional* ("virtual") chain: the records and
statistics of every stage computed as if all earlier stages had been reached.  It is the program's own
denotation (`dirApproxPrefixPotential`, `dirApproxLoopPotential`, `dirApproxResidualPotentialRecord`) without
the early exits.  Every quantity at a stage depends only on `z` and the draws of the stages up to and including
it, and the retained set of a stage is determined by the decisions of the earlier stages:

* `dirApproxDecision σ` is the acceptance of the test closing at slot `σ` (`true` at slots without a test);
* `dirApproxReach σ = {(z, f) | every decision at a slot before σ is true}` depends only on `z` and the draws
  of earlier slots (`dirApprox_dependsBefore_reach`);
* `dirApprox_accepted_iff`: the decision of the actual coarse step is the conjunction of the decisions at all
  slots and the residual test; `dirApprox_stored_eq`: on that event the stored curve is `Z^{[K_Pic]}` of the
  virtual chain.

There is no cache slot: the cache `dirApproxVCache` is the first probe of the starting test, so it depends on
the draw of the slot `startCov`, which precedes every other slot.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory ScoreProgram Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Virtual

variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)

/-- The starting test (unconditionally computed). -/
def dirApproxVStart : ApproxCovarianceRecord P.Jcov ι :=
  approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov

/-- The cached estimate `m̂_s^cache`: the first positive probe of the starting test. -/
def dirApproxVCache : EuclideanSpace ℝ ι :=
  dirApproxFirstProbe (dirApproxVStart P s score z sd).run

/-- The Euler look-ahead point `Z^E(u₊) = z + (e^{3h} - 1) m̂_s^cache`. -/
def dirApproxVEulerPoint : EuclideanSpace ℝ ι :=
  Tests.cachedEulerPoint z (dirApproxVCache P s score z sd) (Real.exp (3 * h))

/-- The covariance record at the Euler look-ahead point. -/
def dirApproxVEuler : ApproxCovarianceRecord P.Jcov ι :=
  approxCovarianceRecordOf score (s + 3 * h) P.a (dirApproxVEulerPoint P s h score z sd) P.Jcov
    sd.eulerCov

/-- The stored curve before round `k` (`none` is the Euler curve), computed unconditionally. -/
def dirApproxVStoredBefore (k : ℕ) : CoarseStored P.J ι :=
  dirApproxCoarseStoredRecurrence hJ s h z (dirApproxVCache P s score z sd) P.a score sd.rounds k

/-- The nodal data of round `k` (unconditionally computed). -/
def dirApproxVRoundData (k : ℕ) : CoarseArray P.J ι :=
  dirApproxRoundData hJ s h z (dirApproxVCache P s score z sd) P.a score
    (dirApproxVStoredBefore P hJ s h score z sd k) (sd.rounds k)

/-- The auxiliary point `(k, p)`. -/
def dirApproxVAuxPoint (k : ℕ) (p : Posterior.HullIndex P.J) : EuclideanSpace ℝ ι :=
  dirApproxAuxQueryPoint P hJ h z (dirApproxVCache P s score z sd)
    (dirApproxVRoundData P hJ s h score z sd k) p

/-- The second moment statistic at the auxiliary point `(k, p)`. -/
def dirApproxVAuxStat (k : ℕ) (p : Posterior.HullIndex P.J) : ℝ :=
  dirApproxMomentStatistic (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
    (approxCovarianceRecordOf score (s + 3 * h) P.a (dirApproxVAuxPoint P hJ s h score z sd k p)
      P.Jcov (sd.auxCov k p)).run

/-- The second moment statistic at the Euler look-ahead point. -/
def dirApproxVEulerStat : ℝ :=
  dirApproxMomentStatistic (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
    (dirApproxVEuler P s h score z sd).run

/-- The mixed-time record (unconditionally computed). -/
def dirApproxVMixed : ApproxMixedRecord ι :=
  approxMixedRecordOf score s z (dirApproxVCache P s score z sd) (Real.exp (3 * h)) P.a sd.mixed

/-- The residual statistic of the final candidate `Z^{[K_Pic]}`. -/
def dirApproxVResidualStat : ℝ :=
  (dirApproxResidualPotentialRecord hJ hNv s h z (dirApproxVCache P s score z sd)
    (dirApproxVStoredBefore P hJ s h score z sd P.K) P.a score sd.residual).statistic

/-- **The decision at slot `σ`**: the acceptance of the test closing at `σ`, computed unconditionally;
`true` at slots without a test. -/
def dirApproxDecision (σ : DirApproxSlot P) : Bool :=
  match σ with
  | .startCov => approxAccepts (dirApproxVStart P s score z sd).run.statistic P.κmom P.L
  | .eulerCov => approxAccepts (dirApproxVEulerStat P s h score z sd) P.κmom P.L
  | .mixed => approxAccepts (dirApproxVMixed P s h score z sd).statistic P.κmix P.ℓmix
  | .node _ _ _ => true
  | .auxCov k p => approxAccepts (dirApproxVAuxStat P hJ s h score z sd k p) P.κmom P.L
  | .validation _ _ => true

/-- The decision of the residual test, which follows the validation slots. -/
def dirApproxResidualDecision : Bool :=
  approxAccepts (dirApproxVResidualStat P hJ hNv s h score z sd) P.κres P.ε

end Virtual

/-! ### Order of the slots -/

section Order
variable {P : DirApproxParams}

theorem dirApprox_le_iff (a b : DirApproxSlot P) : a ≤ b ↔ dirApproxRank P a ≤ dirApproxRank P b :=
  Iff.rfl

theorem dirApprox_lt_iff (a b : DirApproxSlot P) : a < b ↔ dirApproxRank P a < dirApproxRank P b :=
  Iff.rfl

theorem dirApprox_startCov_le (σ : DirApproxSlot P) : (.startCov : DirApproxSlot P) ≤ σ := by
  cases σ <;> simp [dirApprox_le_iff, dirApproxRank, dirApproxMkRank, Prod.Lex.toLex_le_toLex]

theorem dirApprox_node_le_auxCov (j k : Fin P.K) (hjk : j ≤ k) (i i' : Fin P.J)
    (p : Posterior.HullIndex P.J) : (.node j i i' : DirApproxSlot P) ≤ .auxCov k p := by
  rcases hjk.lt_or_eq with h | rfl
  · simp [dirApprox_le_iff, dirApproxRank, dirApproxMkRank, Prod.Lex.toLex_le_toLex, h]
  · simp [dirApprox_le_iff, dirApproxRank, dirApproxMkRank, Prod.Lex.toLex_le_toLex]

end Order

/-! ### Which draws each quantity reads -/

section Congr
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd sd' : DirApproxCoarseSeeds P ι)

theorem dirApproxVCache_congr (hc : sd.startCov = sd'.startCov) :
    dirApproxVCache P s score z sd = dirApproxVCache P s score z sd' := by
  unfold dirApproxVCache dirApproxVStart; rw [hc]

theorem dirApproxVEulerPoint_congr (hc : sd.startCov = sd'.startCov) :
    dirApproxVEulerPoint P s h score z sd = dirApproxVEulerPoint P s h score z sd' := by
  unfold dirApproxVEulerPoint; rw [dirApproxVCache_congr P s score z sd sd' hc]

theorem dirApproxVStoredBefore_congr (hc : sd.startCov = sd'.startCov) (k : ℕ)
    (hr : ∀ j, j < k → sd.rounds j = sd'.rounds j) :
    dirApproxVStoredBefore P hJ s h score z sd k = dirApproxVStoredBefore P hJ s h score z sd' k := by
  have hm := dirApproxVCache_congr P s score z sd sd' hc
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun j hj => hr j (by omega))
    simp only [dirApproxVStoredBefore, dirApproxCoarseStoredRecurrence] at ih' ⊢
    rw [ih', hm, hr k (by omega)]

theorem dirApproxVRoundData_congr (hc : sd.startCov = sd'.startCov) (k : ℕ)
    (hr : ∀ j, j ≤ k → sd.rounds j = sd'.rounds j) :
    dirApproxVRoundData P hJ s h score z sd k = dirApproxVRoundData P hJ s h score z sd' k := by
  unfold dirApproxVRoundData
  rw [dirApproxVStoredBefore_congr P hJ s h score z sd sd' hc k (fun j hj => hr j (by omega)),
    dirApproxVCache_congr P s score z sd sd' hc, hr k le_rfl]

theorem dirApproxVAuxStat_congr (hc : sd.startCov = sd'.startCov) (k : ℕ)
    (hr : ∀ j, j ≤ k → sd.rounds j = sd'.rounds j) (p : Posterior.HullIndex P.J)
    (hac : sd.auxCov k p = sd'.auxCov k p) :
    dirApproxVAuxStat P hJ s h score z sd k p = dirApproxVAuxStat P hJ s h score z sd' k p := by
  unfold dirApproxVAuxStat dirApproxVAuxPoint
  rw [dirApproxVRoundData_congr P hJ s h score z sd sd' hc k hr,
    dirApproxVCache_congr P s score z sd sd' hc, hac]

end Congr

section FlatCongr
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (f f' : DirApproxFlat P ι)

theorem dirApprox_toSeeds_rounds_congr (k : Fin P.K) (hk : ∀ i j, f (.node k i j) = f' (.node k i j)) :
    (dirApproxToSeeds f).rounds k = (dirApproxToSeeds f').rounds k := by
  funext i j
  simp [dirApproxToSeeds, k.2, hk i j]

/-- **The decision at slot `σ` reads only `z` and the draws of the slots `≤ σ`.** -/
theorem dirApprox_decision_flat_congr (σ : DirApproxSlot P) (hff : ∀ u, u ≤ σ → f u = f' u) :
    dirApproxDecision P hJ s h score z (dirApproxToSeeds f) σ =
      dirApproxDecision P hJ s h score z (dirApproxToSeeds f') σ := by
  have hc : (dirApproxToSeeds f).startCov = (dirApproxToSeeds f').startCov :=
    hff .startCov (dirApprox_startCov_le σ)
  cases σ with
  | startCov => simp only [dirApproxDecision, dirApproxVStart, hc]
  | eulerCov =>
    have he : (dirApproxToSeeds f).eulerCov = (dirApproxToSeeds f').eulerCov := hff .eulerCov le_rfl
    simp only [dirApproxDecision, dirApproxVEulerStat, dirApproxVEuler, he,
      dirApproxVEulerPoint_congr P s h score z _ _ hc, dirApproxVCache_congr P s score z _ _ hc]
  | mixed =>
    have hm : (dirApproxToSeeds f).mixed = (dirApproxToSeeds f').mixed := hff .mixed le_rfl
    simp only [dirApproxDecision, dirApproxVMixed, hm, dirApproxVCache_congr P s score z _ _ hc]
  | node k i j => rfl
  | auxCov k p =>
    have hr : ∀ j, j ≤ k.val → (dirApproxToSeeds f).rounds j = (dirApproxToSeeds f').rounds j := by
      intro j hj
      have hjk : j < P.K := lt_of_le_of_lt hj k.2
      exact dirApprox_toSeeds_rounds_congr P f f' ⟨j, hjk⟩
        (fun i i' => hff _ (dirApprox_node_le_auxCov ⟨j, hjk⟩ k hj i i' p))
    have ha : (dirApproxToSeeds f).auxCov k p = (dirApproxToSeeds f').auxCov k p := by
      simp [dirApproxToSeeds, k.2]
      exact hff _ le_rfl
    simp only [dirApproxDecision, dirApproxVAuxStat_congr P hJ s h score z _ _ hc k hr p ha]
  | validation i j => rfl

end FlatCongr

/-! ### Decision sets, retained reach, dependence and measurability -/

section Sets
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The event, in `E × flat seeds`, that the decision at slot `σ` is `true`. -/
def dirApproxDecisionSet (σ : DirApproxSlot P) :
    Set (EuclideanSpace ℝ ι × DirApproxFlat P ι) :=
  {q | dirApproxDecision P hJ s h score q.1 (dirApproxToSeeds q.2) σ = true}

/-- **The reach of slot `σ`**: every test closing at a slot before `σ` accepted (and so the program reaches
`σ`); the "reached and all earlier tests accepted" part of the retained set of stage `σ`. -/
def dirApproxReach (σ : DirApproxSlot P) : Set (EuclideanSpace ℝ ι × DirApproxFlat P ι) :=
  {q | ∀ τ, τ < σ → q ∈ dirApproxDecisionSet P hJ s h score τ}

theorem dirApprox_dependsThrough_decisionSet (σ : DirApproxSlot P) :
    ApproxAsmDependsThrough σ (dirApproxDecisionSet P hJ s h score σ) := by
  intro x f f' hff
  have := dirApprox_decision_flat_congr P hJ s h score x f f' σ hff
  simp only [dirApproxDecisionSet, Set.mem_ofPred_eq, this]

/-- **The reach of `σ` depends only on the starting point and the draws of earlier slots.** -/
theorem dirApprox_dependsBefore_reach (σ : DirApproxSlot P) :
    ApproxAsmDependsBefore σ (dirApproxReach P hJ s h score σ) := by
  intro x f f' hff
  simp only [dirApproxReach, Set.mem_ofPred_eq]
  refine forall_congr' fun τ => forall_congr' fun hτ => ?_
  exact dirApprox_dependsThrough_decisionSet P hJ s h score τ x f f'
    fun u hu => hff u (lt_of_le_of_lt hu hτ)

end Sets

/-! ### Measurability of the stage data and decisions on `E × flat seeds` -/

section Meas
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score))

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

omit hJ hNv in
theorem dirApprox_seedsMeasurable_prod :
    DirApproxSeedsMeasurable P (fun q : Ω => dirApproxToSeeds q.2) :=
  dirApprox_seedsMeasurable P (F := fun q : Ω => q.2) measurable_snd

include hscore in
/-- The cache is measurable in `(z, flat seeds)`. -/
theorem dirApprox_measurable_cache :
    Measurable (fun q : Ω => dirApproxVCache P s score q.1 (dirApproxToSeeds q.2)) :=
  dirApproxMeasurable_cache score hscore P s (z := fun q : Ω => q.1)
    (sd := fun q : Ω => dirApproxToSeeds q.2) measurable_fst (dirApprox_seedsMeasurable_prod P)

include hscore in
theorem dirApprox_measurable_eulerPoint :
    Measurable (fun q : Ω => dirApproxVEulerPoint P s h score q.1 (dirApproxToSeeds q.2)) :=
  approxMeasurable_eulerPoint score hscore (Real.exp (3 * h)) measurable_fst
    (dirApprox_measurable_cache P s score hscore)

include hscore in
/-- The stored curve before round `k` is measurable. -/
theorem dirApprox_measurable_storedBefore (k : ℕ) :
    Measurable (fun q : Ω => dirApproxVStoredBefore P hJ s h score q.1 (dirApproxToSeeds q.2) k) :=
  dirApproxMeasurable_storedRecurrence score hscore hJ s h P.a measurable_fst
    (dirApprox_measurable_cache P s score hscore)
    (g := fun q : Ω => (dirApproxToSeeds q.2).rounds)
    (fun k i j => (dirApprox_seedsMeasurable_prod P).rounds k i j) k

include hscore in
theorem dirApprox_measurable_roundData (k : ℕ) :
    Measurable (fun q : Ω => dirApproxVRoundData P hJ s h score q.1 (dirApproxToSeeds q.2) k) :=
  dirApproxMeasurable_roundData score hscore hJ s h P.a measurable_fst
    (dirApprox_measurable_cache P s score hscore)
    (dirApprox_measurable_storedBefore P hJ s h score hscore k)
    (g := fun q : Ω => (dirApproxToSeeds q.2).rounds k)
    (fun i j => (dirApprox_seedsMeasurable_prod P).rounds k i j)

include hscore in
/-- The auxiliary point `(k, p)` is measurable. -/
theorem dirApprox_measurable_auxPoint (k : ℕ) (p : Posterior.HullIndex P.J) :
    Measurable (fun q : Ω => dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) k p) :=
  dirApproxMeasurable_auxQueryPoint P hJ h measurable_fst
    (dirApprox_measurable_cache P s score hscore)
    (dirApprox_measurable_roundData P hJ s h score hscore k) p

include hscore in
/-- **Every decision is measurable on `E × flat seeds`.** -/
theorem dirApprox_measurable_decision (σ : DirApproxSlot P) :
    Measurable (fun q : Ω => dirApproxDecision P hJ s h score q.1 (dirApproxToSeeds q.2) σ) := by
  have hsd := dirApprox_seedsMeasurable_prod (P := P) (ι := ι)
  have hc := dirApprox_measurable_cache P s score hscore (ι := ι)
  have hzE := dirApprox_measurable_eulerPoint P s h score hscore (ι := ι)
  cases σ with
  | startCov =>
    exact approxMeasurable_accepts (approxMeasurable_covarianceStatistic score hscore (J := P.Jcov) s
      P.a measurable_fst hsd.startCov) _ _
  | eulerCov =>
    exact approxMeasurable_accepts (dirApproxMeasurable_momentStatistic score hscore (s + 3 * h) P.a
      (Real.exp (3 * h)) P.Jcov hzE hc hsd.eulerCov) _ _
  | mixed =>
    exact approxMeasurable_accepts (approxMeasurable_mixedStatistic score hscore s (Real.exp (3 * h))
      P.a measurable_fst hc hsd.mixed) _ _
  | node k i j => exact measurable_const
  | auxCov k p =>
    exact approxMeasurable_accepts (dirApproxMeasurable_momentStatistic score hscore (s + 3 * h) P.a
      (Real.exp (3 * h)) P.Jcov (dirApprox_measurable_auxPoint P hJ s h score hscore k p) hc
      (hsd.auxCov k p)) _ _
  | validation i j => exact measurable_const

include hscore in
theorem dirApprox_measurableSet_decisionSet (σ : DirApproxSlot P) :
    MeasurableSet (dirApproxDecisionSet P hJ s h score σ) :=
  dirApprox_measurable_decision P hJ s h score hscore σ (measurableSet_singleton true)

include hscore in
theorem dirApprox_measurableSet_reach (σ : DirApproxSlot P) :
    MeasurableSet (dirApproxReach P hJ s h score σ) := by
  have : dirApproxReach P hJ s h score σ =
      ⋂ τ : DirApproxSlot P, ⋂ (_ : τ < σ), dirApproxDecisionSet P hJ s h score τ := by
    ext q; simp [dirApproxReach]
  rw [this]
  exact MeasurableSet.iInter fun τ => MeasurableSet.iInter fun _ =>
    dirApprox_measurableSet_decisionSet P hJ s h score hscore τ

include hscore in
/-- The residual decision is measurable on `E × flat seeds`. -/
theorem dirApprox_measurable_residualDecision :
    Measurable (fun q : Ω => dirApproxResidualDecision P hJ hNv s h score q.1
      (dirApproxToSeeds q.2)) := by
  have hsd := dirApprox_seedsMeasurable_prod (P := P) (ι := ι)
  have hres := dirApproxMeasurable_residualStatistic score hscore hJ hNv s h P.a measurable_fst
    (dirApprox_measurable_cache P s score hscore)
    (dirApprox_measurable_storedBefore P hJ s h score hscore P.K)
    (g := fun q : Ω => (dirApproxToSeeds q.2).residual) hsd.residual
  exact approxMeasurable_accepts hres P.κres P.ε

end Meas

/-! ### The decisions are the actual program's decisions -/

section Actual

theorem dirApprox_untilRejectValues_flag {X : Type*} (accept : X → Bool) (n : ℕ) (v : Fin n → X) :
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
  (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)

/-- The acceptance of the second moment test at the auxiliary point `(k, p)`. -/
abbrev dirApproxAccAux (k : ℕ) (p : Posterior.HullIndex P.J) : Prop :=
  approxAccepts (dirApproxVAuxStat P hJ s h score z sd k p) P.κmom P.L = true

/-- The auxiliary block of round `k` passes iff the second moment test accepts at every auxiliary point. -/
theorem dirApprox_auxBlock_flag_iff (k : ℕ) :
    (dirApproxAuxBlockPotential P hJ s h z (dirApproxVCache P s score z sd)
      (dirApproxVRoundData P hJ s h score z sd k) score (sd.auxCov k)).1 = true ↔
    ∀ p, dirApproxAccAux P hJ s h score z sd k p := by
  unfold dirApproxAuxBlockPotential
  rw [dirApprox_untilRejectValues_flag]
  rw [← (coarseAuxOrdinal P.J).symm.forall_congr_right]
  exact forall_congr' fun p => Iff.rfl

/-- **The loop of the actual program.**  Started at round `k₀` from the stored curve of the unconditional
chain, the loop completes iff the second moment test accepts at every auxiliary point of each of its rounds,
and then it returns the stored curve of the unconditional chain. -/
theorem dirApprox_loopPotential_spec (n k₀ : ℕ) :
    ((dirApproxLoopPotential P hJ s h z (dirApproxVCache P s score z sd) sd score n k₀
        (dirApproxVStoredBefore P hJ s h score z sd k₀)).1 = true ↔
      ∀ k, k₀ ≤ k → k < k₀ + n → ∀ p, dirApproxAccAux P hJ s h score z sd k p) ∧
    ((dirApproxLoopPotential P hJ s h z (dirApproxVCache P s score z sd) sd score n k₀
        (dirApproxVStoredBefore P hJ s h score z sd k₀)).1 = true →
      (dirApproxLoopPotential P hJ s h z (dirApproxVCache P s score z sd) sd score n k₀
        (dirApproxVStoredBefore P hJ s h score z sd k₀)).2.1 =
          dirApproxVStoredBefore P hJ s h score z sd (k₀ + n)) := by
  induction n generalizing k₀ with
  | zero =>
    refine ⟨?_, fun _ => ?_⟩
    · simp only [dirApproxLoopPotential, true_iff]
      intro k h1 h2; omega
    · simp [dirApproxLoopPotential]
  | succ n ih =>
    have hflag := dirApprox_auxBlock_flag_iff P hJ s h score z sd k₀
    have hnext : dirApproxVStoredBefore P hJ s h score z sd (k₀ + 1) =
        some (dirApproxVRoundData P hJ s h score z sd k₀) := rfl
    have ih' := ih (k₀ + 1)
    rw [hnext] at ih'
    by_cases hb : (dirApproxAuxBlockPotential P hJ s h z (dirApproxVCache P s score z sd)
      (dirApproxVRoundData P hJ s h score z sd k₀) score (sd.auxCov k₀)).1 = true
    · have hloop : dirApproxLoopPotential P hJ s h z (dirApproxVCache P s score z sd) sd score (n + 1)
          k₀ (dirApproxVStoredBefore P hJ s h score z sd k₀) =
          (let tail := dirApproxLoopPotential P hJ s h z (dirApproxVCache P s score z sd) sd score n
            (k₀ + 1) (some (dirApproxVRoundData P hJ s h score z sd k₀))
           (tail.1, tail.2.1, (dirApproxVRoundData P hJ s h score z sd k₀,
             dirApproxAuxBlockPotential P hJ s h z (dirApproxVCache P s score z sd)
              (dirApproxVRoundData P hJ s h score z sd k₀) score (sd.auxCov k₀)) :: tail.2.2)) := by
        simp only [dirApproxLoopPotential]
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
        show dirApproxVStoredBefore P hJ s h score z sd (k₀ + 1 + n) = _
        rw [show k₀ + 1 + n = k₀ + (n + 1) by omega]
    · have hloop : dirApproxLoopPotential P hJ s h z (dirApproxVCache P s score z sd) sd score (n + 1)
          k₀ (dirApproxVStoredBefore P hJ s h score z sd k₀) =
          (false, some (dirApproxVRoundData P hJ s h score z sd k₀),
            [(dirApproxVRoundData P hJ s h score z sd k₀,
             dirApproxAuxBlockPotential P hJ s h z (dirApproxVCache P s score z sd)
              (dirApproxVRoundData P hJ s h score z sd k₀) score (sd.auxCov k₀))]) := by
        simp only [dirApproxLoopPotential]
        split_ifs with hb'
        · exact absurd hb' hb
        · rfl
      rw [hloop]
      refine ⟨?_, fun hl => absurd hl (by simp)⟩
      simp only [Bool.false_eq_true, false_iff, not_forall]
      have : ¬ ∀ p, dirApproxAccAux P hJ s h score z sd k₀ p := fun hall => hb (hflag.2 hall)
      rw [not_forall] at this
      obtain ⟨p, hp⟩ := this
      exact ⟨k₀, le_rfl, by omega, p, hp⟩

/-- The three prefix tests of the actual program accept iff the decisions at the slots `startCov`,
`eulerCov`, `mixed` are `true`. -/
theorem dirApprox_prefix_ready_iff :
    (dirApproxPrefixPotential P s h z sd score).isReady = true ↔
      dirApproxDecision P hJ s h score z sd .startCov = true ∧
      dirApproxDecision P hJ s h score z sd .eulerCov = true ∧
      dirApproxDecision P hJ s h score z sd .mixed = true := by
  simp only [dirApproxPrefixPotential, dirApproxDecision, dirApproxVStart, dirApproxVCache,
    dirApproxVEulerPoint, dirApproxVEuler, dirApproxVEulerStat, dirApproxVMixed]
  split_ifs <;> simp_all [DirApproxPrefixResult.isReady]

/-- All decisions are `true` iff the three prefix tests and the tests at all auxiliary points of the `K_Pic`
rounds accept. -/
theorem dirApprox_forall_decision_iff :
    (∀ σ : DirApproxSlot P, dirApproxDecision P hJ s h score z sd σ = true) ↔
      (dirApproxDecision P hJ s h score z sd .startCov = true ∧
       dirApproxDecision P hJ s h score z sd .eulerCov = true ∧
       dirApproxDecision P hJ s h score z sd .mixed = true) ∧
      ∀ k, k < P.K → ∀ p, dirApproxAccAux P hJ s h score z sd k p := by
  constructor
  · intro hall
    exact ⟨⟨hall .startCov, hall .eulerCov, hall .mixed⟩,
      fun k hk p => hall (.auxCov ⟨k, hk⟩ p)⟩
  · rintro ⟨⟨h0, h1, h2⟩, haux⟩ σ
    cases σ with
    | startCov => exact h0
    | eulerCov => exact h1
    | mixed => exact h2
    | node k i j => rfl
    | auxCov k p => exact haux k k.2 p
    | validation i j => rfl

/-- **The decision of the actual coarse step is the conjunction of the decisions at all slots and the residual
test.** -/
theorem dirApprox_accepted_iff :
    (dirApproxCoarsePotential P hJ hNv s h z sd score).accepted = true ↔
      (∀ σ : DirApproxSlot P, dirApproxDecision P hJ s h score z sd σ = true) ∧
        dirApproxResidualDecision P hJ hNv s h score z sd = true := by
  rw [dirApprox_forall_decision_iff, dirApproxCoarsePotential_accepted_eq]
  have hloop := dirApprox_loopPotential_spec P hJ s h score z sd P.K 0
  have h0 : dirApproxVStoredBefore P hJ s h score z sd 0 = none := rfl
  rw [h0] at hloop
  simp only [zero_add, Nat.zero_le, true_imp_iff] at hloop
  have e1 : dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run =
      dirApproxVCache P s score z sd := rfl
  have e2 : Tests.cachedEulerPoint z (dirApproxVCache P s score z sd) (Real.exp (3 * h)) =
      dirApproxVEulerPoint P s h score z sd := rfl
  simp only [e1, e2]
  obtain ⟨hl1, hl2⟩ := hloop
  simp only [dirApproxDecision, dirApproxResidualDecision, dirApproxVResidualStat, dirApproxVStart,
    dirApproxVEulerStat, dirApproxVEuler, dirApproxVMixed]
  by_cases a0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κmom P.L = true <;>
  by_cases a1 : approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
      (approxCovarianceRecordOf score (s + 3 * h) P.a (dirApproxVEulerPoint P s h score z sd) P.Jcov
        sd.eulerCov).run) P.κmom P.L = true <;>
  by_cases a3 : approxAccepts (approxMixedRecordOf score s z (dirApproxVCache P s score z sd)
      (Real.exp (3 * h)) P.a sd.mixed).statistic P.κmix P.ℓmix = true <;>
  by_cases a4 : (dirApproxLoopPotential P hJ s h z (dirApproxVCache P s score z sd) sd score P.K 0
      none).1 = true <;>
  simp_all
  intro _
  exact hl1

/-- On the event that all three prefix tests accept, the prefix record of the actual program is the
unconditional chain. -/
theorem dirApprox_prefixPotential_ready
    (h0 : dirApproxDecision P hJ s h score z sd .startCov = true)
    (h1 : dirApproxDecision P hJ s h score z sd .eulerCov = true)
    (h2 : dirApproxDecision P hJ s h score z sd .mixed = true) :
    dirApproxPrefixPotential P s h z sd score =
      .ready (dirApproxVStart P s score z sd) (dirApproxVEuler P s h score z sd)
        (dirApproxVMixed P s h score z sd) := by
  simp only [dirApproxDecision, dirApproxVStart, dirApproxVEulerStat, dirApproxVEuler,
    dirApproxVEulerPoint, dirApproxVCache, dirApproxVMixed] at h0 h1 h2 ⊢
  simp only [dirApproxPrefixPotential]
  simp [h0, h1, h2]

/-- On the event that all decisions are `true`, the stored curve of the actual coarse step is the stored curve
`Z^{[K_Pic]}` of the unconditional chain. -/
theorem dirApprox_stored_eq
    (hall : ∀ σ : DirApproxSlot P, dirApproxDecision P hJ s h score z sd σ = true) :
    (dirApproxCoarsePotential P hJ hNv s h z sd score).stored =
      dirApproxVStoredBefore P hJ s h score z sd P.K := by
  obtain ⟨⟨a0, a1, a2⟩, haux⟩ := (dirApprox_forall_decision_iff P hJ s h score z sd).1 hall
  have hloop := dirApprox_loopPotential_spec P hJ s h score z sd P.K 0
  have h0 : dirApproxVStoredBefore P hJ s h score z sd 0 = none := rfl
  rw [h0] at hloop
  simp only [zero_add, Nat.zero_le, true_imp_iff] at hloop
  have hl1 := hloop.1.2 (fun k hk p => haux k hk p)
  have hl2 := hloop.2 hl1
  rw [dirApproxCoarsePotential_stored_eq]
  have e1 : dirApproxFirstProbe (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run =
      dirApproxVCache P s score z sd := rfl
  have e2 : Tests.cachedEulerPoint z (dirApproxVCache P s score z sd) (Real.exp (3 * h)) =
      dirApproxVEulerPoint P s h score z sd := rfl
  simp only [e1, e2]
  simp only [dirApproxDecision, dirApproxVStart, dirApproxVEulerStat, dirApproxVEuler,
    dirApproxVMixed] at a0 a1 a2
  simp [a0, a1, a2, hl2]

end Actual

end SqrtDiffusion.Algorithm.Execution
