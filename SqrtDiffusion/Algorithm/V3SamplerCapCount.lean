import SqrtDiffusion.Algorithm.V3SamplerCapChain
import SqrtDiffusion.Parameters.DirApproxV3KLSchedArith
import SqrtDiffusion.Algorithm.Execution.BoundedScoreExecution

/-! # Score evaluations of the implementation and the cap `N`

`docs/implementation/V3-cap.md`; `top_down_proof.tex`, paragraph *Termination and the cap* (proof of `thm:main`).

**Evaluation model.**  The recorded history of the implementation (`Rec S`, `V3SamplerDef`) does not contain the score
evaluations.  We use the `ScoreProgram` framework of the repository:

* a predictor-and-tests round executing a coarse interval `p` from the state `z` with the seeds `sd` is the program
  `dirApproxV3KLCoarseProgram` of T5; its number of score evaluations is the length of the raw-event trace of
  `ScoreProgram.run score` (`coarseCalls`); the accept decision of the sampler is the output of this very program run
  (`accDec_eq_run`) and the number of evaluations equals the count `dirApproxV3KLCoarsePotential.count` of the denotation
  (`coarseCalls_eq_count`);
* a boundary interval executes the cached evaluation `dirApproxV3CacheProgram` (one score evaluation, `bndCalls`);
* a corrector round runs a score program with internal randomness, not recorded (the document: *the internal variables of
  corrector calls are not recorded*).  `CorrectorProgs S score B` bundles such a family: a probability space `(Ω, ν)`, programs
  `prog c (z, sd) ω` with `CallsAtMost B` on every raw-reply path (the clause of Claim A: *the corrector uses at most `𝔏₁^C`
  score evaluations*, with `B` a free bound), and the corrector kernel `kernel c (z, sd) = law of the output` (`kernel_apply`).

An *execution* is a recorded history `r` together with the internal randomness `ω i ∈ Ω` of the corrector call of round `i`.
`execCalls r ω n` is the total number of score evaluations of the rounds `1, …, n - 1`: for each executed predictor round the
length of the trace of its program, for each corrector round (phase `2`) the length of the trace of its program at `ω i`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Algorithm.Execution
  SqrtDiffusion.Algorithm.Execution.ScoreProgram

variable {S : DirApproxSchedData}

/-! ### Evaluations of the predictor-and-tests round -/

section Calls

variable (S)

/-- The program of the coarse predictor-and-tests step on the potential interval `p` from the state `z` with the seeds `sd`. -/
def coarseProg (p : Σ _ : ℕ, ℕ) (z : Pt S) (sd : Seeds S) :
    ScoreProgram (Fin S.data.d) (DirApproxV3KLCoarseResult (schedParams S ((Gr S).mesh p.1)) (Fin S.data.d)) :=
  dirApproxV3KLCoarseProgram (schedParams S ((Gr S).mesh p.1)) (schedParams_two_le_J S ((Gr S).mesh p.1))
    (schedParams_Nval_pos S ((Gr S).mesh p.1)) ((Gr S).start p) ((Gr S).mesh p.1) z
    (dirApproxV3KLToSeeds (seedAt S sd p))

/-- The number of score evaluations of the coarse step: the length of the raw-event trace of the program run. -/
def coarseCalls (score : ℝ → Pt S → Pt S) (p : Σ _ : ℕ, ℕ) (z : Pt S) (sd : Seeds S) : ℕ :=
  (run score (coarseProg S p z sd)).2.length

/-- The number of score evaluations of the boundary step on the boundary interval `b`: the cached evaluation. -/
def bndCalls (score : ℝ → Pt S → Pt S) (b : ℕ) (z : Pt S) : ℕ :=
  (run score (dirApproxV3CacheProgram (ι := Fin S.data.d) ((Gr S).boundaryPiece b).left z)).2.length

/-- The number of score evaluations of the predictor-and-tests round executing the item `c` (boundary item: the cached
evaluation; otherwise the coarse step), as in `readyG`. -/
def itemCalls (score : ℝ → Pt S → Pt S) (c : Item) (z : Pt S) (sd : Seeds S) : ℕ :=
  if c.1 = 1 then bndCalls S score c.2.1 z else coarseCalls S score (Item.toCoarse c) z sd

variable {S}
variable (score : ℝ → Pt S → Pt S)

/-- The accept decision of the sampler is the output of the program run. -/
theorem accDec_eq_run (p : Σ _ : ℕ, ℕ) (z : Pt S) (sd : Seeds S) :
    accDec S score p z sd = (run score (coarseProg S p z sd)).1.accepted := by
  unfold coarseProg
  rw [run_dirApproxV3KLCoarseProgram _ _ _ _ _ _ _ score (S.prec_pos _)]
  rfl

/-- The number of evaluations of the program run is the count of the denotation. -/
theorem coarseCalls_eq_count (p : Σ _ : ℕ, ℕ) (z : Pt S) (sd : Seeds S) :
    coarseCalls S score p z sd =
      (dirApproxV3KLCoarsePotential (schedParams S ((Gr S).mesh p.1)) (schedParams_two_le_J S _)
        (schedParams_Nval_pos S _) ((Gr S).start p) ((Gr S).mesh p.1) z (dirApproxV3KLToSeeds (seedAt S sd p))
        score).count := by
  unfold coarseCalls coarseProg
  rw [run_dirApproxV3KLCoarseProgram _ _ _ _ _ _ _ score (S.prec_pos _)]
  exact dirApproxV3KLCoarseEvents_length _ _ _ _ _ _ _ score (S.prec_pos _)

/-- **A coarse step makes at most the allowance** `dirApproxV3KLCoarseAllowance`, on every execution. -/
theorem coarseCalls_le (p : Σ _ : ℕ, ℕ) (z : Pt S) (sd : Seeds S) :
    coarseCalls S score p z sd ≤ dirApproxV3KLCoarseAllowance (schedParams S ((Gr S).mesh p.1)) :=
  (dirApproxV3KLCoarseProgram_atMost _ _ _ _ _ _ _).run_length score

/-- The allowance of the coarse step is the evaluation count `dirApproxV3KLEvalTotal` of the schedule. -/
theorem coarseAllowance_eq (h : ℝ) :
    dirApproxV3KLCoarseAllowance (schedParams S h) = dirApproxV3KLEvalTotal S.J S.J S.J (S.Jval - 1) := rfl

/-- The coarse step makes at most `256 C₀⁴ 𝔏₂` evaluations (the exact allowance of the parameters of the schedule). -/
theorem coarseCalls_le_L2 (p : Σ _ : ℕ, ℕ) (z : Pt S) (sd : Seeds S) :
    (coarseCalls S score p z sd : ℝ) ≤ 256 * S.c.C0 ^ 4 * S.L2 := by
  refine le_trans ?_ S.dirApproxV3KLEvalTotal_le_L2
  have := coarseCalls_le score p z sd
  rw [coarseAllowance_eq] at this
  exact_mod_cast this

/-- The boundary step makes exactly one evaluation. -/
theorem bndCalls_eq (b : ℕ) (z : Pt S) : bndCalls S score b z = 1 := by
  unfold bndCalls
  exact (dirApproxV3CacheProgram_exactCalls _ _).run_length score

/-- **One predictor-and-tests round makes at most `256 C₀⁴ 𝔏₂` evaluations** (the first factors of `A_loc`: the cached
evaluation, `2 J_cov` evaluations at each of the `J + 2` points of the covariance and Euler tests, `J²` nodal and `4 J² J_cov`
auxiliary evaluations per Picard update, `J J_val` validation evaluations). -/
theorem itemCalls_le (c : Item) (z : Pt S) (sd : Seeds S) :
    (itemCalls S score c z sd : ℝ) ≤ 256 * S.c.C0 ^ 4 * S.L2 := by
  unfold itemCalls
  by_cases h : c.1 = 1
  · simp only [h, ↓reduceIte, bndCalls_eq]
    have h1 : (1 : ℝ) ≤ S.c.C0 := S.c.one_le_C0
    have h2 : (1 : ℝ) ≤ S.L2 := S.L2_ge_one
    have h3 : (1 : ℝ) ≤ S.c.C0 ^ 4 := one_le_pow₀ h1
    push_cast
    nlinarith
  · simp only [h, ↓reduceIte]
    exact coarseCalls_le_L2 score _ z sd

end Calls

/-! ### The corrector as a family of score programs -/

/-- **A corrector given by score programs with internal randomness**: for the item `c`, the starting state `z` and the seeds
`sd` of the predictor and tests, the program `prog c (z, sd) ω` is run with the internal randomness `ω ∼ ν`; the corrector
uses at most `B` score evaluations on every raw-reply path (the clause of Claim A: *the corrector uses at most `𝔏₁^C` score
evaluations*). -/
structure CorrectorProgs (S : DirApproxSchedData) (score : ℝ → Pt S → Pt S) (B : ℕ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  ν : Measure Ω
  [hν : IsProbabilityMeasure ν]
  prog : Item → Pt S × Seeds S → Ω → ScoreProgram (Fin S.data.d) (Pt S)
  measurable_out : ∀ c, Measurable (fun p : (Pt S × Seeds S) × Ω => (run score (prog c p.1 p.2)).1)
  calls_le : ∀ c a ω, CallsAtMost B (prog c a ω)

attribute [instance] CorrectorProgs.mΩ CorrectorProgs.hν

namespace CorrectorProgs

variable {score : ℝ → Pt S → Pt S} {B : ℕ} (cp : CorrectorProgs S score B)

/-- The corrector kernel `Kc c (z, sd)`: the law of the output of the program under the internal randomness. -/
def kernel (c : Item) : Kernel (Pt S × Seeds S) (Pt S) :=
  drawThen (Kernel.const (Pt S × Seeds S) cp.ν) (fun a ω => (run score (cp.prog c a ω)).1)

instance (c : Item) : IsMarkovKernel (cp.kernel c) :=
  drawThen_markov _ _ (cp.measurable_out c)

theorem kernel_apply (c : Item) (a : Pt S × Seeds S) :
    cp.kernel c a = cp.ν.map (fun ω => (run score (cp.prog c a ω)).1) := by
  unfold kernel
  rw [drawThen_apply _ _ (cp.measurable_out c), Kernel.const_apply]

/-- The number of score evaluations of the corrector call from `(z, sd)` with the internal randomness `ω`. -/
def calls (c : Item) (a : Pt S × Seeds S) (ω : cp.Ω) : ℕ := (run score (cp.prog c a ω)).2.length

theorem calls_le_B (c : Item) (a : Pt S × Seeds S) (ω : cp.Ω) : cp.calls c a ω ≤ B :=
  (cp.calls_le c a ω).run_length score

end CorrectorProgs

/-! ### The evaluation count of an execution -/

section Exec

variable (score : ℝ → Pt S → Pt S) (N : ℕ) {B : ℕ} (cp : CorrectorProgs S score B)

/-- The score evaluations of the predictor-and-tests round `i` (an executed local step; zero for the other rounds). -/
def predCost (r : ℕ → Rec S) (i : ℕ) : ℕ :=
  if Exec (S := S) (N := N) r i then itemCalls S score (r i).cur (r i).z (r (i + 1)).sd else 0

/-- The score evaluations of the corrector call of round `i` (phase `2`), with internal randomness `ω i`. -/
def corrCost (r : ℕ → Rec S) (ω : ℕ → cp.Ω) (i : ℕ) : ℕ :=
  if (r i).phase = 2 then cp.calls (r i).cur ((r i).z, (r i).sd) (ω i) else 0

/-- **The number of score evaluations of the execution `(r, ω)` in the rounds `1, …, n - 1`.** -/
def execCalls (r : ℕ → Rec S) (ω : ℕ → cp.Ω) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 n, (predCost score N r i + corrCost score cp r ω i)

variable {score N cp}

theorem predCost_le {A : ℝ} (hstep : ∀ c z sd, (itemCalls S score c z sd : ℝ) + B ≤ A) (r : ℕ → Rec S) (i : ℕ) :
    (predCost score N r i : ℝ) + (if Exec (S := S) (N := N) r i then (B : ℝ) else 0) ≤
      if Exec (S := S) (N := N) r i then A else 0 := by
  unfold predCost
  by_cases hE : Exec (S := S) (N := N) r i
  · simp only [hE, ite_true]
    exact hstep _ _ _
  · simp [hE]

theorem corrCost_le (r : ℕ → Rec S) (ω : ℕ → cp.Ω) (i : ℕ) :
    (corrCost score cp r ω i : ℝ) ≤ if (r i).phase = 2 then (B : ℝ) else 0 := by
  unfold corrCost
  by_cases hp : (r i).phase = 2
  · simp only [hp, ite_true]
    exact_mod_cast cp.calls_le_B _ _ _
  · simp [hp]

/-- **Each step costs at most `A_loc` evaluations, amortized along the chain**: the evaluations of the rounds before `i`, plus
the corrector bound `B` if round `i` is a corrector round, are at most the reserved allowance `A · Q`. -/
theorem execCalls_inv {prior : Measure (Pt S)} [IsProbabilityMeasure prior] {A : ℝ} (hstep : ∀ c z sd, (itemCalls S score c z sd : ℝ) + B ≤ A)
    (hA : A = S.sched.common.localAllowance) {n : ℕ} {r : ℕ → Rec S}
    (h : IsChain prior score N n (fun i => (r i).erase)) (ω : ℕ → cp.Ω) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) :
    (execCalls score N cp r ω i : ℝ) + (if (r i).phase = 2 then (B : ℝ) else 0) ≤ A * ((r i).Q : ℝ) := by
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  subst hA
  revert hi
  induction i, h1 using Nat.le_induction with
  | base =>
    intro _
    have hq : (r 1).Q = 0 := by
      have := h.init
      exact congrArg Rec.Q this
    have hph : (r 1).phase = 1 := congrArg Rec.phase h.init
    simp [execCalls, hq, hph]
  | succ k hk ih =>
    intro hk1
    have ih := ih (by omega)
    have hI := h.inv_all hk (by omega)
    have hs := h.step k hk (by omega)
    have hQ := step_Q hs
    simp only [erase_Q, erase_phase, erase_cur] at hQ
    have hsum : execCalls score N cp r ω (k + 1) = execCalls score N cp r ω k + (predCost score N r k +
        corrCost score cp r ω k) := by
      unfold execCalls
      rw [Finset.sum_Ico_succ_top hk]
    rw [hsum]
    push_cast
    by_cases hE : Exec (S := S) (N := N) r k
    · have hE' : (r k).phase = 1 ∧ Item.valid S (r k).cur ∧ ¬ OutOfBudget S N (r k).Q := hE
      have hph : (r k).phase = 1 := hE.1
      have hq : (r (k + 1)).Q = (r k).Q + 1 := by
        simp [hQ, hE']
      have hc0 : corrCost score cp r ω k = 0 := by simp [corrCost, hph]
      have hp := predCost_le (N := N) hstep r k
      simp only [hE, ite_true] at hp
      have hn2 : (if (r (k + 1)).phase = 2 then (B : ℝ) else 0) ≤ B := by split_ifs <;> simp [hB0]
      have hih : (if (r k).phase = 2 then (B : ℝ) else 0) = 0 := by simp [hph]
      rw [hih] at ih
      rw [hq, hc0]
      push_cast
      linarith
    · have hE' : ¬ ((r k).phase = 1 ∧ Item.valid S (r k).cur ∧ ¬ OutOfBudget S N (r k).Q) := hE
      have hq : (r (k + 1)).Q = (r k).Q := by
        simp only [hQ, hE', ↓reduceIte, add_zero]
      have hp0 : predCost score N r k = 0 := by simp [predCost, hE]
      rw [hq, hp0]
      by_cases h2 : (r k).phase = 2
      · have hn : (r (k + 1)).phase ≠ 2 := by
          intro hc
          have := (step_corr hI hs (by simpa using hc)).1
          simp only [erase_phase] at this
          omega
        have hcc := corrCost_le (cp := cp) (B := B) r ω k
        simp only [h2, ite_true] at hcc ih
        simp only [hn, ite_false]
        push_cast
        linarith
      · have hn : (r (k + 1)).phase ≠ 2 := by
          intro hc
          have := step_corr hI hs (by simpa using hc)
          exact hE ⟨by simpa using this.1, by simpa using this.2.1, by simpa using this.2.2.1⟩
        have hc0 : corrCost score cp r ω k = 0 := by simp [corrCost, h2]
        simp only [h2, ite_false] at ih
        simp only [hn, ite_false]
        rw [hc0]
        push_cast
        linarith

end Exec

end SqrtDiffusion.Algorithm.V3Sampler
