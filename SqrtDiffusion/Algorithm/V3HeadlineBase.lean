import SqrtDiffusion.Algorithm.V3KLFinal

/-!
# The headline results: the table, the absolute constants, the sampler and its termination statement

`docs/implementation/V3-headline.md`.  This module fixes the objects that the existential statements of `V3HeadlineMain`
(`thm:main`, `cor:sqrt`) and `V3HeadlineKL` (`thm:kl`) talk about.

* `theTable : EarlyChoiceV3B` is `EarlyChoiceV3B.ofEarly earlyChoice64`: the chosen table of the absolute constants of the document.
  The concrete v3 sampler (`corrKc` as corrector) is built from a table, so the quantifier `∃ T` of the headline statements
  ranges over tables, and `theTable` is the witness.
* The constants of the headline bounds (`C = 5 + 4 C_B`, `𝗯 = bexp`, `𝗰 = cexp`, `𝗰_KL = C_{𝔏₂} k + 4`, `k = kexp`) are functions of the table
  only.  `cexp_indep`, `kexp_indep` (both `rfl`) show that `cexp`/`kexp`, which are defined through the schedule data, do not depend on
  the problem data; `cAbs`, `kAbs` are the data-free values (evaluated at the fixed reference data `refData`).
* `samplerOutput` is the output law of the implementation (the history law of `kap … false` with the corrector `corrKc`, mapped by
  `outFun`), stated for a jointly measurable score `hscore` instead of instance arguments.
* `TerminatesWithin` is the termination statement of `main_theorem_v3_wired_with_cap`: after `nMax` rounds the loop is in phase 4,
  and the number of score evaluations `execCalls` (the lengths of the score program traces of the predictor and tests, and of the
  corrector programs `corrCP`, whose kernel is `corrKc`) is at most `N`; for every `IsChain` record sequence and every corrector
  randomness, and almost surely under the law `implLaw` of the implementation.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024

noncomputable section
namespace SqrtDiffusion.Algorithm.V3Headline

open MeasureTheory ProbabilityTheory
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Parameters.V3Arith SqrtDiffusion.Algorithm
  SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
  SqrtDiffusion.Algorithm.V3KL

/-- **The chosen table** of the absolute constants: `EarlyChoiceV3B.ofEarly earlyChoice64`. -/
def theTable : EarlyChoiceV3B := EarlyChoiceV3B.ofEarly earlyChoice64

/-- A fixed reference problem data (`d = 2`, `δ = 1`, `ξ = 1/8`, `d⋆ = 1`), used only to evaluate the data-free constants. -/
def refData : ProblemData where
  d := 2
  delta := 1
  xi := 1 / 8
  dstar := 1
  two_le_d := le_rfl
  delta_pos := one_pos
  delta_le_one := le_rfl
  xi_pos := by norm_num
  xi_lt_quarter := by norm_num
  one_le_dstar := le_rfl
  dstar_le_d := by norm_num

/-- The reference schedule `n₀ = 1` for the reference data. -/
def refSched (T : EarlyChoiceV3B) : ReferenceSchedule T.c refData where
  n0 := 1
  sqrt_dstar_le := by simp [refData]
  n0_le_dstar := by simp [refData]

/-- The exponent `𝖼` of `thm:main`, as a function of the table only (the value of `cexp` at the reference data). -/
def cAbs (T : EarlyChoiceV3B) : ℕ := cexp T.toEarlyChoiceV3 refData (refSched T)

/-- The exponent `k` of `Λ = 𝔏₂^k` in `thm:kl`, as a function of the table only. -/
def kAbs (T : EarlyChoiceV3B) : ℕ := kexp T.toEarlyChoiceV3 refData (refSched T)

/-- **`𝖼 = cexp` does not depend on the problem data or on the schedule.** -/
theorem cexp_indep (T : EarlyChoiceV3B) (data data' : ProblemData) (sched : ReferenceSchedule T.c data)
    (sched' : ReferenceSchedule T.c data') :
    cexp T.toEarlyChoiceV3 data sched = cexp T.toEarlyChoiceV3 data' sched' := rfl

/-- **`k = kexp` does not depend on the problem data or on the schedule.** -/
theorem kexp_indep (T : EarlyChoiceV3B) (data data' : ProblemData) (sched : ReferenceSchedule T.c data)
    (sched' : ReferenceSchedule T.c data') :
    kexp T.toEarlyChoiceV3 data sched = kexp T.toEarlyChoiceV3 data' sched' := rfl

theorem cexp_eq_cAbs (T : EarlyChoiceV3B) (data : ProblemData) (sched : ReferenceSchedule T.c data) :
    cexp T.toEarlyChoiceV3 data sched = cAbs T := rfl

theorem kexp_eq_kAbs (T : EarlyChoiceV3B) (data : ProblemData) (sched : ReferenceSchedule T.c data) :
    kexp T.toEarlyChoiceV3 data sched = kAbs T := rfl

/-- `𝖼 > 0`. -/
theorem cAbs_pos (T : EarlyChoiceV3B) : 0 < cAbs T := by
  unfold cAbs cexp
  have h1 := T.c.one_le_CL2
  have h2 : 0 < V3GridCountSchedule.CW0 T.c := by
    unfold V3GridCountSchedule.CW0
    omega
  have h3 : 0 < ⌈T.c.CL1⌉₊ + 1 := Nat.succ_pos _
  positivity

/-- `𝖻 = bexp > 0`. -/
theorem bexp_pos (T : EarlyChoiceV3B) : 0 < T.bexp := T.one_le_bexp

/-- `C_B ≥ 1`, hence `C = 5 + 4 C_B ≥ 9`. -/
theorem mainConst_ge (T : EarlyChoiceV3B) : 9 ≤ 5 + 4 * T.CB := by
  have := T.one_le_CB
  linarith

/-- `L_0 = log(d/(√δ ξ))` of the data is the `𝔏₀` of every schedule. -/
def L0 (data : ProblemData) : ℝ := Real.log (data.d / (Real.sqrt data.delta * data.xi))

theorem L0_eq {T : EarlyChoiceV3B} {data : ProblemData} (sched : ReferenceSchedule T.c data) :
    sched.common.L0 = L0 data := rfl

theorem one_lt_L0 {T : EarlyChoiceV3B} {data : ProblemData} (sched : ReferenceSchedule T.c data) :
    1 < L0 data := sched.common.one_lt_L0

section Sampler

variable (T : EarlyChoiceV3B) (data : ProblemData) (sched : ReferenceSchedule T.c data)
  (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
  (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
  (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))

include hmem hm in
/-- The standing hypotheses `SamplerHyp` from the finite second moment of the prior and the joint measurability of the score. -/
theorem samplerHyp_of (hscore : Measurable (Function.uncurry score)) :
    SamplerHyp (T.S data sched) prior score :=
  ⟨((lintegral_sq_le prior hmem _ hm).trans_lt ENNReal.ofReal_lt_top).ne, hscore⟩

/-- **The output law of the implementation** `π̂`: the concrete v3 sampler of the table `T` (adaptive loop on the nested grid,
predictor and tests of the T5 layer, concrete corrector `corrKc`, default output after halting), with cap `N` on the number of score
evaluations, initialized from `N(0, I)`: the law of the output of the last round of the history law `kap … false`. -/
def samplerOutput (hscore : Measurable (Function.uncurry score)) (N : ℕ) : Measure (Pt (T.S data sched)) :=
  (finiteHistoryLaw (X := fun _ : ℕ => Rec (T.S data sched)) (mu0 (T.S data sched))
    (kap (T.S data sched) prior score N (v3TF T.toEarlyChoiceV3 data sched prior (lintegral_sq_le prior hmem _ hm))
      (corrKc T.toEarlyChoiceV3A data sched score) false)
    (nMax (T.S data sched))).map (outFun (nMax (T.S data sched)))

include hmem hm in
/-- The output law of the implementation is a probability measure. -/
instance samplerOutput_isProbabilityMeasure (hscore : Measurable (Function.uncurry score)) (N : ℕ) :
    IsProbabilityMeasure (samplerOutput T data sched prior hmem hm score hscore N) := by
  have := samplerHyp_of T data sched prior hmem hm score hscore
  have : ScoreMeasurable (T.S data sched) score := ⟨hscore⟩
  unfold samplerOutput
  infer_instance

/-- **The target** `π_δ = law(X₀ + √δ G)`. -/
abbrev piDelta : Measure (Pt (T.S data sched)) :=
  (prior.prod (stdGaussian (Pt (T.S data sched)))).map (fun q => q.1 + Real.sqrt data.delta • q.2)

/-- **Termination within the cap** `N`: for every sequence of records that follows the rules of the loop (`IsChain`, which holds
almost surely under the law of the implementation) the loop is in phase 4 (done) after `nMax` rounds, and for every internal
randomness `ω` of the corrector programs the number of score evaluations (`execCalls`) is at most `N`; and the same holds almost
surely under `implLaw`, the law of the recorded history of the implementation. -/
def TerminatesWithin (hscore : Measurable (Function.uncurry score)) (N : ℕ) : Prop :=
  (∀ (n : ℕ) (r : ℕ → Rec (T.S data sched)),
      IsChain prior score N n (fun i => (r i).erase) →
        (∀ i, nMax (T.S data sched) ≤ i → i ≤ n → (r i).phase = 4) ∧
        ∀ (ω : ℕ → (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore).Ω) (i : ℕ),
          1 ≤ i → i ≤ n →
          execCalls score N (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore) r ω i ≤ N) ∧
    (∀ᵐ x ∂(implLaw prior score N (v3TF T.toEarlyChoiceV3 data sched prior (lintegral_sq_le prior hmem _ hm))
        (corrKc T.toEarlyChoiceV3A data sched score)),
      (rr x (nMax (T.S data sched))).phase = 4 ∧
        ∀ ω : ℕ → (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore).Ω,
          execCalls score N (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore) (rr x) ω
            (nMax (T.S data sched)) ≤ N)

end Sampler

end SqrtDiffusion.Algorithm.V3Headline
