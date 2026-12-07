import SqrtDiffusion.Algorithm.V3SamplerFinal
import SqrtDiffusion.Algorithm.V3SamplerCapCount

/-! # `thm:main` with termination and the cap `N` for the concrete v3 sampler

`docs/implementation/V3-cap.md`; `top_down_proof.tex`, Theorem `thm:main`: *Algorithm `alg:sampler` terminates on every
execution after at most `N` score evaluations, and its output law satisfies `eq:tv-bound`.*

* `execCalls_le_cap`: on every `StepRel`-consistent record sequence (`IsChain` of the erased records) (`IsChain` of the erased records) and every internal
  randomness of the corrector calls, the number of score evaluations through round `i` is at most `A_loc · Q ≤ N`
  (`execCalls_le_reserved`, the budget rule `IsChain.budget`);
* `terminates_of_isChain`: on every such sequence the loop has ended after `2 |potential| + 4 = nMax S` rounds;
* `ae_cap`: the recorded history of the implementation law `implLaw` satisfies both almost surely;
* `main_theorem_v3_with_cap`: `main_theorem_v3` for the corrector kernel family `Kc = cp.kernel` of a `CorrectorProgs`
  (at most `B` evaluations per corrector call) with the hypothesis `256 C₀⁴ 𝔏₂ + B ≤ A_loc` (the document: *at most `A_loc`
  for `C_loc` large*), together with the three statements above.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Parameters.V3Arith SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
  SqrtDiffusion.Algorithm.Execution

section Cap

variable {S : DirApproxSchedData} {prior : Measure (Pt S)} [IsProbabilityMeasure prior] {score : ℝ → Pt S → Pt S}
  {N : ℕ} {B : ℕ} {cp : CorrectorProgs S score B}

/-- The per-step bound: a predictor-and-tests round and the corrector call of the same step make at most `A_loc`
evaluations (the hypothesis `256 C₀⁴ 𝔏₂ + B ≤ A_loc`: *`A_loc` for `C_loc` large*). -/
theorem step_calls_le (hAloc : 256 * S.c.C0 ^ 4 * S.L2 + (B : ℝ) ≤ S.sched.common.localAllowance)
    (c : Item) (z : Pt S) (sd : Seeds S) :
    (itemCalls S score c z sd : ℝ) + B ≤ S.sched.common.localAllowance := by
  have := itemCalls_le score c z sd
  linarith

/-- **The evaluations of an execution are at most the reserved allowance `A_loc · Q`, hence at most `N`.** -/
theorem execCalls_le_reserved (hAloc : 256 * S.c.C0 ^ 4 * S.L2 + (B : ℝ) ≤ S.sched.common.localAllowance)
    {n : ℕ} {r : ℕ → Rec S} (h : IsChain prior score N n (fun i => (r i).erase)) (ω : ℕ → cp.Ω) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i ≤ n) :
    (execCalls score N cp r ω i : ℝ) ≤ S.sched.common.localAllowance * ((r i).Q : ℝ) := by
  have := execCalls_inv (cp := cp) (step_calls_le hAloc) rfl h ω h1 hi
  have h0 : (0 : ℝ) ≤ if (r i).phase = 2 then (B : ℝ) else 0 := by split_ifs <;> simp
  linarith

/-- **At most `N` score evaluations on every execution** (`top_down_proof.tex`, *Termination and the cap*): `𝒬` bounds the
number of score evaluations and never exceeds `N`. -/
theorem execCalls_le_cap (hAloc : 256 * S.c.C0 ^ 4 * S.L2 + (B : ℝ) ≤ S.sched.common.localAllowance)
    {n : ℕ} {r : ℕ → Rec S} (h : IsChain prior score N n (fun i => (r i).erase)) (ω : ℕ → cp.Ω) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i ≤ n) : execCalls score N cp r ω i ≤ N := by
  have h2 := execCalls_le_reserved hAloc h ω h1 hi
  have h3 := h.budget h1 hi
  have : (execCalls score N cp r ω i : ℝ) ≤ N := h2.trans h3
  exact_mod_cast this

/-- **Termination on every execution**: after `2 |potential| + 4` rounds the loop has ended (phase `4`). -/
theorem terminates_of_isChain {n : ℕ} {r : ℕ → Rec S} (h : IsChain prior score N n (fun i => (r i).erase)) {i : ℕ}
    (hi : nMax S ≤ i) (hin : i ≤ n) : (r i).phase = 4 :=
  IsChain.phase_end h hi hin

end Cap

section Final

variable (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- **`thm:main` with termination and the cap `N` for the concrete v3 sampler.**  The corrector is a family of score programs
`cp` with at most `B` evaluations per call and kernel `Kc = cp.kernel`; the hypothesis `hAloc` says that one local step
(`256 C₀⁴ 𝔏₂` evaluations of the predictor and tests, plus `B` of the corrector) fits in the allowance `A_loc`.  Conclusions:

1. `TV(π̂, π_δ) ≤ 5ξ + 4 B ε_sc + 3 n₀ L_c/N` (`main_theorem_v3`);
2. on every sequence of records of the implementation and every internal randomness of the corrector calls, the number of score
   evaluations is at most `N` (every prefix of rounds), and the loop has ended after `nMax` rounds;
3. the recorded history of the implementation satisfies the two statements of 2 almost surely (so the first two are
   statements about the same process). -/
theorem main_theorem_v3_with_cap
    (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) [SamplerHyp (T.S data sched) prior score]
    (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (N : ℕ) (hN : 1 ≤ N) (B : ℕ) (cp : CorrectorProgs (T.S data sched) score B)
    (hA : ClaimAHyp prior score (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) cp.kernel T.P.CA sched.eta
      (aLocOf T data sched))
    (hAloc : 256 * (T.S data sched).c.C0 ^ 4 * (T.S data sched).L2 + (B : ℝ) ≤
      (T.S data sched).sched.common.localAllowance) :
    totalVariationDistance
      ((finiteHistoryLaw (X := fun _ : ℕ => Rec (T.S data sched)) (mu0 (T.S data sched))
        (kap (T.S data sched) prior score N (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) cp.kernel false)
        (nMax (T.S data sched))).map (outFun (nMax (T.S data sched))))
      ((prior.prod (stdGaussian (Pt (T.S data sched)))).map
        (fun q => q.1 + Real.sqrt data.delta • q.2)) ≤
      5 * data.xi + 4 * (Bof T data sched * εsc) + 3 * (sched.n0 * Lc T data sched) / N ∧
    (∀ (n : ℕ) (r : ℕ → Rec (T.S data sched)),
      IsChain prior score N n (fun i => (r i).erase) →
        (∀ i, nMax (T.S data sched) ≤ i → i ≤ n → (r i).phase = 4) ∧
        ∀ (ω : ℕ → cp.Ω) (i : ℕ), 1 ≤ i → i ≤ n → execCalls score N cp r ω i ≤ N) ∧
    (∀ᵐ x ∂(implLaw prior score N (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) cp.kernel),
      (rr x (nMax (T.S data sched))).phase = 4 ∧
        ∀ ω : ℕ → cp.Ω, execCalls score N cp (rr x) ω (nMax (T.S data sched)) ≤ N) := by
  refine ⟨main_theorem_v3 T data sched prior hmem hm score εsc hεsc hass hdim N hN cp.kernel hA, ?_, ?_⟩
  · intro n r h
    exact ⟨fun i hi hin => terminates_of_isChain h hi hin,
      fun ω i h1 hi => execCalls_le_cap hAloc h ω h1 hi⟩
  · filter_upwards [ae_isChain_impl (prior := prior) (score := score) (N := N)
      (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) cp.kernel] with x hx
    exact ⟨terminates_of_isChain hx le_rfl le_rfl, fun ω =>
      execCalls_le_cap hAloc hx ω (by unfold nMax; omega) le_rfl⟩

end Final

end SqrtDiffusion.Algorithm.V3Sampler
