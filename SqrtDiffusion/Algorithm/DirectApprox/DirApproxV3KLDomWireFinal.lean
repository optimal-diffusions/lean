import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireMain

/-!
# Wiring the domination of the query law into the v3 KL assembly: `hdomW` and `hEval`

`docs/implementation/T5-v3-dom-wire.md`, Sections 2-3.

* `dirKL_hdomW_of_comparison`: `hdomW` of `dirKL_probGood_compl_le(_split)` (hence `hdom` for every slot but the last Euler slot, `dirKLGood_hdomW_of_hdom`)
  for **every** evaluation, from the exact-score comparison `hnom`, the displacement of the later computed points, the margins and the retention clause
  `hRetAll` of the own draws;
* `dirKLRetOwnAll`, `dirKL_retOwnAll_compl_le`: the canonical retention clause of all own draws and the mass of its complement,
  `card(Eval) · μ(univ) e^{-L/(2c)}` (the per-evaluation density-ratio part `hEval`);
* `dirKL_hEval_of_canonical`: `hEval` of `dirKL_probGood_compl_le_split` for `RetAll = RetKL ∩ dirKLRetOwnAll`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Final

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams) (d1 : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- The trace budgets of the retained-point conditions are non-negative. -/
theorem dirKLRetConsts_trace_nonneg (Num : DirKLGoodNum h d1 Ec k kn kv) (hcfpos : 0 < k.cf) (hcspos : 0 < k.cs)
    (ha0 : 0 ≤ P.a) (hKs0 : 0 ≤ k.Ks) (dlate : DirApproxV3KLEval P → ℝ) (e : DirApproxV3KLEval P) :
    0 ≤ (dirKLRetConsts P h k Ec d1 dlate e).2.2 := by
  obtain ⟨σ, i⟩ := e
  have hd1 := Num.hd1
  cases σ with
  | cache => exact le_rfl
  | startCov => exact mul_nonneg ha0 (div_nonneg hKs0 hcspos.le)
  | eulerCov l => exact mul_nonneg ha0 (div_nonneg (by linarith) hcfpos.le)
  | node kk i' j => exact mul_nonneg ha0 (div_nonneg (by linarith) hcfpos.le)
  | auxCov kk p => exact mul_nonneg ha0 (div_nonneg (by linarith) hcfpos.le)
  | validation i' j => exact mul_nonneg ha0 (div_nonneg (by linarith) hcfpos.le)

/-- **`hdomW` for every evaluation of the forward KL program** (see the module documentation and `docs/implementation/T5-v3-dom-wire.md`, Section 3 for the
hypothesis table).  The conclusion is the hypothesis `hdomW` of `dirKL_probGood_compl_le` with `C_dom = C_d`. -/
theorem dirKL_hdomW_of_comparison (hscore : Measurable (Function.uncurry score)) (μ : Measure E) [IsFiniteMeasure μ]
    (hmu : μ ≤ Channel.outputLaw prior s) (Num : DirKLGoodNum h d1 Ec k kn kv) (hh0 : 0 < h)
    (hcfpos : 0 < k.cf) (hcspos : 0 < k.cs) (ha : 0 < P.a) (hEc0 : 0 ≤ Ec) (hKs0 : 0 ≤ k.Ks)
    (RetAll : Set Ω) (L c Cd : ℝ) (hL : 0 < L) (hc : 0 < c) (hCd1 : 1 ≤ Cd)
    (T : DirApproxV3KLEval P → E → E) (hT : ∀ e, Measurable (T e))
    (hTstart : ∀ e : DirApproxV3KLEval P, e.1 = .startCov → T e = id)
    (hTeuler : ∀ (l : Fin (P.J + 1)) (i : Fin (dirApproxV3KLEvalCount P (.eulerCov l))),
      T ⟨.eulerCov l, i⟩ = Posterior.eulerMap prior s (Real.log (dirApproxV3KLScale P h l.succ)))
    (S : DirApproxV3KLEval P → Set E) (hS : ∀ e, MeasurableSet (S e))
    (C0 : DirApproxV3KLEval P → ℝ) (hC0 : ∀ e, 0 ≤ C0 e)
    (hnom : ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache → (μ.restrict (S e)).map (T e) ≤
      ENNReal.ofReal (C0 e) • Channel.outputLaw prior (dirApproxV3KLSlotTime P hJ hNv s h e.1))
    (hqS : ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      ∀ q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e, q.1 ∈ S e)
    (dlate δx : DirApproxV3KLEval P → ℝ)
    (hdisp : ∀ e : DirApproxV3KLEval P, DirKLIsLate P e.1 →
      ∀ q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e,
        ‖dirKLEvalNominal P hJ hNv s h score e q - T e q.1‖ ≤ dlate e)
    (hx : ∀ e : DirApproxV3KLEval P, DirKLIsLate P e.1 →
      ∀ q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e,
        ‖T e q.1 - (q.1 + (Real.exp (dirApproxV3KLSlotTime P hJ hNv s h e.1 - s) - 1) •
          Channel.posteriorMean prior s q.1)‖ ≤ δx e)
    (hδx : ∀ e : DirApproxV3KLEval P, DirKLIsLate P e.1 → δx e ≤ 1)
    (hRetAll : ∀ q ∈ RetAll, ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      DirKLRetOwn prior P hJ hNv s h score (T e) L c e q)
    (hmargin : ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      ((dirKLRetConsts P h k Ec d1 dlate e).1 / Real.sqrt P.a +
        Real.sqrt P.a * (dirKLRetConsts P h k Ec d1 dlate e).2.1) ^ 2 ≤ c / L)
    (hCdom : ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      C0 e * Real.exp (1 + c / (2 * L) + (dirKLRetConsts P h k Ec d1 dlate e).2.2 / 2) ≤ Cd) :
    ∀ e : DirApproxV3KLEval P,
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw P ι))
        (dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e)
        (dirKLAsmEvalQuery P hJ hNv s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e) := by
  intro e
  by_cases he : e.1 = .cache
  · obtain ⟨σ, i⟩ := e
    change σ = .cache at he
    subst he
    have hmap : (μ.prod (dirApproxV3KLSeedLaw P ι)).map (fun q : Ω => q.1) ≤ Channel.outputLaw prior s := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
      exact hmu
    have h1 := cache_domination prior (μ.prod (dirApproxV3KLSeedLaw P ι))
      (dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll ⟨.cache, i⟩) (fun q : Ω => q.1) measurable_fst s hmap
    have hq : dirKLAsmEvalQuery P hJ hNv s h score ⟨.cache, i⟩ = fun q : Ω => q.1 := rfl
    have ht : dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) ⟨.cache, i⟩ = s := by
      simp [dirApproxV3KLEvalTime, dirApproxV3KLSlotTime]
    rw [hq, ht]
    exact restrictedQueryLaw_le_of_le_const _ _ _ _ h1 (ENNReal.one_le_ofReal.mpr hCd1)
  · have hEvalT : dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e =
        dirApproxV3KLSlotTime P hJ hNv s h e.1 + Real.log (Oracle.queryScale P.a) := by
      simp [dirApproxV3KLEvalTime, he]
    rw [hEvalT]
    have hT0 := dirKLRetConsts_trace_nonneg P h k kn kv Ec d1 Num hcfpos hcspos ha.le hKs0 dlate e
    have key := dirKL_eval_domination prior P hJ hNv s h score hscore μ e he ha L c (C0 e)
      (dirKLRetConsts P h k Ec d1 dlate e).2.2 (dirKLRetConsts P h k Ec d1 dlate e).1
      (dirKLRetConsts P h k Ec d1 dlate e).2.1 hL hc (hC0 e) hT0 (hS e) (hT e) (hnom e he) (hmargin e he)
      (dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e)
      (fun q hq => ⟨dirKL_retpt_all prior P hJ hNv s h score k kn kv Ec kl d1 Num hh0 hcfpos hcspos ha.le hEc0 RetAll T
        hTstart hTeuler S dlate δx hqS hdisp hx hδx e he q hq, hRetAll q hq.2 e he⟩)
    exact restrictedQueryLaw_le_of_le_const _ _ _ _ key (ENNReal.ofReal_le_ofReal (hCdom e he))

end Final

end SqrtDiffusion.Algorithm.DirectApprox
