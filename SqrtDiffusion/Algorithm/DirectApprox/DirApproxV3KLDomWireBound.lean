import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireFinal
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireRet

/-!
# Wiring the domination of the query law into the v3 KL assembly: the bound of `Goodᶜ ∩ Acc` with the domination derived

`docs/implementation/T5-v3-dom-wire.md`.  `dirKL_probGood_compl_le_wired` is `dirKL_probGood_compl_le_split` with `RetAll = RetKL ∩ dirKLRetOwnAll` (the
retention of the forward KL arrays and of every own draw), with

* `hdomW` replaced by the domination package of `dirKL_hdomW_of_comparison` (the exact-score comparison `hnom`, displacements, margins);
* `hEval` replaced by `dirKL_retOwnAll_compl_le`: `δEval = card(Eval) · μ(univ) e^{-L/(2c)}`.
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

section Bound

variable {ι : Type u} [Fintype ι]

/-- **The bound of `Goodᶜ ∩ Acc` with the domination of the query law and the density-ratio exceptional event derived** (from the exact-score comparison).
See `docs/implementation/T5-v3-dom-wire.md` for the hypothesis table. -/
theorem dirKL_probGood_compl_le_wired (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)
    (I : DirKLGoodIncl prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)
    (hmu : μ ≤ Channel.outputLaw prior s) {δ dstar p : ℝ} (hδ : 0 < δ) (hu0 : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar) (hdstar : 0 ≤ dstar) (hp : 0 ≤ p)
    (hcs : k.cs = 1 / 32) (hKs : k.Ks = 16 * (dstar + p))
    (hGs : DirKLMomGuards (schedParams S h) k k.cs k.Ks) (hGf : DirKLMomGuards (schedParams S h) k k.cf k.Kf)
    (hGn : DirKLNodeGuards (schedParams S h) kn) (hGv : DirKLNodeGuards (schedParams S h) kv)
    (hkl : DirKLKLGuards S h kl)
    (hkc : k.cCov = S.X.cCov) (hknc : kn.cCov = S.X.cCov) (hkvc : kv.cCov = S.X.cCov)
    (hEc : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ Ec)
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e ≤ umax)
    {Cd : ℝ} (hCd1 : 1 ≤ Cd)
    (L c Cn traceBudget Bδ ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (hϑ : 0 < ϑ) (hη : kl.η = ϑ / S.L2)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    -- the domination package
    {d1 : ℝ} (Num : DirKLGoodNum h d1 Ec k kn kv) (hh0 : 0 < h) (hcfpos : 0 < k.cf) (hEc0 : 0 ≤ Ec)
    (T : DirApproxV3KLEval (schedParams S h) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hTm : ∀ e, Measurable (T e))
    (hTstart : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 = .startCov → T e = id)
    (hTeuler : ∀ (l : Fin ((schedParams S h).J + 1))
      (i : Fin (dirApproxV3KLEvalCount (schedParams S h) (.eulerCov l))),
      T ⟨.eulerCov l, i⟩ = Posterior.eulerMap prior s (Real.log (dirApproxV3KLScale (schedParams S h) h l.succ)))
    (Sset : DirApproxV3KLEval (schedParams S h) → Set (EuclideanSpace ℝ ι)) (hSm : ∀ e, MeasurableSet (Sset e))
    (C0 : DirApproxV3KLEval (schedParams S h) → ℝ) (hC0 : ∀ e, 0 ≤ C0 e)
    (hnom : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache → (μ.restrict (Sset e)).map (T e) ≤
      ENNReal.ofReal (C0 e) • Channel.outputLaw prior (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h e.1))
    (dlate δx : DirApproxV3KLEval (schedParams S h) → ℝ)
    (hqS : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ∀ q ∈ dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl
        (dirKLGoodRetKL S h prior score s barX ∩ dirKLRetOwnAll prior (schedParams S h) hJ hNv s h score T L c) e,
        q.1 ∈ Sset e)
    (hdisp : ∀ e : DirApproxV3KLEval (schedParams S h), DirKLIsLate (schedParams S h) e.1 →
      ∀ q ∈ dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl
        (dirKLGoodRetKL S h prior score s barX ∩ dirKLRetOwnAll prior (schedParams S h) hJ hNv s h score T L c) e,
        ‖dirKLEvalNominal (schedParams S h) hJ hNv s h score e q - T e q.1‖ ≤ dlate e)
    (hx : ∀ e : DirApproxV3KLEval (schedParams S h), DirKLIsLate (schedParams S h) e.1 →
      ∀ q ∈ dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl
        (dirKLGoodRetKL S h prior score s barX ∩ dirKLRetOwnAll prior (schedParams S h) hJ hNv s h score T L c) e,
        ‖T e q.1 - (q.1 + (Real.exp (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h e.1 - s) - 1) •
          Channel.posteriorMean prior s q.1)‖ ≤ δx e)
    (hδx : ∀ e : DirApproxV3KLEval (schedParams S h), DirKLIsLate (schedParams S h) e.1 → δx e ≤ 1)
    (hmargin : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ((dirKLRetConsts (schedParams S h) h k Ec d1 dlate e).1 / Real.sqrt (schedParams S h).a +
        Real.sqrt (schedParams S h).a * (dirKLRetConsts (schedParams S h) h k Ec d1 dlate e).2.1) ^ 2 ≤ c / L)
    (hCdom : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      C0 e * Real.exp (1 + c / (2 * L) + (dirKLRetConsts (schedParams S h) h k Ec d1 dlate e).2.2 / 2) ≤ Cd) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((dirKLAsmGood prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)ᶜ ∩
          dirKLAcc (schedParams S h) hJ s h score) ≤
      ENNReal.ofReal (Real.exp (-p)) +
      μ univ * (∑ σ, dirKLStageBudget (schedParams S h) k σ + dirKLNodeBudgetSum (schedParams S h) kn +
        dirKLValBudgetSum (schedParams S h) kv +
        ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) +
      (ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta)) +
      (((S.J * ((S.J + 2) * 2) : ℕ) : ℝ≥0∞) * (μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) +
        (Fintype.card (DirApproxV3KLEval (schedParams S h)) : ℝ≥0∞) *
          (μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c))))) := by
  classical
  have ha : 0 < (schedParams S h).a := S.prec_pos h
  have hcspos : 0 < k.cs := by rw [hcs]; norm_num
  have hKs0 : 0 ≤ k.Ks := by rw [hKs]; positivity
  set RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
    dirKLGoodRetKL S h prior score s barX ∩ dirKLRetOwnAll prior (schedParams S h) hJ hNv s h score T L c with hRetAll
  have hdomW := dirKL_hdomW_of_comparison prior (schedParams S h) hJ hNv s h score k kn kv Ec kl d1 hscore μ hmu Num hh0 hcfpos
    hcspos ha hEc0 hKs0 RetAll L c Cd hL hc0 hCd1 T hTm hTstart hTeuler Sset hSm C0 hC0 hnom hqS dlate δx hdisp hx hδx
    (fun q hq e he => hq.2 e he) hmargin hCdom
  have hCd0 : 0 ≤ Cd := by linarith
  have hEval : (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
      (dirKLGoodRetKL S h prior score s barX ∩ RetAllᶜ) ≤
      (Fintype.card (DirApproxV3KLEval (schedParams S h)) : ℝ≥0∞) *
        (μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) := by
    refine le_trans (measure_mono ?_) (dirKL_retOwnAll_compl_le prior (schedParams S h) hJ hNv s h score hscore μ T hTm L c
      hL hc0)
    intro q hq hqall
    exact hq.2 ⟨hq.1, hqall⟩
  exact dirKL_probGood_compl_le_split S hh hupper hJ hNv μ prior score hscore s k kn kv Ec kl I hmu hδ hu0 hd hp hcs hKs hGs
    hGf hGn hGv hkl hkc hknc hkvc hEc RetAll umax εsc hass hu hCd0 hdomW L c Cn traceBudget Bδ ϑ hL hc0 hCn hT hB hϑ hη barX hb
    hyp (fun q hq => hq.1) hEval

end Bound

end SqrtDiffusion.Algorithm.DirectApprox
