import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropagRetained

/-!
# The bound of `Goodᶜ ∩ Acc` with the exact-score comparison supplied by propagation

`docs/implementation/T5-v3-propagation.md`.  `dirKL_probGood_compl_le_wired_rows` with the certified sets `R : DirKLRowCerts` and the retention clause
`hret : DirKLRowRetained` **replaced** by `T_m = {z | RhoGood ϑ_r … z m}` (`dirKLPropagRowCerts`, measurable) and the proof of the retention clause
(`dirKLRowRetained_propag`, `lem:propagation`).  The new hypotheses are scalar guards: `DirKLPropagGuards` (transfer of `lem:shift`, margins at the constants
of `RhoGood`), `b = 𝔏₂`, and the exponent `ϑ_r ∈ [θ_lo, θ_*(𝔡₁)]` of the record.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

section Final

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The bound of `Goodᶜ ∩ Acc` with the comparison domination and the retention both derived** (general coarse step `h_f ≤ h ≤ h_c`; compare
`dirKL_probGood_compl_le_wired_rows`). -/
theorem dirKL_probGood_compl_le_wired_propagated (S : DirApproxSchedData) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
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
    -- the chain and the scalar guards
    (Num : DirKLGoodNum h S.d1 Ec k kn kv) (hcfpos : 0 < k.cf) (hEc0 : 0 ≤ Ec)
    {ϑ' : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ} [RhoJ.RhoJOK S.J cρ]
    (C : DirKLChain (N := N) ϑ' b S.d1 h cρ (schedParams S h) k kn Ec εn kl)
    (Dh : DirKLDispHyp (N := N) ϑ' b S.d1 h (schedParams S h) kn Ec εn R')
    (hKJ : (schedParams S h).K ≤ (schedParams S h).J) (hh6 : h ≤ 1 / 6)
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    -- the propagation of the accepted tests to the exact counterparts (`lem:propagation`)
    (hbL : b = S.L2) {cSh RSh : ℝ} (G : DirKLPropagGuards (N := N) S h k kl cρ Ec εn RSh cSh)
    {ϑr : ℝ} (hϑr0 : RhoJ.ExpG.thetaLo ≤ ϑr)
    (hϑr : ϑr ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1))
    (hδnode : 56 / 3 * h * εn + 4 * dirWireDataBound N b (schedParams S h).L Ec εn * h +
      (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound N b (schedParams S h).L Ec εn + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hmargin : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ((dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).1 /
          Real.sqrt (schedParams S h).a +
        Real.sqrt (schedParams S h).a *
          (dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.1) ^ 2 ≤ c / L)
    (hCdom : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e *
        Real.exp (1 + c / (2 * L) +
        (dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.2 / 2) ≤ Cd) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((dirKLAsmGood prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)ᶜ ∩
          dirKLAcc (schedParams S h) hJ s h score) ≤
      dirKLWiredRhs S h μ k kn kv p εsc Cd L c Cn traceBudget Bδ ϑ 
:= by
  exact dirKL_probGood_compl_le_wired_rows S hlo hhi hJ hNv μ prior score hscore s k kn kv Ec kl I hmu hδ hu0 hd hdstar hp hcs hKs
    hGs hGf hGn hGv hkl hkc hknc hkvc hEc umax εsc hass hu hCd1 L c Cn traceBudget Bδ ϑ hL hc0 hCn hT hB hϑ hη barX hb hyp Num hcfpos
    hEc0 hN C Dh hKJ hh6 hprior
    (dirKLPropagRowCerts S h cρ prior s ϑr hϑr0 (thetaStar_le_thirtysecond Num.hd1 hϑr))
    (dirKLRowRetained_propag S cρ prior s hJ hNv hKJ hh6 score k kn kv Ec εn kl hN hbL C Dh Num G hδaux hϑr0 hϑr barX L c)
    hδnode hδaux hmargin hCdom

end Final

end SqrtDiffusion.Algorithm.DirectApprox
