import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireDerived
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireBound

/-!
# Wiring the domination of the query law into the v3 KL assembly: the bound of `Goodᶜ ∩ Acc` with the domination and the displacements derived

`docs/implementation/T5-v3-dom-wire.md`.  `dirKL_probGood_compl_le_wired_derived` is `dirKL_probGood_compl_le_split` with `RetAll = RetKL ∩ dirKLRetOwnAll`,
`hdomW` from `dirKL_hdomW_of_comparison_derived` and `hEval` from `dirKL_retOwnAll_compl_le`.  The inputs that remain are

* the exact-score comparison by classes (`hE`, `hA`, `hN`, `hV`: `(μ.restrict S₀).map T ≤ C q_u` for the Euler maps, the auxiliary points, the candidate values at
  the Picard nodes and at the validation nodes), and the certified set (`hqS`: the retained histories start in `S₀`);
* the chain `DirKLChain` / `DirKLDispHyp` (the scalar guards of the schedule) and the scalar margins `hmargin`, `hCdom`, `hδnode`, `hδaux`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

section BoundDerived

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The bound of `Goodᶜ ∩ Acc` with the domination of the query law, the displacements and the density-ratio exceptional event derived.** -/
theorem dirKL_probGood_compl_le_wired_derived (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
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
    {d1 : ℝ} (Num : DirKLGoodNum h d1 Ec k kn kv) (hcfpos : 0 < k.cf) (hEc0 : 0 ≤ Ec)
    {ϑ' : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ}
    (C : DirKLChain (N := N) ϑ' b d1 h cρ (schedParams S h) k kn Ec εn kl)
    (Dh : DirKLDispHyp (N := N) ϑ' b d1 h (schedParams S h) kn Ec εn R')
    [RhoJ.RhoJOK (schedParams S h).J cρ] (hKJ : (schedParams S h).K ≤ (schedParams S h).J) (hh6 : h ≤ 1 / 6)
    (hp2 : MemLp id 2 prior)
    -- the exact-score comparison by classes
    (S0 : Set (EuclideanSpace ℝ ι)) (hS0m : MeasurableSet S0) (CE CA CN CV : ℝ)
    (hCE : 0 ≤ CE) (hCA : 0 ≤ CA) (hCN : 0 ≤ CN) (hCV : 0 ≤ CV)
    (hE : ∀ τ ∈ Icc (0 : ℝ) (3 * h),
      (μ.restrict S0).map (Posterior.eulerMap prior s τ) ≤ ENNReal.ofReal CE • Channel.outputLaw prior (s + τ))
    (hA : ∀ (kk : Fin (schedParams S h).K) (pt : Posterior.HullIndex (schedParams S h).J),
      (μ.restrict S0).map (fun z => RhoJ.coarsePotentialPoint cρ hJ prior s h (schedParams S h).Cstar z
        (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt)) ≤ ENNReal.ofReal CA • Channel.outputLaw prior (s + 3 * h))
    (hN' : ∀ (kk : Fin (schedParams S h).K) (i j : Fin (schedParams S h).J),
      (μ.restrict S0).map (canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i j)) ≤
        ENNReal.ofReal CN • Channel.outputLaw prior (coarseNode hJ s h i j))
    (hV : ∀ (i : Fin (schedParams S h).J) (j : Fin ((schedParams S h).Nval + 1)),
      (μ.restrict S0).map (canonicalCoarsePicard prior hJ s h (schedParams S h).K (dirApproxValNode hNv s h i j)) ≤
        ENNReal.ofReal CV • Channel.outputLaw prior (dirApproxValNode hNv s h i j))
    (hqS : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache → e.1 ≠ .startCov →
      ∀ q ∈ dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl
        (dirKLGoodRetKL S h prior score s barX ∩
          dirKLRetOwnAll prior (schedParams S h) hJ hNv s h score
            (dirKLExactMap prior (schedParams S h) hJ hNv s h cρ hKJ) L c) e, q.1 ∈ S0)
    (hδnode : 56 / 3 * h * εn + 4 * dirWireDataBound N b (schedParams S h).L Ec εn * h +
      (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound N b (schedParams S h).L Ec εn + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hmargin : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ((dirKLRetConsts (schedParams S h) h k Ec d1 (dirKLDlate (schedParams S h) h N cρ εn) e).1 /
          Real.sqrt (schedParams S h).a +
        Real.sqrt (schedParams S h).a *
          (dirKLRetConsts (schedParams S h) h k Ec d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.1) ^ 2 ≤ c / L)
    (hCdom : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      dirKLC0 (schedParams S h) CE CA CN CV e * Real.exp (1 + c / (2 * L) +
        (dirKLRetConsts (schedParams S h) h k Ec d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.2 / 2) ≤ Cd) :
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
  set T := dirKLExactMap prior (schedParams S h) hJ hNv s h cρ hKJ with hTdef
  have hTm : ∀ e, Measurable (T e) := measurable_dirKLExactMap prior (schedParams S h) hJ hNv s h hp2 cρ hKJ
  set RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
    dirKLGoodRetKL S h prior score s barX ∩ dirKLRetOwnAll prior (schedParams S h) hJ hNv s h score T L c with hRetAll
  have hnom := dirKL_hnom_of_families prior (schedParams S h) hJ hNv s h hh μ hmu S0 CE CA CN CV cρ hKJ hE hA hN' hV
  have hqS' : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ∀ q ∈ dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll e,
        q.1 ∈ dirKLSset (schedParams S h) S0 e := by
    intro e he q hq
    obtain ⟨σ, i⟩ := e
    cases σ with
    | cache => exact absurd rfl he
    | startCov => exact mem_univ _
    | eulerCov l => exact hqS ⟨.eulerCov l, i⟩ he (by nofun) q hq
    | node kk i' j => exact hqS ⟨.node kk i' j, i⟩ he (by nofun) q hq
    | auxCov kk pt => exact hqS ⟨.auxCov kk pt, i⟩ he (by nofun) q hq
    | validation i' j => exact hqS ⟨.validation i' j, i⟩ he (by nofun) q hq
  have hC0 : ∀ e, 0 ≤ dirKLC0 (schedParams S h) CE CA CN CV e := by
    intro e
    obtain ⟨σ, i⟩ := e
    cases σ <;> simp [dirKLC0, hCE, hCA, hCN, hCV]
  have hdomW := dirKL_hdomW_of_comparison_derived prior (schedParams S h) hJ hNv s h score k kn kv Ec kl d1 hscore μ hmu hN C
    Dh Num hKJ hh6 hp2 hcfpos hcspos ha hEc0 hKs0 RetAll L c Cd hL hc0 hCd1 (dirKLSset (schedParams S h) S0)
    (measurableSet_dirKLSset (schedParams S h) hS0m)
    (dirKLC0 (schedParams S h) CE CA CN CV) hC0 hnom hqS' hδnode hδaux (fun q hq e he => hq.2 e he) hmargin hCdom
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

end BoundDerived

end SqrtDiffusion.Algorithm.DirectApprox
