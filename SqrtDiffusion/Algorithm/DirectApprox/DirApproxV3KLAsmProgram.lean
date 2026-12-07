import SqrtDiffusion.Algorithm.DirectApprox.DirApproxAsmExc
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmLoc
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmVal

/-!
# End-to-end assembly (v3, forward KL): the exceptional events of the executed coarse step

`docs/implementation/T5-v3-assembly.md`, sections 0 and 1.  For the actual program (`dirApproxV3KLCoarsePotential`, the virtual chain
of `DirApproxV3KLProgVirtual`) and its history space `Ω = E × DirApproxV3KLFlat P ι` this file defines, for every slot `σ` of
`DirApproxV3KLSlot P`:

* `dirKLAsmLoc σ`: the exponential moment bound at the nominal point of `σ` (start `(c_s, K_s)`; Euler and auxiliary points `(c_f, K_f)`;
  `univ` at the cache, the Picard nodes and the validation nodes, where the localization is *derived* in the induction);
* `dirKLAsmAnc σ`: the accuracy `≤ R` of the anchor of the probes (the rescaled cache, which is a function of the history);
* `dirKLAsmScore σ`: the prescribed score error side conditions (cache error `≤ E_c`; the returned-error bounds of the probes `±G_i`;
  of the node and validation estimates);
* `dirKLAsmSide σ = Loc ∩ Anc ∩ Score`, which at the cache, start, Euler and auxiliary slots is `dirKLSide` of the delivered chain;
* `dirKLAsmBad σ`: the decision at `σ` is "accept" while the conclusion fails (at nodes and validation nodes: the localization holds
  while the estimate bound fails);
* `dirKLAsmGood` (`AsmGood`): before the first exception; `dirKLAsmRetained σ`; `dirKLAsmFlag σ = Side ∩ Bad`.

`dirKLAsmFlag_subset`: the false acceptance event is contained in the union of the delivered families `dirKLFlag` (second moment slots),
`dirKLNodeFlag` and `dirKLValFlag`.  `dirKLAsm_union_flag_le`: the union bound `μ(univ)(∑ slot budgets + ∑ node budgets + ∑ validation budgets)`.
`dirKLAsm_not_good_exc`: the first-exception decomposition.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-- **The parameters of the forward KL stage** (`lem:forward-kl-test`): the conditioning constants `(c_0, C_0, rate, D, L)` of the
replica event, the starting exponential moment `(κ, K_0)` and the raw cache accuracy `d_1` needed by the dyadic certificate
(`dirKL_klConclusion_of_target`), the median score tolerance `η` and the replica tolerance `δ`. -/
structure DirKLKLParams where
  c0 : ℝ
  C0 : ℝ
  rate : ℝ
  D : ℝ
  L : ℝ
  κ : ℝ
  K0 : ℝ
  d1 : ℝ
  η : ℝ
  δ : ℝ

/-- The forward KL certificate level `k₀ = κ_mix ℓ_mix + η + δ + klDyadicLower κ K₀ d₁ h` of the accepted forward KL test. -/
def DirKLKLParams.k0 (kl : DirKLKLParams) (P : DirApproxParams) (h : ℝ) : ℝ :=
  P.κmix * P.ℓmix + kl.η + kl.δ + Tests.klDyadicLower kl.κ kl.K0 kl.d1 h

section Defs

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- **Localization side condition of slot `σ`**: the exponential moment bound at the nominal point.  Derived (hence `univ`) at the
cache, the Picard nodes and the validation nodes. -/
def dirKLAsmLoc : DirApproxV3KLSlot P → Set Ω
  | .cache => univ
  | .startCov => {q | PosteriorExpMoment prior s q.1 k.cs k.Ks}
  | .eulerCov l => {q | PosteriorExpMoment prior (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) k.cf k.Kf ∧
      (l = Fin.last P.J → dirKLKLLocFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 q.1)}
  | .node _ _ _ => univ
  | .auxCov kk p => {q | PosteriorExpMoment prior (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p) k.cf k.Kf}
  | .validation _ _ => univ

/-- **Anchor accuracy side condition of slot `σ`**: the anchor of the slot's probes is within `R` of the exact posterior mean at the
nominal point (a condition on the history: the anchor is the rescaled raw cache). -/
def dirKLAsmAnc : DirApproxV3KLSlot P → Set Ω
  | .cache => univ
  | .startCov => {q | ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ k.R}
  | .eulerCov l => {q | ‖dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ -
      Channel.posteriorMean prior (dirApproxV3KLTime P s h l.succ)
        (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)‖ ≤ k.R}
  | .node kk i j => {q | ¬ (i.val ≠ 0 ∧ j.val = 0) →
      ‖dirKLNodeAnchor P hJ s h score q.1 i j - Channel.posteriorMean prior (coarseNode hJ s h i j)
        (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)‖ ≤ kn.R}
  | .auxCov kk p => {q | ‖dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1) -
      Channel.posteriorMean prior (s + 3 * h)
        (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p)‖ ≤ k.R}
  | .validation i j => {q | ¬ (i.val ≠ 0 ∧ j.val = 0) →
      ‖dirKLValAnchor P hNv s h score q.1 i j - Channel.posteriorMean prior
        (dirApproxValNode hNv s h i j) (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)‖ ≤ kv.R}

/-- **Prescribed score error side condition of slot `σ`** (`eq:prescribed-score-error`): the cache error `≤ E_c`; the returned-error
bounds of the antithetic probes `±G_i`; the returned-error bound of the node and validation estimates. -/
def dirKLAsmScore : DirApproxV3KLSlot P → Set Ω
  | .cache => {q | ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec}
  | .startCov => {q | Tests.covarianceReturnedErrorBoundsA prior (Oracle.normalizedField score) s P.a k.cCov P.L q.1
      (dirApproxV3Cache score s q.1) P.Jcov (q.2 .startCov)}
  | .eulerCov l => {q | Tests.covarianceReturnedErrorBoundsA prior (Oracle.normalizedField score)
      (dirApproxV3KLTime P s h l.succ) P.a k.cCov P.L
      (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) P.Jcov (q.2 (.eulerCov l)) ∧
      (l = Fin.last P.J →
        |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
            (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
          Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
            (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤ kl.η)}
  | .node kk i j => {q | ¬ (i.val ≠ 0 ∧ j.val = 0) →
      ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
        (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
        (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node kk i j)) -
      Tests.covarianceProbeEstimate (Channel.posteriorMean prior) (coarseNode hJ s h i j) P.a
        (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
        (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node kk i j))‖ ≤ kn.cCov * Real.sqrt P.a * P.L}
  | .auxCov kk p => {q | Tests.covarianceReturnedErrorBoundsA prior (Oracle.normalizedField score) (s + 3 * h) P.a
      k.cCov P.L (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) P.Jcov (q.2 (.auxCov kk p))}
  | .validation i j => {q | ¬ (i.val ≠ 0 ∧ j.val = 0) →
      ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (dirApproxValNode hNv s h i j) P.a
        (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
        (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j)) -
      Tests.covarianceProbeEstimate (Channel.posteriorMean prior) (dirApproxValNode hNv s h i j) P.a
        (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
        (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j))‖ ≤ kv.cCov * Real.sqrt P.a * P.L}

/-- The side conditions of slot `σ`. -/
def dirKLAsmSide (σ : DirApproxV3KLSlot P) : Set Ω :=
  (dirKLAsmLoc prior P hJ s h score k kl σ ∩ dirKLAsmAnc prior P hJ hNv s h score k kn kv σ) ∩
    dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ

/-- The localization at the node `(kk, i, j)` (used inside the false acceptance event: it is derived in the induction). -/
def dirKLAsmNodeLoc (kk : Fin P.K) (i j : Fin P.J) : Set Ω :=
  {q | PosteriorExpMoment prior (coarseNode hJ s h i j)
    (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j) kn.c kn.K}

/-- The localization at the validation node `(i, j)` (derived in the induction). -/
def dirKLAsmValLoc (i : Fin P.J) (j : Fin (P.Nval + 1)) : Set Ω :=
  {q | PosteriorExpMoment prior (dirApproxValNode hNv s h i j)
    (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j) kv.c kv.K}

/-- **False decision at slot `σ`**: the decision is "accept" and the conclusion fails; at the last Euler slot the conclusion includes the
forward KL certificate `dirKLKLConclusion` at the level `k₀`; at a node or validation node the localization (which is derived) holds
and the bound `dirKLNodeBound` on the estimate fails. -/
def dirKLAsmBad (σ : DirApproxV3KLSlot P) : Set Ω :=
  match σ with
  | .node kk i j => {_q | ¬ (i.val ≠ 0 ∧ j.val = 0)} ∩ dirKLAsmNodeLoc prior P hJ s h score kn kk i j ∩
      (dirKLNodeConclSet prior P hJ s h score kn kk i j)ᶜ
  | .validation i j => {_q | ¬ (i.val ≠ 0 ∧ j.val = 0)} ∩ dirKLAsmValLoc prior P hJ hNv s h score kv i j ∩
      (dirKLValConclSet prior P hJ hNv s h score kv i j)ᶜ
  | .eulerCov l => dirApproxV3KLDecisionSet P hJ s h score (.eulerCov l) ∩
      ((dirKLConclSet prior P hJ s h score Ec (.eulerCov l))ᶜ ∪
        {q | l = Fin.last P.J ∧ ¬ dirKLKLConclusion prior s h score (kl.k0 P h) q.1})
  | σ => dirApproxV3KLDecisionSet P hJ s h score σ ∩ (dirKLConclSet prior P hJ s h score Ec σ)ᶜ

/-- **Before the first exception.** -/
def dirKLAsmGood : Set Ω :=
  AsmGood (dirApproxV3KLReach P hJ s h score) (dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl)
    (dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl)

/-- **Reached with no earlier exception.** -/
def dirKLAsmRetained (σ : DirApproxV3KLSlot P) : Set Ω :=
  AsmRetained (dirApproxV3KLReach P hJ s h score) (dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl)
    (dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl) σ

/-- **The false acceptance event of slot `σ`.** -/
def dirKLAsmFlag (σ : DirApproxV3KLSlot P) : Set Ω :=
  dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl σ ∩ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl σ

/-- The total of the node budgets `κ_p^{-p}` over the Picard node slots. -/
def dirKLNodeBudgetSum (P : DirApproxParams) (kn : DirKLNodeConsts) : ℝ≥0∞ :=
  ∑ σ : DirApproxV3KLSlot P, (match σ with
    | .node _ _ _ => ENNReal.ofReal kn.κp ^ (-kn.p)
    | _ => 0)

/-- The total of the validation budgets `κ_p^{-p}` over the validation node slots. -/
def dirKLValBudgetSum (P : DirApproxParams) (kv : DirKLNodeConsts) : ℝ≥0∞ :=
  ∑ σ : DirApproxV3KLSlot P, (match σ with
    | .validation _ _ => ENNReal.ofReal kv.κp ^ (-kv.p)
    | _ => 0)

variable {prior P hJ hNv s h score k kn kv Ec kl}

theorem dirApproxV3KLReach_mono (u t : DirApproxV3KLSlot P) (hut : u < t) :
    dirApproxV3KLReach P hJ s h score t ⊆ dirApproxV3KLReach P hJ s h score u := by
  intro q hq τ hτ
  exact hq τ (lt_trans hτ hut)

/-- At a second moment slot (cache, starting, Euler, auxiliary) the unified side conditions imply `dirKLSide` of the delivered chain. -/
theorem dirKLAsmSide_subset_dirKLSide (σ : DirApproxV3KLSlot P) (hn : ∀ kk i j, σ ≠ .node kk i j)
    (hv : ∀ i j, σ ≠ .validation i j) :
    dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl σ ⊆ dirKLSide prior P hJ s h score k Ec σ := by
  intro q hq
  obtain ⟨⟨hl, ha⟩, hs⟩ := hq
  cases σ with
  | cache => exact hs
  | startCov => exact ⟨hl, ha, hs⟩
  | eulerCov l => exact ⟨hl.1, ha, hs.1⟩
  | node kk i j => exact absurd rfl (hn kk i j)
  | auxCov kk p => exact ⟨hl, ha, hs⟩
  | validation i j => exact absurd rfl (hv i j)

/-- The side conditions of the last Euler slot contain the side condition of the forward KL test with the corrected `Loc`. -/
theorem dirKLAsmSide_last_klSide {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hq : q ∈ dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl (.eulerCov (Fin.last P.J))) :
    q ∈ dirKLKLSideFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 kl.η :=
  ⟨hq.1.1.2 rfl, hq.2.2 rfl⟩

/-- **The false acceptance event of the program is contained in the union of the delivered families**: the second moment slots
(`dirKLFlag`), the Picard nodes (`dirKLNodeFlag`), the validation nodes (`dirKLValFlag`) and the forward KL test
(`dirKLKLFlag`, with the corrected side condition). -/
theorem dirKLAsmFlag_subset (σ : DirApproxV3KLSlot P) :
    dirKLAsmFlag prior P hJ hNv s h score k kn kv Ec kl σ ⊆
      (dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) σ ∪
        dirKLNodeFlag prior P hJ s h score kn σ ∪ dirKLValFlag prior P hJ hNv s h score kv σ) ∪
      dirKLKLFlag prior P s h score (kl.k0 P h)
        (dirKLKLSideFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 kl.η) := by
  intro q hq
  obtain ⟨hside, hbad⟩ := hq
  cases σ with
  | node kk i j =>
    refine Or.inl (Or.inl (Or.inr ?_))
    obtain ⟨⟨-, hanc⟩, hscore'⟩ := hside
    obtain ⟨⟨hns, hloc⟩, hnc⟩ := hbad
    exact ⟨⟨hloc, hanc hns, hscore' hns⟩, hnc⟩
  | validation i j =>
    refine Or.inl (Or.inr ?_)
    obtain ⟨⟨-, hanc⟩, hscore'⟩ := hside
    obtain ⟨⟨hns, hloc⟩, hnc⟩ := hbad
    exact ⟨⟨hloc, hanc hns, hscore' hns⟩, hnc⟩
  | cache =>
    refine Or.inl (Or.inl (Or.inl ?_))
    exact ⟨⟨hbad.1, dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside⟩, hbad.2⟩
  | startCov =>
    refine Or.inl (Or.inl (Or.inl ?_))
    exact ⟨⟨hbad.1, dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside⟩, hbad.2⟩
  | auxCov kk p =>
    refine Or.inl (Or.inl (Or.inl ?_))
    exact ⟨⟨hbad.1, dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside⟩, hbad.2⟩
  | eulerCov l =>
    obtain ⟨hdec, hc | ⟨hl, hk⟩⟩ := hbad
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hdec,
        dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside⟩, hc⟩))
    · subst hl
      refine Or.inr ⟨⟨?_, dirKLAsmSide_last_klSide hside⟩, hk⟩
      have hdec' : dirApproxV3KLDecision P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) (.eulerCov (Fin.last P.J)) =
          true := hdec
      simp only [dirApproxV3KLDecision, Bool.and_eq_true] at hdec'
      simpa using hdec'.2

theorem dirKLAsmFlag_eq (σ : DirApproxV3KLSlot P) :
    dirKLAsmFlag prior P hJ hNv s h score k kn kv Ec kl σ =
      dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl σ ∩
        dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl σ := rfl

/-- **Item 0': the union bound over the false acceptance events**: the second moment slots, the Picard nodes, the validation nodes
(slice bounds at every history) and the forward KL test (the global bound `exp(−9J_cov/32)`).  The sum of the four budgets times
`μ(univ)`. -/
theorem dirKLAsm_union_flag_le (hGs : DirKLMomGuards P k k.cs k.Ks) (hGf : DirKLMomGuards P k k.cf k.Kf)
    (hGn : DirKLNodeGuards P kn) (hGv : DirKLNodeGuards P kv)
    (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (h3κ : 3 * h ≤ forwardMomentsTauStar kl.κ) (hJ1 : 1 ≤ P.J)
    (hah : 0 < P.a) (hc0 : 0 < kl.c0) (hD : 1 ≤ kl.D) (hrate : 0 ≤ kl.rate) (hK0' : 1 ≤ kl.C0 * kl.D)
    (hL : 1 ≤ kl.L) (hLD : kl.L ≤ kl.D) (hδ : 0 < kl.δ)
    (hB : 8 * (Tests.approxKLReplicaBudget (Real.exp (3 * h)) P.a P.J kl.c0 kl.C0 kl.rate kl.D 2 kl.L) ^ 2 ≤ kl.δ ^ 2)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        ((⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmFlag prior P hJ hNv s h score k kn kv Ec kl σ)) ≤
      μ univ * (∑ σ, dirKLStageBudget P k σ + dirKLNodeBudgetSum P kn + dirKLValBudgetSum P kv +
        ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32)))) := by
  set KLF := dirKLKLFlag prior P s h score (kl.k0 P h)
        (dirKLKLSideFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 kl.η) with hKLF
  have hsub : (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmFlag prior P hJ hNv s h score k kn kv Ec kl σ) ⊆
      ((⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩
          dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) σ) ∪
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLNodeFlag prior P hJ s h score kn σ) ∪
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLValFlag prior P hJ hNv s h score kv σ)) ∪ KLF := by
    intro q hq
    obtain ⟨σ, hr, hf⟩ := mem_iUnion.mp hq
    rcases dirKLAsmFlag_subset σ hf with ((h1 | h2) | h3') | h4
    · exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨σ, hr, h1⟩)))
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨σ, hr, h2⟩)))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨σ, hr, h3'⟩))
    · exact Or.inr h4
  have hKL := dirKL_klFlag_measure_le_full (prior := prior) (P := P) (κ := kl.κ) (K0 := kl.K0) (d1 := kl.d1) s h score hscore hh h3 hκ hK0 h3κ hJ1
    kl.c0 kl.C0 kl.rate kl.D kl.L kl.η kl.δ hah hc0 hD hrate hK0' hL hLD hδ hB μ
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h1 := dirKL_union_flag_le_slots (prior := prior) hJ s h score Ec hGs hGf hscore hh h3 μ
  have h2 := dirKL_union_nodeFlag_le prior P hJ s h score kn hGn hscore μ
  have h3'' := dirKL_union_valFlag_le prior P hJ hNv s h score kv hGv hscore μ
  have hu : (μ.prod (dirApproxV3KLSeedLaw P ι))
      ((⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩
          dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) σ) ∪
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLNodeFlag prior P hJ s h score kn σ) ∪
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLValFlag prior P hJ hNv s h score kv σ)) ≤
      μ univ * ∑ σ, dirKLStageBudget P k σ +
        μ univ * (∑ σ : DirApproxV3KLSlot P, (match σ with
          | .node _ _ _ => ENNReal.ofReal kn.κp ^ (-kn.p)
          | _ => 0)) +
        μ univ * (∑ σ : DirApproxV3KLSlot P, (match σ with
          | .validation _ _ => ENNReal.ofReal kv.κp ^ (-kv.p)
          | _ => 0)) :=
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3''))
  calc _ ≤ _ := add_le_add hu hKL
    _ = _ := by unfold dirKLNodeBudgetSum dirKLValBudgetSum; ring

/-- **First-exception decomposition for the program.**  A history that is not before the first exception is retained at a slot where
it violates the localization, or the anchor accuracy (localization holding), or the score conditions (localization and anchor
accuracy holding), or is a false acceptance (side conditions holding). -/
theorem dirKLAsm_not_good_exc {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hq : q ∉ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl) :
    ∃ σ, q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ ∧
      (q ∉ dirKLAsmLoc prior P hJ s h score k kl σ ∨
        (q ∈ dirKLAsmLoc prior P hJ s h score k kl σ ∧ q ∉ dirKLAsmAnc prior P hJ hNv s h score k kn kv σ) ∨
        (q ∈ dirKLAsmLoc prior P hJ s h score k kl σ ∧ q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv σ ∧
          q ∉ dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ) ∨
        q ∈ dirKLAsmFlag prior P hJ hNv s h score k kn kv Ec kl σ) := by
  obtain ⟨σ, hσ, hc⟩ := asm_not_good (fun u t hut => dirApproxV3KLReach_mono u t hut) hq
  refine ⟨σ, hσ, ?_⟩
  by_cases hl : q ∈ dirKLAsmLoc prior P hJ s h score k kl σ
  · by_cases ha : q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv σ
    · by_cases hs : q ∈ dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ
      · rcases hc with hc | hc
        · exact absurd ⟨⟨hl, ha⟩, hs⟩ hc
        · exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hl, ha⟩, hs⟩, hc⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hl, ha, hs⟩))
    · exact Or.inr (Or.inl ⟨hl, ha⟩)
  · exact Or.inl hl

end Defs

end SqrtDiffusion.Algorithm.DirectApprox
