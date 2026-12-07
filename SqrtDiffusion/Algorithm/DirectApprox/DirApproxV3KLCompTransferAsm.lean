import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCompTransfer
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsm

/-!
# Item (iii) of `prop:predictor-certificate` with the comparison hypotheses at the exact-score points

`docs/implementation/T5-v3-comp-transfer.md`.  `dirKLAsm_completeness` takes the comparison hypotheses `hCS`, `hAE`, `hAA`, `hKLc` at the *computed* points.
Here they are derived from the exact-score comparison of the manuscript (starting covariance, forward KL to the Euler look-ahead posterior and second
moments at the Euler and auxiliary points, all about the exact cache `m_s(z)`) by `DirApproxV3KLCompTransfer`.

* `dirKL_all_decisions_ordered`: `dirKL_all_decisions` with the comparison hypothesis at a slot allowed to use the decisions of the earlier slots
  (the displacement of an auxiliary point of round `k` is controlled by the accepted tests of the rounds `< k`);
* `dirKLAsm_completeness_of_exact`: completeness (iii) from the exact-score hypotheses, the displacement of the computed auxiliary points and
  explicit margins; `dirKLAsm_completeness_of_exact_wide` with `hexact` from `WideCert`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
universe u

section Decisions

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams}

/-- **Every test of the program accepts, with ordered comparison hypotheses** (strong induction on the slots): as `dirKL_all_decisions`, but the
comparison hypothesis `hcomp σ` at a slot, and the forward KL bound `hKLc` at the last Euler slot, may assume the decisions `true` of all earlier slots. -/
theorem dirKL_all_decisions_ordered {c0' : ℝ} (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmRejFlag prior P hJ s h score k Ec σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior P s h score kl c0')
    (hcomp : ∀ σ, (∀ τ < σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score τ) →
      q ∈ dirKLCompSet prior P hJ s h score σ)
    (hKLc : (∀ τ < (.eulerCov (Fin.last P.J) : DirApproxV3KLSlot P),
        q ∈ dirApproxV3KLDecisionSet P hJ s h score τ) →
      Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0') :
    ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ := by
  have hwf : WellFounded (fun a b : DirApproxV3KLSlot P => a < b) :=
    Finite.wellFounded_of_trans_of_irrefl _
  intro σ
  induction σ using hwf.induction with
  | _ σ ih =>
    have hreach : q ∈ dirApproxV3KLReach P hJ s h score σ := fun τ hτ => ih τ hτ
    have hside := (hgood σ hreach).1
    have hmom : q ∈ dirKLMomDecisionSet P hJ s h score σ := by
      by_contra hnm
      cases σ with
      | cache => exact hnm (dirKL_decision_cache q)
      | node kk i j => exact hnm (dirKL_decision_node q kk i j)
      | validation i j => exact hnm (dirKL_decision_validation q i j)
      | startCov =>
        exact hrej (mem_iUnion.2 ⟨.startCov, hreach,
          ⟨⟨dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside, hnm⟩,
            hcomp .startCov (fun τ hτ => ih τ hτ)⟩⟩)
      | eulerCov l =>
        exact hrej (mem_iUnion.2 ⟨.eulerCov l, hreach,
          ⟨⟨dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside, hnm⟩,
            hcomp (.eulerCov l) (fun τ hτ => ih τ hτ)⟩⟩)
      | auxCov kk p =>
        exact hrej (mem_iUnion.2 ⟨.auxCov kk p, hreach,
          ⟨⟨dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside, hnm⟩,
            hcomp (.auxCov kk p) (fun τ hτ => ih τ hτ)⟩⟩)
    have hkl : σ = .eulerCov (Fin.last P.J) →
        dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = true := by
      intro hσ
      subst hσ
      by_contra hk
      apply hrejKL
      refine ⟨⟨?_, dirKLAsmSide_last_klSide hside⟩, hKLc (fun τ hτ => ih τ hτ)⟩
      simpa using hk
    exact dirKL_decision_of_mom σ hmom hkl

theorem dirKLComp_cache_lt_euler {P : DirApproxParams} (l : Fin (P.J + 1)) :
    (.cache : DirApproxV3KLSlot P) < .eulerCov l := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLComp_cache_lt_aux {P : DirApproxParams} (kk : Fin P.K) (p : Posterior.HullIndex P.J) :
    (.cache : DirApproxV3KLSlot P) < .auxCov kk p := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

/-- The cache error `‖m̂_s^cache − m_s(z)‖ ≤ E_c` at a history before the first exception, from the acceptance of the slots before any slot `σ`
that comes after the cache. -/
theorem dirKL_cache_error_of_before {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl) {σ : DirApproxV3KLSlot P}
    (hσ : (.cache : DirApproxV3KLSlot P) < σ)
    (hbef : ∀ τ < σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score τ) :
    ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec :=
  ((hgood .cache (fun τ hτ => hbef τ (lt_trans hτ hσ))).1).2



/-- **The comparison hypotheses at the computed points from the exact-score comparison** (generic in the program parameters `P`).  On a history `q`
before the first exception (`hgood`), outside the false rejection events, suppose the exact-score comparison at `z = q.1` (starting exponential
moment `(κ, K₀)`, starting covariance and look-ahead second moment at most `B_x`, forward KL at most `ε`, exact auxiliary points `x̄_{k,p}` with second
moment at most `B_x` and within `r` of the exact look-ahead point), the displacement `hdisp` of the computed auxiliary points (which may assume the accepted
tests of the earlier slots), the guards `CompShiftNum` and the margins.  Then `dirKLCompSet σ` holds at every slot (`hCS`, `hAE`, `hAA`) and the forward
KL at the computed Euler point is at most `c₀'` (`hKLc`). -/
theorem dirKL_comp_of_exact {c0' : ℝ} (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hh : 0 < h) (hEc0 : 0 ≤ Ec)
    (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (h3 : 3 * h ≤ forwardMomentsTauStar kl.κ)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmRejFlag prior P hJ s h score k Ec σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior P s h score kl c0')
    {Bx ε : ℝ} (hBx : 0 ≤ Bx)
    (hmS : PosteriorExpMoment prior s q.1 kl.κ kl.K0)
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ Bx)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
      (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ Bx)
    (hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ ε)
    (xe : Fin P.K → Posterior.HullIndex P.J → EuclideanSpace ℝ ι) {r δa : ℝ}
    (hauxX : ∀ (kk : Fin P.K) (pp : Posterior.HullIndex P.J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1) (xe kk pp) ≤ Bx)
    (hauxD : ∀ (kk : Fin P.K) (pp : Posterior.HullIndex P.J),
      ‖xe kk pp - Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))‖ ≤ r)
    (hdisp : ∀ (kk : Fin P.K) (pp : Posterior.HullIndex P.J),
      (∀ τ < (.auxCov kk pp : DirApproxV3KLSlot P), q ∈ dirApproxV3KLDecisionSet P hJ s h score τ) →
      ‖dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk pp - xe kk pp‖ ≤ δa)
    {c K R : ℝ} (hc : c ≤ forwardMomentsExp kl.κ) (hK : forwardMomentsConst kl.κ * (kl.K0 + r ^ 2) ≤ K)
    (hnumE : CompShiftNum c K R (6 * h * Ec)) (hnumA : CompShiftNum c K R δa)
    (hs1 : (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ forwardMomentsExp kl.κ / 2)
    (hs2 : (Real.exp (3 * h) - 1) ^ 2 / 2 * (forwardMomentsConst kl.κ * kl.K0) ≤ forwardMomentsExp kl.κ / 4)
    (mS : Bx ≤ P.κmom * P.L / 4)
    (mE : 3 * max 1 (4 * compEulerFamilyBound kl.κ kl.K0 h Bx ε) +
      (Real.sqrt (compEulerFamilyBound kl.κ kl.K0 h Bx ε) +
        3 * max 1 (4 * compEulerFamilyBound kl.κ kl.K0 h Bx ε) * (6 * h * Ec) + Ec) ^ 2 ≤ P.κmom * P.L / 20)
    (mA : 3 * max 1 (4 * Bx) + (Real.sqrt Bx + 3 * max 1 (4 * Bx) * δa + Ec) ^ 2 ≤ P.κmom * P.L / 20)
    (mK : ε + 12 * h * Ec * Real.sqrt Bx + 108 * max 1 (4 * Bx) * h ^ 2 * Ec ^ 2 ≤ c0') :
    (∀ σ, q ∈ dirKLCompSet prior P hJ s h score σ) ∧
      Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0' := by
  have hKr : forwardMomentsConst kl.κ * kl.K0 ≤ K := by
    refine le_trans ?_ hK
    have hC := (forwardMomentsConst_pos kl.κ).le
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg r]) hC
  have hcompOf : ∀ σ, (∀ τ < σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score τ) →
      q ∈ dirKLCompSet prior P hJ s h score σ := by
    intro σ hbef
    cases σ with
    | cache => exact mem_univ _
    | node kk i j => exact mem_univ _
    | validation i j => exact mem_univ _
    | startCov => exact hstartX.trans mS
    | eulerCov l =>
      have hcache := dirKL_cache_error_of_before prior hgood (σ := .eulerCov l) (dirKLComp_cache_lt_euler l) hbef
      have hθ := Tests.approxKLTheta_mem P.J (l.succ : ℕ)
      have := compTransfer_hAE_family prior hκ hK0 hmS hh.le h3 hBx hstartX hlookX hKLX hs1 hs2 hEc0 hcache hc hKr
        hnumE hθ.1 hθ.2
      exact this.trans mE
    | auxCov kk pp =>
      have hcache := dirKL_cache_error_of_before prior hgood (σ := .auxCov kk pp) (dirKLComp_cache_lt_aux kk pp) hbef
      have := compTransfer_hAA_point prior hκ hK0 hmS hh.le h3 hcache hc hK hnumA (hdisp kk pp hbef) (hauxD kk pp)
        (hauxX kk pp)
      exact this.trans mA
  have hKLc' : (∀ τ < (.eulerCov (Fin.last P.J) : DirApproxV3KLSlot P),
        q ∈ dirApproxV3KLDecisionSet P hJ s h score τ) →
      Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0' := by
    intro hbef
    have hcache := dirKL_cache_error_of_before prior hgood (σ := .eulerCov (Fin.last _))
      (dirKLComp_cache_lt_euler _) hbef
    have := compTransfer_kl_computed prior hκ hK0 hmS hh.le h3 hEc0 hcache hc hKr hnumE hKLX hlookX
    exact this.trans mK
  have hall := dirKL_all_decisions_ordered prior q hgood hrej hrejKL hcompOf hKLc'
  exact ⟨fun σ => hcompOf σ (fun τ _ => hall τ), hKLc' (fun τ _ => hall τ)⟩

/-- **The exact-score comparison data of `prop:predictor-certificate`(iii)** at a history `q` of the coarse step with parameters `P`: the hypotheses of
`dirKL_comp_of_exact` bundled (exact-score comparison at `z = q.1`, the guards and margins; the displacement `hdisp` of the computed auxiliary points is a separate argument, since it
is derived from the accepted tests of the earlier slots, `dirKL_auxDisp_of_prefix`).

**Note on the margin `mE` (superseded).**  `compEulerFamilyBound` is the *additive* bound `e^ε (L + γ̄ T)` of `klEulerFamily_of_tests`, with `T ≍ K₀² ≍ 𝔡₁²`, not the multiplicative
`≤ C·L` of the manuscript's `lem:kl-euler-moments`.  An `mE` of this additive shape would force the window `10^19 · 𝔡₁² ≤ (n₀ + 𝔏₁)³ 𝔏₂^17`, which fails for `n₀ ≍ √d⋆` and large dimension.
That restriction no longer affects anything: the multiplicative form is proved (`compEulerFamilyBoundMult`, `klEulerMultBound`) and the live completeness transfer uses the multiplicative
structure `DirKLExactCompMult` (`DirApproxV3KLEulerMultAsm`), whose `mE` is built by `exactCompSched` (`DirApproxV3KLSchedGuardsComp`) from the schedule-calibration theorem `mE_sched`,
with no window hypothesis.  This additive structure is never constructed; it survives only as the hypothesis of the `dirKL_comp_of_exact` adapters. -/
structure DirKLExactComp (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (kl : DirKLKLParams) (Ec c0' : ℝ)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) where
  Bx : ℝ
  ε : ℝ
  r : ℝ
  δa : ℝ
  c : ℝ
  K : ℝ
  R : ℝ
  xe : Fin P.K → Posterior.HullIndex P.J → EuclideanSpace ℝ ι
  hBx : 0 ≤ Bx
  hmS : PosteriorExpMoment prior s q.1 kl.κ kl.K0
  hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ Bx
  hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
    (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ Bx
  hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ ε
  hauxX : ∀ (kk : Fin P.K) (pp : Posterior.HullIndex P.J),
    Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1) (xe kk pp) ≤ Bx
  hauxD : ∀ (kk : Fin P.K) (pp : Posterior.HullIndex P.J),
    ‖xe kk pp - Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))‖ ≤ r
  hc : c ≤ forwardMomentsExp kl.κ
  hK : forwardMomentsConst kl.κ * (kl.K0 + r ^ 2) ≤ K
  hnumE : CompShiftNum c K R (6 * h * Ec)
  hnumA : CompShiftNum c K R δa
  hs1 : (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ forwardMomentsExp kl.κ / 2
  hs2 : (Real.exp (3 * h) - 1) ^ 2 / 2 * (forwardMomentsConst kl.κ * kl.K0) ≤ forwardMomentsExp kl.κ / 4
  mS : Bx ≤ P.κmom * P.L / 4
  mE : 3 * max 1 (4 * compEulerFamilyBound kl.κ kl.K0 h Bx ε) +
    (Real.sqrt (compEulerFamilyBound kl.κ kl.K0 h Bx ε) +
      3 * max 1 (4 * compEulerFamilyBound kl.κ kl.K0 h Bx ε) * (6 * h * Ec) + Ec) ^ 2 ≤ P.κmom * P.L / 20
  mA : 3 * max 1 (4 * Bx) + (Real.sqrt Bx + 3 * max 1 (4 * Bx) * δa + Ec) ^ 2 ≤ P.κmom * P.L / 20
  mK : ε + 12 * h * Ec * Real.sqrt Bx + 108 * max 1 (4 * Bx) * h ^ 2 * Ec ^ 2 ≤ c0'

/-- `dirKL_comp_of_exact` for the bundled data. -/
theorem DirKLExactComp.comp {c0' : ℝ} {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (X : DirKLExactComp prior P hJ s h score kl Ec c0' q)
    (hdisp : ∀ (kk : Fin P.K) (pp : Posterior.HullIndex P.J),
      (∀ τ < (.auxCov kk pp : DirApproxV3KLSlot P), q ∈ dirApproxV3KLDecisionSet P hJ s h score τ) →
      ‖dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk pp - X.xe kk pp‖ ≤ X.δa)
    (hh : 0 < h) (hEc0 : 0 ≤ Ec) (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (h3 : 3 * h ≤ forwardMomentsTauStar kl.κ)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmRejFlag prior P hJ s h score k Ec σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior P s h score kl c0') :
    (∀ σ, q ∈ dirKLCompSet prior P hJ s h score σ) ∧
      Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0' :=
  dirKL_comp_of_exact prior q hh hEc0 hκ hK0 h3 hgood hrej hrejKL X.hBx X.hmS X.hstartX X.hlookX X.hKLX X.xe
    X.hauxX X.hauxD hdisp X.hc X.hK X.hnumE X.hnumA X.hs1 X.hs2 X.mS X.mE X.mA X.mK

end Decisions

section Main

variable (S : DirApproxSchedData) {h : ℝ} (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior] (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ}

/-- The cache threshold `E_c` of the schedule is non-negative (from `E_c ≥ c_cov √a_h L_h`). -/
theorem schedEc_nonneg (hhi : h ≤ S.hC) (hEcK : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ S.Ec h) :
    0 ≤ S.Ec h := by
  have h1 : 0 ≤ S.X.cCov * Real.sqrt (S.prec h) * S.tol h := by
    have := S.X.cCov_pos.le
    have := S.sched.retainedCal_one_le_tolerance hhi
    positivity
  exact h1.trans hEcK

/-- **Item (iii) of `prop:predictor-certificate` with the exact-score comparison hypotheses** (`docs/implementation/T5-v3-comp-transfer.md`).
For a history `q` before the first exception, outside the false rejection events, suppose the exact-score comparison at the starting point
`z = q.1`: the starting exponential moment, the starting covariance and the Euler look-ahead second moment (about the exact cache `m_s(z)`) at most
`B_x`, the forward KL to the Euler look-ahead posterior at most `ε`, and an exact auxiliary point `x̄_{k,p}` with second moment at most `B_x`
(within `r` of the exact look-ahead point).  Suppose the computed auxiliary points are within `δ_a` of the exact ones (hypothesis `hdisp`, allowed to
use the accepted tests of the earlier slots), the guards of `lem:shift` (`CompShiftNum`), the margins `mS`, `mE`, `mA`, `mK`, and `hexact`.
Then the coarse step is accepted. -/
theorem dirKLAsm_completeness_of_exact (hB : DirApproxCompBounds S.A) (A : DirApproxV3KLAsmInputs S h prior μ s score N)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    {Bx ε : ℝ} (hBx : 0 ≤ Bx)
    (hmS : PosteriorExpMoment prior s q.1 A.kl.κ A.kl.K0)
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ Bx)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
      (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ Bx)
    (hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ ε)
    (xe : Fin (schedParams S h).K → Posterior.HullIndex (schedParams S h).J → EuclideanSpace ℝ (Fin S.data.d))
    {r δa : ℝ}
    (hauxX : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1) (xe kk pp) ≤ Bx)
    (hauxD : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      ‖xe kk pp - Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))‖ ≤ r)
    (hdisp : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      (∀ τ < (.auxCov kk pp : DirApproxV3KLSlot (schedParams S h)), q ∈ dirApproxV3KLDecisionSet (schedParams S h)
        (schedParams_two_le_J S h) s h score τ) →
      ‖dirApproxV3VAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2).toV3 kk pp - xe kk pp‖ ≤ δa)
    {c K R : ℝ} (hc : c ≤ forwardMomentsExp A.kl.κ) (hK : forwardMomentsConst A.kl.κ * (A.kl.K0 + r ^ 2) ≤ K)
    (hnumE : CompShiftNum c K R (6 * h * S.Ec h)) (hnumA : CompShiftNum c K R δa)
    (hs1 : (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ forwardMomentsExp A.kl.κ / 2)
    (hs2 : (Real.exp (3 * h) - 1) ^ 2 / 2 * (forwardMomentsConst A.kl.κ * A.kl.K0) ≤ forwardMomentsExp A.kl.κ / 4)
    (mS : Bx ≤ (schedParams S h).κmom * (schedParams S h).L / 4)
    (mE : 3 * max 1 (4 * compEulerFamilyBound A.kl.κ A.kl.K0 h Bx ε) +
      (Real.sqrt (compEulerFamilyBound A.kl.κ A.kl.K0 h Bx ε) +
        3 * max 1 (4 * compEulerFamilyBound A.kl.κ A.kl.K0 h Bx ε) * (6 * h * S.Ec h) + S.Ec h) ^ 2 ≤
        (schedParams S h).κmom * (schedParams S h).L / 20)
    (mA : 3 * max 1 (4 * Bx) + (Real.sqrt Bx + 3 * max 1 (4 * Bx) * δa + S.Ec h) ^ 2 ≤
      (schedParams S h).κmom * (schedParams S h).L / 20)
    (mK : ε + 12 * h * S.Ec h * Real.sqrt Bx + 108 * max 1 (4 * Bx) * h ^ 2 * S.Ec h ^ 2 ≤ c0')
    {r' : ℝ}
    (hr : r' ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J)
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h i,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K t)‖ ≤ r') :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hcomp, hKLg⟩ := dirKL_comp_of_exact prior q hh (schedEc_nonneg S hhi A.hEcK) A.hkl.hκ A.hkl.hK0
    A.hkl.h3κ hgood hrej hrejKL hBx hmS hstartX hlookX hKLX xe hauxX hauxD hdisp hc hK hnumE hnumA hs1 hs2 mS mE mA mK
  exact dirKLAsm_completeness S prior μ s score hB A hlo hhi q hgood hrej hrejKL (hcomp .startCov)
    (fun l => hcomp (.eulerCov l)) (fun kk pp => hcomp (.auxCov kk pp)) hKLg hr hexact


/-- **Item (iii) with the exact-score comparison and the wide residual** (`lem:wide-residual`): `dirKLAsm_completeness_of_exact` with `hexact` from
`WideCert` (`schedComp_hexact_wide`), for the bundled comparison data `X`. -/
theorem dirKLAsm_completeness_of_exact_wide (hB : DirApproxCompBounds S.A) (A : DirApproxV3KLAsmInputs S h prior μ s score N)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (X : DirKLExactComp prior (schedParams S h) (schedParams_two_le_J S h) s h score A.kl (S.Ec h) c0' q)
    (hdisp : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      (∀ τ < (.auxCov kk pp : DirApproxV3KLSlot (schedParams S h)), q ∈ dirApproxV3KLDecisionSet (schedParams S h)
        (schedParams_two_le_J S h) s h score τ) →
      ‖dirApproxV3VAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2).toV3 kk pp - X.xe kk pp‖ ≤ X.δa)
    (hg : WideCert prior S.sched.common.two_le_J s h S.X.Cstar (S.tol h) S.L2 S.d1 q.1 S.J) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hcomp, hKLg⟩ := X.comp prior hdisp hh (schedEc_nonneg S hhi A.hEcK) A.hkl.hκ A.hkl.hK0 A.hkl.h3κ hgood hrej hrejKL
  exact dirKLAsm_completeness S prior μ s score hB A hlo hhi q hgood hrej hrejKL (hcomp .startCov)
    (fun l => hcomp (.eulerCov l)) (fun kk pp => hcomp (.auxCov kk pp)) hKLg le_rfl
    (schedComp_hexact_wide S prior s h q.1 hlo hhi hg)

end Main

end SqrtDiffusion.Algorithm.DirectApprox
