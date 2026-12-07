import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLEulerMultTransfer
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCompTransferAsm

/-!
# Item (iii) with the exact-score comparison data, multiplicative `lem:kl-euler-moments`

`docs/implementation/T5-v3-euler-mult.md`.  `dirKL_comp_of_exact`, `DirKLExactComp` and `DirKLExactComp.comp` (`DirApproxV3KLCompTransferAsm`) with the margin `mE`
stated for `compEulerFamilyBoundMult` (`e^ε (e^{γ̄R*} B_x + B_x)`) instead of the additive `compEulerFamilyBound`, with `0 < B_x`, and without `hs2`.
Everything else (guards, `mS`, `mA`, `mK`, ordered induction) is unchanged.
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

/-- **The comparison hypotheses at the computed points from the exact-score comparison, multiplicative `lem:kl-euler-moments`**
(`dirKL_comp_of_exact` with `mE` for `compEulerFamilyBoundMult`, `0 < B_x`, and without `hs2`). -/
theorem dirKL_comp_of_exact_mult {c0' : ℝ} (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hh : 0 < h) (hEc0 : 0 ≤ Ec)
    (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (h3 : 3 * h ≤ forwardMomentsTauStar kl.κ)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmRejFlag prior P hJ s h score k Ec σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior P s h score kl c0')
    {Bx ε : ℝ} (hBx : 0 < Bx)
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
    (mS : Bx ≤ P.κmom * P.L / 4)
    (mE : 3 * max 1 (4 * compEulerFamilyBoundMult kl.κ kl.K0 h Bx ε) +
      (Real.sqrt (compEulerFamilyBoundMult kl.κ kl.K0 h Bx ε) +
        3 * max 1 (4 * compEulerFamilyBoundMult kl.κ kl.K0 h Bx ε) * (6 * h * Ec) + Ec) ^ 2 ≤ P.κmom * P.L / 20)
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
      have := compTransfer_hAE_family_mult prior hκ hK0 hmS hh.le h3 hBx hstartX hlookX hKLX hs1 hEc0 hcache hc hKr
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


/-- **The exact-score comparison data of `prop:predictor-certificate`(iii), multiplicative form**: `DirKLExactComp` with `0 < B_x`, without `hs2`, and with the margin `mE` for
the multiplicative bound `compEulerFamilyBoundMult κ K₀ h B_x ε = e^ε (e^{γ̄R*(B_x)} B_x + B_x)` of `lem:kl-euler-moments`
(`γ̄ R* ≲ γ̄ (K₀ + log₊(1/B_x))`, so `mE` has no `𝔡₁²`-sized term; the window of the additive form is gone). -/
structure DirKLExactCompMult (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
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
  hBx : 0 < Bx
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
  mS : Bx ≤ P.κmom * P.L / 4
  mE : 3 * max 1 (4 * compEulerFamilyBoundMult kl.κ kl.K0 h Bx ε) +
    (Real.sqrt (compEulerFamilyBoundMult kl.κ kl.K0 h Bx ε) +
      3 * max 1 (4 * compEulerFamilyBoundMult kl.κ kl.K0 h Bx ε) * (6 * h * Ec) + Ec) ^ 2 ≤ P.κmom * P.L / 20
  mA : 3 * max 1 (4 * Bx) + (Real.sqrt Bx + 3 * max 1 (4 * Bx) * δa + Ec) ^ 2 ≤ P.κmom * P.L / 20
  mK : ε + 12 * h * Ec * Real.sqrt Bx + 108 * max 1 (4 * Bx) * h ^ 2 * Ec ^ 2 ≤ c0'

/-- `dirKL_comp_of_exact_mult` for the bundled data. -/
theorem DirKLExactCompMult.comp {c0' : ℝ} {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (X : DirKLExactCompMult prior P hJ s h score kl Ec c0' q)
    (hdisp : ∀ (kk : Fin P.K) (pp : Posterior.HullIndex P.J),
      (∀ τ < (.auxCov kk pp : DirApproxV3KLSlot P), q ∈ dirApproxV3KLDecisionSet P hJ s h score τ) →
      ‖dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk pp - X.xe kk pp‖ ≤ X.δa)
    (hh : 0 < h) (hEc0 : 0 ≤ Ec) (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (h3 : 3 * h ≤ forwardMomentsTauStar kl.κ)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmRejFlag prior P hJ s h score k Ec σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior P s h score kl c0') :
    (∀ σ, q ∈ dirKLCompSet prior P hJ s h score σ) ∧
      Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0' :=
  dirKL_comp_of_exact_mult prior q hh hEc0 hκ hK0 h3 hgood hrej hrejKL X.hBx X.hmS X.hstartX X.hlookX X.hKLX X.xe
    X.hauxX X.hauxD hdisp X.hc X.hK X.hnumE X.hnumA X.hs1 X.mS X.mE X.mA X.mK

end Decisions

end SqrtDiffusion.Algorithm.DirectApprox
