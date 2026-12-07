import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodSlots

/-!
# The good event of the v3 KL assembly: the deterministic inclusions at the cache, starting and Euler slots

`docs/implementation/T5-v3-good-event.md`.  For a history retained at a slot `σ`:

* `dirKLGood_start_anc`: `Retained startCov ∩ Loc startCov ⊆ Anc startCov` (the cache slot is good, so `‖m̂ - m_s(z)‖ ≤ E_c ≤ R`);
* `dirKLGood_euler_inc`: `Retained (eulerCov l) ⊆ dirKLGoodLoc (eulerCov l) ∩ Anc (eulerCov l)` (the forward moment at the Euler point from the
  starting event; `dirKL_anc_euler`, review finding F1);
* `dirKLGood_nodeMomentConditions`: `mixedTimeMomentConditions` at every quadrature scale with arbitrary `c₀ ≤ forwardMomentsExp κ`, `C₀ D ≥ C(K₀ + d)`
  (`approxKL_nodeMomentConditions` with the exponent and level weakened);
* `dirKLGood_last_locFull`: the localization `dirKLKLLocFull` of the last Euler slot from the starting event, the cache error, the conclusions of the earlier
  slots and **the conclusion of the last Euler slot itself**.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-- **The scalar facts of the deterministic inclusions** (all at the schedule): the starting event is `(1/32, 16 d₁)` and the forward-point side family is weaker
than `(1/10400, 16 d₁)`; `3h` is small; the anchor radii exceed `385 √(17 d₁) + 2 E_c`. -/
structure DirKLGoodNum (h d1 Ec : ℝ) (k : DirKLConsts) (kn kv : DirKLNodeConsts) : Prop where
  hd1 : 1 ≤ d1
  hh : 0 ≤ h
  h3 : 3 * h ≤ 1 / 65
  h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048
  hsmall : (Real.exp (3 * h) - 1) * Ec ≤ 1
  hstart32 : 1 / 32 ≤ k.cs ∧ k.Ks ≤ 16 * d1
  hcf : k.cf ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)
  hKf : 16 * d1 ≤ k.Kf
  hRs : 385 * Real.sqrt (17 * d1) + 2 * Ec ≤ k.R
  hRn : 385 * Real.sqrt (17 * d1) + 2 * Ec ≤ kn.R
  hRv : 385 * Real.sqrt (17 * d1) + 2 * Ec ≤ kv.R

section Weak

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Node moment conditions of the forward KL test with arbitrary constants**: `approxKL_nodeMomentConditions` with `c₀ ≤ forwardMomentsExp κ` and
`forwardMomentsConst κ (K₀ + d) ≤ C₀ D`. -/
theorem dirKLGood_nodeMomentConditions {s κ K0 d1 L vp c0 C0 D : ℝ} {z cache : EuclideanSpace ℝ ι} {J : ℕ}
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) (hd1L : d1 ≤ L)
    (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 1 + min (κ / 2) 1)
    (hcov0 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hnode : ∀ j : Fin (J + 2), j ≠ 0 →
      Tests.approxMomTarget prior s (Tests.approxKLScale vp J j) cache (Tests.approxKLPoint vp J z cache j) ≤ L)
    (hc0 : c0 ≤ Posterior.forwardMomentsExp κ)
    (hD : Posterior.forwardMomentsConst κ * (K0 + d1) ≤ C0 * D) (j : Fin (J + 2)) :
    Tests.mixedTimeMomentConditions prior s z cache (Tests.approxKLScale vp J j) c0 C0 D L := by
  have hv1 := Tests.one_le_approxKLScale hvp1 J j
  have hvle := Tests.approxKLScale_le hvp1 J j
  have hv2 : Tests.approxKLScale vp J j ≤ 1 + min (κ / 2) 1 := hvle.trans hvp2
  have hv2' : Tests.approxKLScale vp J j ≤ 2 := by have := min_le_right (κ / 2) 1; linarith
  have hvpos : 0 < Tests.approxKLScale vp J j := by linarith
  have hexp := Tests.posteriorExpMoment_cachedEuler prior hκ hK0 hm hcache hv1 hv2
  have hexp' := (hexp.mono hc0).mono_budget hD
  have hpt : Tests.approxKLPoint vp J z cache j = Tests.cachedEulerPoint z cache (Tests.approxKLScale vp J j) := rfl
  have h0 : Tests.approxKLScale vp J ((0 : Fin (J + 2)) : ℕ) = 1 := Tests.approxKLScale_zero vp J
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      rw [h0]
      have : Tests.mixedTimeMeanOffset prior s z cache 1 = Channel.posteriorMean prior s z - cache := by
        simp [Tests.mixedTimeMeanOffset, Tests.cachedEulerPoint]
      rw [this, norm_sub_rev]
      exact hcache.trans hd1L
    · have := (Tests.approxMom_momentImplied_certificates prior s _ hv1 hv2' cache
        (Tests.cachedEulerPoint z cache (Tests.approxKLScale vp J j))).2.1
      have h2 := hnode j hj
      rw [hpt] at h2
      exact this.trans h2
  · rw [Tests.mixedTimeCovarianceMatrix_eq_scaled prior s z cache hvpos]
    by_cases hj : j = 0
    · subst hj
      rw [h0]
      simp only [inv_one, one_pow, one_smul, Real.log_one, add_zero, Tests.cachedEulerPoint, sub_self, zero_smul]
      exact hcov0
    · have := (Tests.approxMom_momentImplied_certificates prior s _ hv1 hv2' cache
        (Tests.cachedEulerPoint z cache (Tests.approxKLScale vp J j))).1
      have h2 := hnode j hj
      rw [hpt] at h2
      change Real.sqrt (Posterior.frobeniusSq (Tests.testedBaseCovariance prior s _ _)) ≤ L
      rw [Tests.frobenius_testedBaseCovariance]
      exact this.trans h2
  · simpa [Tests.mixedTimeResidual, Tests.fluctuationStatistic, Posterior.channelExpMomentStatistic,
      Posterior.eulerTiltStatistic] using hexp'.1
  · have h := hexp'.2
    refine le_of_eq_of_le ?_ h
    simp [Tests.mixedTimeResidual, Tests.fluctuationStatistic, Posterior.channelExpMomentStatistic,
      Posterior.eulerTiltStatistic]

/-- **Node moment conditions of the forward KL test from the exponential moments at the Euler points**: the same as `dirKLGood_nodeMomentConditions` with the
exponential moment bound at every quadrature point `(c₀, C₀ D)` taken as a hypothesis (supplied by `dirKLGood_euler_loc`: exponent `≤ 1/10400`, level `16 d₁`). -/
theorem dirKLGood_nodeMomentConditions' {s d1 L vp c0 C0 D : ℝ} {z cache : EuclideanSpace ℝ ι} {J : ℕ}
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) (hd1L : d1 ≤ L)
    (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 2)
    (hcov0 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hnode : ∀ j : Fin (J + 2), j ≠ 0 →
      Tests.approxMomTarget prior s (Tests.approxKLScale vp J j) cache (Tests.approxKLPoint vp J z cache j) ≤ L)
    (hexp : ∀ j : Fin (J + 2), Posterior.PosteriorExpMoment prior (s + Real.log (Tests.approxKLScale vp J j))
      (Tests.cachedEulerPoint z cache (Tests.approxKLScale vp J j)) c0 (C0 * D)) (j : Fin (J + 2)) :
    Tests.mixedTimeMomentConditions prior s z cache (Tests.approxKLScale vp J j) c0 C0 D L := by
  have hv1 := Tests.one_le_approxKLScale hvp1 J j
  have hv2' : Tests.approxKLScale vp J j ≤ 2 := (Tests.approxKLScale_le hvp1 J j).trans hvp2
  have hvpos : 0 < Tests.approxKLScale vp J j := by linarith
  have hexp' := hexp j
  have hpt : Tests.approxKLPoint vp J z cache j = Tests.cachedEulerPoint z cache (Tests.approxKLScale vp J j) := rfl
  have h0 : Tests.approxKLScale vp J ((0 : Fin (J + 2)) : ℕ) = 1 := Tests.approxKLScale_zero vp J
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      rw [h0]
      have : Tests.mixedTimeMeanOffset prior s z cache 1 = Channel.posteriorMean prior s z - cache := by
        simp [Tests.mixedTimeMeanOffset, Tests.cachedEulerPoint]
      rw [this, norm_sub_rev]
      exact hcache.trans hd1L
    · have := (Tests.approxMom_momentImplied_certificates prior s _ hv1 hv2' cache
        (Tests.cachedEulerPoint z cache (Tests.approxKLScale vp J j))).2.1
      have h2 := hnode j hj
      rw [hpt] at h2
      exact this.trans h2
  · rw [Tests.mixedTimeCovarianceMatrix_eq_scaled prior s z cache hvpos]
    by_cases hj : j = 0
    · subst hj
      rw [h0]
      simp only [inv_one, one_pow, one_smul, Real.log_one, add_zero, Tests.cachedEulerPoint, sub_self, zero_smul]
      exact hcov0
    · have := (Tests.approxMom_momentImplied_certificates prior s _ hv1 hv2' cache
        (Tests.cachedEulerPoint z cache (Tests.approxKLScale vp J j))).1
      have h2 := hnode j hj
      rw [hpt] at h2
      change Real.sqrt (Posterior.frobeniusSq (Tests.testedBaseCovariance prior s _ _)) ≤ L
      rw [Tests.frobenius_testedBaseCovariance]
      exact this.trans h2
  · simpa [Tests.mixedTimeResidual, Tests.fluctuationStatistic, Posterior.channelExpMomentStatistic,
      Posterior.eulerTiltStatistic] using hexp'.1
  · have h := hexp'.2
    refine le_of_eq_of_le ?_ h
    simp [Tests.mixedTimeResidual, Tests.fluctuationStatistic, Posterior.channelExpMomentStatistic,
      Posterior.eulerTiltStatistic]

end Weak

section Slots

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams} {d1 : ℝ}

/-- A history retained at `σ` has the side conditions and no false decision at every earlier slot. -/
theorem dirKLGood_retained_before {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι} {σ : DirApproxV3KLSlot P}
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ) {τ : DirApproxV3KLSlot P} (hτ : τ < σ) :
    q ∈ dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl τ ∧
      q ∉ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl τ := hret.2 τ hτ

/-- A history retained at `σ` has accepted at every earlier slot. -/
theorem dirKLGood_retained_decision {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι} {σ : DirApproxV3KLSlot P}
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ) {τ : DirApproxV3KLSlot P} (hτ : τ < σ) :
    q ∈ dirApproxV3KLDecisionSet P hJ s h score τ := hret.1 τ hτ

/-- The cache error `≤ E_c` of a history retained at a slot after the cache. -/
theorem dirKLGood_retained_cache {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι} {σ : DirApproxV3KLSlot P}
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ) (hσ : (.cache : DirApproxV3KLSlot P) < σ) :
    ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec :=
  (dirKLGood_retained_before prior hret hσ).1.2

/-- The starting event `(1/32, 16 d₁)` of a history retained at a slot after the starting slot. -/
theorem dirKLGood_retained_start {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι} {σ : DirApproxV3KLSlot P}
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ) (hσ : (.startCov : DirApproxV3KLSlot P) < σ)
    (Num : DirKLGoodNum h d1 Ec k kn kv) :
    PosteriorExpMoment prior s q.1 (1 / 32) (16 * d1) :=
  (((dirKLGood_retained_before prior hret hσ).1.1.1).mono Num.hstart32.1).mono_budget Num.hstart32.2

/-- **Anchor accuracy at the starting slot**: a history retained at `startCov` has cache error `≤ E_c ≤ R`. -/
theorem dirKLGood_start_anc {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl .startCov) (hEcR : Ec ≤ k.R) :
    q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv .startCov :=
  (dirKLGood_retained_cache prior hret dirKLGood_cache_lt_start).trans hEcR

/-- **The localization (without the forward KL part) and the anchor accuracy at every Euler slot are deterministic.** -/
theorem dirKLGood_euler_inc (Num : DirKLGoodNum h d1 Ec k kn kv) {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (l : Fin (P.J + 1))
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov l)) :
    q ∈ dirKLGoodLoc prior P hJ s h score k kl (.eulerCov l) ∧
      q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.eulerCov l) := by
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_euler l)
  have hstart := dirKLGood_retained_start prior hret (dirKLGood_start_lt_euler l) Num
  refine ⟨?_, ?_⟩
  · exact (dirKLGood_euler_loc prior P s h q.1 (dirApproxV3Cache score s q.1) Num.hd1 hstart hcache Num.hh Num.h3e
      Num.hsmall Num.hcf l.succ).mono_budget Num.hKf
  · exact dirKLGood_euler_anc prior P s h q.1 (dirApproxV3Cache score s q.1) Num.hd1 hstart hcache Num.hh Num.h3
      Num.hsmall Num.hRs l.succ

/-- **The localization `dirKLKLLocFull` of the last Euler slot** from the starting event `(κ, K₀)`, the cache error, the conclusions of the slots `startCov` and
`eulerCov l` (`l < last`, from the retention) and the conclusion `hlast` of the last Euler slot itself: `mixedTimeMomentConditions` at all `J + 2` quadrature
scales (`dirKLGood_nodeMomentConditions`), the precision condition (a hypothesis on the parameters), the starting moment and the raw cache accuracy. -/
theorem dirKLGood_last_locFull {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov (Fin.last P.J)))
    (hlast : q ∈ dirKLConclSet prior P hJ s h score Ec (.eulerCov (Fin.last P.J)))
    (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (hκs : kl.κ ≤ k.cs) (hKs : k.Ks ≤ kl.K0)
    (hcache2 : Ec ^ 2 ≤ kl.d1) (hd1L : kl.d1 ≤ kl.L)
    (hcov : 3 * (P.κmom * P.L) ≤ kl.L) (hnodeL : 11 * (P.κmom * P.L) ≤ kl.L)
    (hvp : Real.exp (3 * h) ≤ 1 + min (kl.κ / 2) 1) (hh : 0 ≤ h)
    (hc0 : kl.c0 ≤ Posterior.forwardMomentsExp kl.κ)
    (hD : Posterior.forwardMomentsConst kl.κ * (kl.K0 + kl.d1) ≤ kl.C0 * kl.D)
    (hprec : ∀ j : Fin (P.J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) P.a P.J j * 2 ^ 2 * kl.D ≤
      Posterior.conditioningPrecisionThreshold (kl.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (kl.c0 / 2) (kl.C0 + kl.c0) kl.rate)) :
    dirKLKLLocFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 q.1 := by
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_euler (Fin.last P.J))
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hstartLoc : PosteriorExpMoment prior s q.1 kl.κ kl.K0 :=
    (((dirKLGood_retained_before prior hret (dirKLGood_start_lt_euler (Fin.last P.J))).1.1.1).mono hκs).mono_budget hKs
  have hcache2' : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ^ 2 ≤ kl.d1 := by
    have h0 := norm_nonneg (dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1)
    nlinarith
  have hstartC : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ 3 * (P.κmom * P.L) :=
    dirKLGood_conclusion_slot prior (σ := .startCov) (by nofun) (by nofun)
      (dirKLGood_retained_before prior hret (dirKLGood_start_lt_euler (Fin.last P.J))).2
      (dirKLGood_retained_decision prior hret (dirKLGood_start_lt_euler (Fin.last P.J)))
  have hnode : ∀ j : Fin (P.J + 2), j ≠ 0 →
      Tests.approxMomTarget prior s (Tests.approxKLScale (Real.exp (3 * h)) P.J j) (dirApproxV3Cache score s q.1)
        (Tests.approxKLPoint (Real.exp (3 * h)) P.J q.1 (dirApproxV3Cache score s q.1) j) ≤ kl.L := by
    intro j hj
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    by_cases hl : l = Fin.last P.J
    · subst hl
      have : Tests.approxMomTarget prior s (dirApproxV3KLScale P h (Fin.last P.J).succ) (dirApproxV3Cache score s q.1)
          (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) (Fin.last P.J).succ) ≤ 11 * (P.κmom * P.L) := hlast
      exact this.trans hnodeL
    · have hlt : l < Fin.last P.J := lt_of_le_of_ne (Fin.le_last l) hl
      have hlt' : (.eulerCov l : DirApproxV3KLSlot P) < .eulerCov (Fin.last P.J) := dirKLGood_euler_lt_euler hlt
      have hc := dirKLGood_conclusion_slot prior (σ := .eulerCov l) (by nofun) (by nofun)
        (dirKLGood_retained_before prior hret hlt').2 (dirKLGood_retained_decision prior hret hlt')
      have : Tests.approxMomTarget prior s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s q.1)
          (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤ 11 * (P.κmom * P.L) := hc
      exact this.trans hnodeL
  refine ⟨⟨fun j => dirKLGood_nodeMomentConditions prior hκ hK0 hstartLoc hcache2' hd1L (Real.one_le_exp (by linarith)) hvp
    (hstartC.trans hcov) hnode hc0 hD j, hprec⟩, hstartLoc, hcache2'⟩

/-- **The localization `dirKLKLLocFull` of the last Euler slot, with the forward moments at exponent `≤ 1/10400`**: as `dirKLGood_last_locFull`, but the exponential moment
bound at every quadrature point is `dirKLGood_euler_loc` (exponent `c₀ ≤ 1/131 · 16 d₁/(40 d₁ + 1218)`, level `16 d₁ ≤ C₀ D`) instead of the
`forwardMomentsExp κ` of `lem:forward-posterior-moments` (which is smaller and so would force `c₀ ≤ 1/1536`). -/
theorem dirKLGood_last_locFull' (Num : DirKLGoodNum h d1 Ec k kn kv) {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov (Fin.last P.J)))
    (hlast : q ∈ dirKLConclSet prior P hJ s h score Ec (.eulerCov (Fin.last P.J)))
    (hκs : kl.κ ≤ k.cs) (hKs : k.Ks ≤ kl.K0)
    (hcache2 : Ec ^ 2 ≤ kl.d1) (hd1L : kl.d1 ≤ kl.L)
    (hcov : 3 * (P.κmom * P.L) ≤ kl.L) (hnodeL : 11 * (P.κmom * P.L) ≤ kl.L)
    (hc0 : kl.c0 ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1))
    (hD : 16 * d1 ≤ kl.C0 * kl.D)
    (hprec : ∀ j : Fin (P.J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) P.a P.J j * 2 ^ 2 * kl.D ≤
      Posterior.conditioningPrecisionThreshold (kl.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (kl.c0 / 2) (kl.C0 + kl.c0) kl.rate)) :
    dirKLKLLocFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 q.1 := by
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_euler (Fin.last P.J))
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hstart := dirKLGood_retained_start prior hret (dirKLGood_start_lt_euler (Fin.last P.J)) Num
  have hstartLoc : PosteriorExpMoment prior s q.1 kl.κ kl.K0 :=
    (((dirKLGood_retained_before prior hret (dirKLGood_start_lt_euler (Fin.last P.J))).1.1.1).mono hκs).mono_budget hKs
  have hcache2' : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ^ 2 ≤ kl.d1 := by
    have h0 := norm_nonneg (dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1)
    nlinarith
  have hstartC : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ 3 * (P.κmom * P.L) :=
    dirKLGood_conclusion_slot prior (σ := .startCov) (by nofun) (by nofun)
      (dirKLGood_retained_before prior hret (dirKLGood_start_lt_euler (Fin.last P.J))).2
      (dirKLGood_retained_decision prior hret (dirKLGood_start_lt_euler (Fin.last P.J)))
  have hnode : ∀ j : Fin (P.J + 2), j ≠ 0 →
      Tests.approxMomTarget prior s (Tests.approxKLScale (Real.exp (3 * h)) P.J j) (dirApproxV3Cache score s q.1)
        (Tests.approxKLPoint (Real.exp (3 * h)) P.J q.1 (dirApproxV3Cache score s q.1) j) ≤ kl.L := by
    intro j hj
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    by_cases hl : l = Fin.last P.J
    · subst hl
      have : Tests.approxMomTarget prior s (dirApproxV3KLScale P h (Fin.last P.J).succ) (dirApproxV3Cache score s q.1)
          (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) (Fin.last P.J).succ) ≤ 11 * (P.κmom * P.L) := hlast
      exact this.trans hnodeL
    · have hlt : l < Fin.last P.J := lt_of_le_of_ne (Fin.le_last l) hl
      have hlt' : (.eulerCov l : DirApproxV3KLSlot P) < .eulerCov (Fin.last P.J) := dirKLGood_euler_lt_euler hlt
      have hc := dirKLGood_conclusion_slot prior (σ := .eulerCov l) (by nofun) (by nofun)
        (dirKLGood_retained_before prior hret hlt').2 (dirKLGood_retained_decision prior hret hlt')
      have : Tests.approxMomTarget prior s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s q.1)
          (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤ 11 * (P.κmom * P.L) := hc
      exact this.trans hnodeL
  have hexp : ∀ j : Fin (P.J + 2), PosteriorExpMoment prior (s + Real.log (Tests.approxKLScale (Real.exp (3 * h)) P.J j))
      (Tests.cachedEulerPoint q.1 (dirApproxV3Cache score s q.1) (Tests.approxKLScale (Real.exp (3 * h)) P.J j))
      kl.c0 (kl.C0 * kl.D) := by
    intro j
    have := dirKLGood_euler_loc prior P s h q.1 (dirApproxV3Cache score s q.1) Num.hd1 hstart hcache Num.hh Num.h3e
      Num.hsmall hc0 j
    have e : dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) j =
        Tests.cachedEulerPoint q.1 (dirApproxV3Cache score s q.1) (Tests.approxKLScale (Real.exp (3 * h)) P.J j) := rfl
    exact this.mono_budget hD
  have hvp2 : Real.exp (3 * h) ≤ 2 := by have := Num.h3e; linarith
  refine ⟨⟨fun j => dirKLGood_nodeMomentConditions' prior hcache2' hd1L (Real.one_le_exp (by linarith [Num.hh])) hvp2
    (hstartC.trans hcov) hnode hexp j, hprec⟩, hstartLoc, hcache2'⟩

end Slots

end SqrtDiffusion.Algorithm.DirectApprox
