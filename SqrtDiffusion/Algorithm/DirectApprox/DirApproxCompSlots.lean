import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropMixed
import SqrtDiffusion.Tests.MixedTimeShiftCompleteness

/-! # Completeness (iii): the executed tests accept, slot by slot (deterministic part)

For the direct coarse step, `dirApprox_accepted_iff` (`DirApproxProgVirtual`) writes the decision of the actual
program as the conjunction of the decisions `dirApproxDecision σ` at the slots (the starting covariance test,
the Euler look-ahead test, the mixed-time test, the second moment tests at the auxiliary points of all rounds) and
`dirApproxResidualDecision`.  This file proves each slot decision `true` from

* the same side conditions as the soundness (false acceptance) analysis
  (`DirPropMomScore`, `PosteriorExpMoment`, prescribed score errors), the draw lying outside the exceptional set
  (`dirPropMomBad`, `dirPropMixedBad`), and
* a completeness bound for the exact quantity tested at the *computed* nominal point of the virtual chain
  (`dirApproxVEulerPoint`, `dirApproxVAuxPoint`, the virtual cache).

These are the false rejection analogues of `dirProp_start_flag_subset'`, `dirProp_euler_flag_subset`,
`dirProp_aux_flag_subset`, `dirProp_mixed_flag_subset`: a rejection with the side conditions and the small exact
quantity forces the draw into the exceptional set.  The probability of the exceptional sets is
`dirPropMomBad_measure_le`, `dirPropMixedBad_measure_le` (not repeated).  The exact-to-computed transfer of the
tested quantity at the Euler point and of the mixed-time Jeffreys divergence is
`dirComp_euler_target_le`, `dirComp_mixed_jeffreys_le`; at the auxiliary points it is a hypothesis.
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly SqrtDiffusion.Tests
universe u

section Moment
variable {ι : Type u} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {k : DirPropConsts}

/-- **Completeness of the second moment test off the exceptional set.**  A draw `g` at a nominal point `x` with
cache `cache`, the exponential moment bound at `x`, the score side conditions, outside `dirPropMomBad`, and
`|A_{u,x}|_F ≤ κ L/20`, gives `Ŝ_mom ≤ κ L`: the test accepts. -/
theorem dirComp_mom_statistic_le (hG : DirPropMomGuards P k)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (s v u : ℝ) (hu : u = s + Real.log v) (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (x cache : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov)
    (hloc : PosteriorExpMoment prior u x (1 / 32) k.K)
    (g : DirApproxCovSeed ι P.Jcov)
    (hside : DirPropMomScore prior P k field u x g)
    (hgood : g ∉ dirPropMomBad prior P k field u x i₀)
    (hA : Tests.approxMomTarget prior s v cache x ≤ P.κmom * P.L / 20) :
    Tests.approxMomStatistic field s v P.a x (Oracle.anchorEstimate field u P.a x g.1)
      cache P.Jcov i₀ g.2 ≤ P.κmom * P.L := by
  classical
  subst hu
  have hg1 : g.1 ∉ Oracle.fineOracleException prior (s + Real.log v) P.a k.p k.D k.κA x := fun h =>
    hgood (Or.inl ⟨h, mem_univ _⟩)
  have hA0 : g.1 ∈ dirPropAnchorGood prior P k field (s + Real.log v) x := ⟨hg1, hside.1⟩
  have hgb : g.2 ∉ Tests.approxMomGaussianBad prior (s + Real.log v) P.a k.p (1 / 32) k.C₀ k.rate k.D k.B
      k.R k.κp x (Oracle.anchorEstimate field (s + Real.log v) P.a x g.1) P.Jcov i₀ := fun h =>
    hgood (Or.inr ⟨hA0, h⟩)
  have hacc' := (Oracle.fine_prescribed_estimate_accuracy prior (s + Real.log v) P.a k.p (1 / 32) k.K k.D k.R
    k.κA k.δ0 hG.ha hG.hp (by norm_num) hG.hK1 hG.hDlower hG.hκA hG.hsmall hG.hradius hG.hδ0 x field
    hloc.1 hloc.2).2.2 g.1 hg1 hside.1
  have hR2 : ‖Oracle.anchorEstimate field (s + Real.log v) P.a x g.1 -
      Channel.posteriorMean prior (s + Real.log v) x‖ ≤ k.R := hacc'.2.trans (by linarith [hG.hR])
  have hR3 : ‖Oracle.anchorEstimate field (s + Real.log v) P.a x g.1 -
      Channel.posteriorMean prior (s + Real.log v) x‖ ≤ Real.sqrt (Posterior.conditioningCoarseRadiusSq
        (Posterior.conditioningRadiusCoefficient (1 / 32) k.C₀ k.rate) k.D k.p) := hR2.trans hG.hRrad
  have hguar := (Tests.approxMom_gaussian_guarantee prior field s v P.a k.p (1 / 32) k.K k.C₀ k.rate k.D k.B
    k.R k.κp k.cCov P.κmom P.L x (Oracle.anchorEstimate field (s + Real.log v) P.a x g.1) cache hv1 hv2
    hG.ha hG.hp (by norm_num) hG.hrate hG.hD hG.hK1 hG.hKD hloc.1 hloc.2 hG.hprec hG.hB hG.hfloor hR3
    hG.hR hG.hlikelihood hG.hcut hG.hκp hR2 P.Jcov hG.hJ i₀ hG.hL hG.hCov hG.hκ hG.hθ hG.hE hG.hρ).2
    g.2 hgb hside.2
  exact hguar.2 hA

/-- **Completeness at the starting point, off the exceptional set.**  A draw `g` at `(s, z)` outside
`dirPropMomBad` with the side conditions and `|C_s(z)|_F ≤ κ L/4` accepts (the covariance statistic is at most
`κ L`), and the retained probe (the cache) has accuracy `offset + slope · 3 κ L`
(`Tests.approxMomStart_gaussian_guarantee`: the cache accuracy is a consequence of acceptance). -/
theorem dirComp_start_statistic_le (hG : DirPropMomGuards P k)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (s : ℝ) (z : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov)
    (hloc : PosteriorExpMoment prior s z (1 / 32) k.K)
    (g : DirApproxCovSeed ι P.Jcov)
    (hside : DirPropMomScore prior P k field s z g)
    (hgood : g ∉ dirPropMomBad prior P k field s z i₀)
    (hC : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤
      P.κmom * P.L / 4) :
    Tests.covarianceEstimateStatistic field s P.a z (Oracle.anchorEstimate field s P.a z g.1)
        P.Jcov g.2 ≤ P.κmom * P.L ∧
      ‖Tests.approxMomRetainedProbe field s P.a z (Oracle.anchorEstimate field s P.a z g.1) P.Jcov i₀ g.2 -
        Channel.posteriorMean prior s z‖ ≤
      Tests.approxMomProbeOffset P.a k.p (1 / 32) k.R k.cCov P.L k.κp +
        Tests.approxMomProbeSlope P.a k.p (1 / 32) k.κp * (3 * (P.κmom * P.L)) := by
  classical
  have hg1 : g.1 ∉ Oracle.fineOracleException prior s P.a k.p k.D k.κA z := fun h =>
    hgood (Or.inl ⟨h, mem_univ _⟩)
  have hA0 : g.1 ∈ dirPropAnchorGood prior P k field s z := ⟨hg1, hside.1⟩
  have hgb : g.2 ∉ Tests.approxMomGaussianBad prior s P.a k.p (1 / 32) k.C₀ k.rate k.D k.B
      k.R k.κp z (Oracle.anchorEstimate field s P.a z g.1) P.Jcov i₀ := fun h => hgood (Or.inr ⟨hA0, h⟩)
  have hacc' := (Oracle.fine_prescribed_estimate_accuracy prior s P.a k.p (1 / 32) k.K k.D k.R
    k.κA k.δ0 hG.ha hG.hp (by norm_num) hG.hK1 hG.hDlower hG.hκA hG.hsmall hG.hradius hG.hδ0 z field
    hloc.1 hloc.2).2.2 g.1 hg1 hside.1
  have hR2 : ‖Oracle.anchorEstimate field s P.a z g.1 - Channel.posteriorMean prior s z‖ ≤ k.R :=
    hacc'.2.trans (by linarith [hG.hR])
  have hR3 : ‖Oracle.anchorEstimate field s P.a z g.1 - Channel.posteriorMean prior s z‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq
        (Posterior.conditioningRadiusCoefficient (1 / 32) k.C₀ k.rate) k.D k.p) := hR2.trans hG.hRrad
  have hguar := (Tests.approxMomStart_gaussian_guarantee prior field s P.a k.p (1 / 32) k.K k.C₀ k.rate
    k.D k.B k.R k.κp k.cCov P.κmom P.L z (Oracle.anchorEstimate field s P.a z g.1)
    hG.ha hG.hp (by norm_num) hG.hrate hG.hD hG.hK1 hG.hKD hloc.1 hloc.2 hG.hprec hG.hB hG.hfloor hR3
    hG.hR hG.hlikelihood hG.hcut hG.hκp hR2 P.Jcov hG.hJ i₀ hG.hL hG.hCov hG.hκ hG.hθ hG.hE hG.hρ).2
    g.2 hgb hside.2
  have hacc := hguar.2 hC
  exact ⟨hacc, (hguar.1 hacc).2.1⟩

end Moment

/-! ### The decisions of the virtual chain -/

section Decisions
variable {ι : Type u} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {k : DirPropConsts}
variable (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)

/-- **Decision at the starting slot is `true`**, and the cache has accuracy `offset + slope · 3κL`. -/
theorem dirComp_decision_startCov (hG : DirPropMomGuards P k)
    (hloc : PosteriorExpMoment prior s z (1 / 32) k.K)
    (hside : DirPropMomScore prior P k (Oracle.normalizedField score) s z sd.startCov)
    (hgood : sd.startCov ∉ dirPropMomBad prior P k (Oracle.normalizedField score) s z ⟨0, hG.hJ⟩)
    (hC : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤
      P.κmom * P.L / 4) :
    dirApproxDecision P hJ s h score z sd .startCov = true ∧
      ‖dirApproxVCache P s score z sd - Channel.posteriorMean prior s z‖ ≤
        Tests.approxMomProbeOffset P.a k.p (1 / 32) k.R k.cCov P.L k.κp +
          Tests.approxMomProbeSlope P.a k.p (1 / 32) k.κp * (3 * (P.κmom * P.L)) := by
  have hst := dirComp_start_statistic_le hG (field := Oracle.normalizedField score) s z ⟨0, hG.hJ⟩ hloc
    sd.startCov hside hgood hC
  refine ⟨?_, ?_⟩
  · show approxAccepts (dirApproxVStart P s score z sd).run.statistic P.κmom P.L = true
    rw [dirCert_startStat_eq P s score z sd]
    exact (approxAccepts_iff _ _ _).2 hst.1
  · rw [dirProp_cache_eq_retained s score hG.hJ z sd]
    exact hst.2

/-- **Decision at the Euler look-ahead slot is `true`** from `|A|_F ≤ κ L/20` at the computed Euler point. -/
theorem dirComp_decision_eulerCov (hG : DirPropMomGuards P k) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hloc : PosteriorExpMoment prior (s + 3 * h) (dirApproxVEulerPoint P s h score z sd) (1 / 32) k.K)
    (hside : DirPropMomScore prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd) sd.eulerCov)
    (hgood : sd.eulerCov ∉ dirPropMomBad prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd) ⟨0, hG.hJ⟩)
    (hA : Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
      (dirApproxVEulerPoint P s h score z sd) ≤ P.κmom * P.L / 20) :
    dirApproxDecision P hJ s h score z sd .eulerCov = true := by
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv2 : Real.exp (3 * h) ≤ 2 := by
    calc Real.exp (3 * h) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h3
      _ = 2 := Real.exp_log (by norm_num)
  have hst := dirComp_mom_statistic_le hG (field := Oracle.normalizedField score) s (Real.exp (3 * h))
    (s + 3 * h) (by rw [Real.log_exp]) hv1 hv2 (dirApproxVEulerPoint P s h score z sd)
    (dirApproxVCache P s score z sd) ⟨0, hG.hJ⟩ hloc sd.eulerCov hside hgood hA
  show approxAccepts (dirApproxVEulerStat P s h score z sd) P.κmom P.L = true
  rw [dirCert_eulerStat_eq P s h score z sd hG.hJ]
  exact (approxAccepts_iff _ _ _).2 hst

/-- **Decision at the auxiliary slot `(k, p)` is `true`** from `|A|_F ≤ κ L/20` at the computed auxiliary point. -/
theorem dirComp_decision_auxCov (hG : DirPropMomGuards P k) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (kk : ℕ) (p : Posterior.HullIndex P.J)
    (hloc : PosteriorExpMoment prior (s + 3 * h) (dirApproxVAuxPoint P hJ s h score z sd kk p) (1 / 32) k.K)
    (hside : DirPropMomScore prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score z sd kk p) (sd.auxCov kk p))
    (hgood : sd.auxCov kk p ∉ dirPropMomBad prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score z sd kk p) ⟨0, hG.hJ⟩)
    (hA : Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
      (dirApproxVAuxPoint P hJ s h score z sd kk p) ≤ P.κmom * P.L / 20) :
    dirApproxAccAux P hJ s h score z sd kk p := by
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv2 : Real.exp (3 * h) ≤ 2 := by
    calc Real.exp (3 * h) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h3
      _ = 2 := Real.exp_log (by norm_num)
  have hst := dirComp_mom_statistic_le hG (field := Oracle.normalizedField score) s (Real.exp (3 * h))
    (s + 3 * h) (by rw [Real.log_exp]) hv1 hv2 (dirApproxVAuxPoint P hJ s h score z sd kk p)
    (dirApproxVCache P s score z sd) ⟨0, hG.hJ⟩ hloc (sd.auxCov kk p) hside hgood hA
  show approxAccepts (dirApproxVAuxStat P hJ s h score z sd kk p) P.κmom P.L = true
  rw [dirCert_auxStat_eq P hJ s h score z sd hG.hJ kk p]
  exact (approxAccepts_iff _ _ _).2 hst

/-- **Decision at the mixed-time slot is `true`**: the draw is outside the exceptional set
`dirPropMixedBad` (exact statistic within `e B_src` of the Jeffreys divergence), the computed statistic is
within `η_mix` of the exact one, and the Jeffreys divergence at the computed Euler point is at most `j_c` with
`j_c + e B_src + η_mix ≤ κ_mix ℓ_mix` (the mixed-time margin `eq:mixed-time-margin`). -/
theorem dirComp_decision_mixed (kk : DirPropMixedConsts) (jc : ℝ)
    (hgood : sd.mixed ∉ dirPropMixedBad prior s h (P := P) (k := kk) z (dirApproxVCache P s score z sd))
    (hscore : |approximateMixedTimeStatistic (Oracle.normalizedField score) s z
        (dirApproxVCache P s score z sd) (Real.exp (3 * h)) P.a sd.mixed -
      exactMixedTimeStatistic prior s z (dirApproxVCache P s score z sd) (Real.exp (3 * h)) P.a
        sd.mixed| ≤ kk.ηmix)
    (hjc : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd))).toReal ≤ jc)
    (hmargin : jc + Real.exp 1 * mixedTimeSourceBudget h kk.p kk.c0 kk.C0 kk.rate kk.D kk.Lcov +
      kk.ηmix ≤ P.κmix * P.ℓmix) :
    dirApproxDecision P hJ s h score z sd .mixed = true := by
  show approxAccepts (dirApproxVMixed P s h score z sd).statistic P.κmix P.ℓmix = true
  rw [approxAccepts_iff]
  have h3 : (dirApproxVMixed P s h score z sd).statistic =
      approximateMixedTimeStatistic (Oracle.normalizedField score) s z
        (dirApproxVCache P s score z sd) (Real.exp (3 * h)) P.a sd.mixed := rfl
  rw [h3]
  have hnb : |exactMixedTimeStatistic prior s z (dirApproxVCache P s score z sd)
      (Real.exp (3 * h)) P.a sd.mixed -
      (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
        (cachedEulerPoint z (dirApproxVCache P s score z sd) (Real.exp (3 * h))))).toReal| ≤
      Real.exp 1 * mixedTimeSourceBudget h kk.p kk.c0 kk.C0 kk.rate kk.D kk.Lcov := le_of_not_gt hgood
  have hlog : s + Real.log (Real.exp (3 * h)) = s + 3 * h := by rw [Real.log_exp]
  rw [hlog] at hnb
  have hE : dirApproxVEulerPoint P s h score z sd =
      cachedEulerPoint z (dirApproxVCache P s score z sd) (Real.exp (3 * h)) := rfl
  rw [hE] at hjc
  have e1 := (abs_le.mp hnb).2
  have e2 := (abs_le.mp hscore).2
  linarith

end Decisions
end SqrtDiffusion.Algorithm.DirectApprox
