import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertGoodMeasure
import SqrtDiffusion.Tests.ApproxMoment.History
import SqrtDiffusion.Oracle.ApproximateEstimates

/-!
# Direct route, propagation: the fresh-draw budget of a second moment stage

Manuscript: `predictor_approximate_scores.tex`, proof of `lem:propagation`, "New tests and certificates",
and `lem:approximate-moment-test` (fixed nominal point, cache fixed before the probes).

This module is the **fiber level** of the stage-budget lemma of `T5-direct-propagation.md`.  At a retained
history the nominal point `x` and the cache of a second moment stage are fixed; the fresh draw of the stage is
`g = (g₀, gs)` (anchor Gaussian, `J_cov` pairs, law `dirApproxGaussCov`).  With the *score side conditions*

* `Oracle.anchorScoreError ≤ δ₀` (the prescribed bound at the anchor query),
* `Tests.covarianceReturnedErrorBounds` (the prescribed bounds at the `2 J_cov` probe queries),

and the *localization side condition* `PosteriorExpMoment prior u x (1/32) K` at the nominal point, a false
acceptance (accepted, side conditions hold, `|A_{u,x}|_F > 11 κ L`) can only happen on the explicit fresh-draw
set `dirPropMomBad`, which has probability at most
`κ_A^{-p} + (2^{-p} + 2 e^{-J_cov/16}) + κ_p^{-p}` (`dirPropMomBad_measure_le`).  The probability does not depend
on the history: this is the pointwise bound `δ_σ` demanded by `dirCert_union_flag_le`.

Nothing here refers to the program: the statements are about a fixed nominal point and cache.  The program-level
instances are in `DirApproxPropStage.lean`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
universe u

/-- The absolute constants of the Gaussian exceptional events of one second moment stage (all of them
inputs: tail exponent `p`, exponential moment level `K`, conditioning constants `C₀`, `rate`, `D`, `B`, anchor
radius `R`, tail multipliers `κ_p`, `κ_A`, prescribed anchor score error `δ₀`, prescribed returned-estimate
error `c_cov √a L`). -/
structure DirPropConsts where
  p : ℝ
  K : ℝ
  C₀ : ℝ
  rate : ℝ
  D : ℝ
  B : ℝ
  R : ℝ
  κp : ℝ
  κA : ℝ
  δ0 : ℝ
  cCov : ℝ

/-- The numerical guards of the second moment test (`approxMom_gaussian_guarantee`,
`approxMomStart_gaussian_guarantee`) and of the fine estimate accuracy of the computed anchor
(`Oracle.fine_prescribed_estimate_accuracy`), at the exponential moment exponent `1/32`.  They are
parameter-level inequalities (`Appendix app:parameters`); none is verified against the schedule here. -/
structure DirPropMomGuards (P : DirApproxParams) (k : DirPropConsts) : Prop where
  hJ : 0 < P.Jcov
  ha : 0 < P.a
  hp : 2 ≤ k.p
  hrate : 0 ≤ k.rate
  hD : 1 ≤ k.D
  hK1 : 1 ≤ k.K
  hKD : k.K ≤ k.C₀ * k.D
  hDlower : 2 * k.K / (1 / 32) ≤ k.D
  hprec : P.a * k.p ^ 2 * k.D ≤ Posterior.conditioningPrecisionThreshold (1 / 32)
    (Posterior.conditioningRadiusCoefficient (1 / 32) k.C₀ k.rate)
  hB : 0 ≤ k.B
  hfloor : Real.exp (-k.B * k.p) ≤ P.a
  hR : 0 ≤ k.R
  hlikelihood : P.a * k.p * k.R ^ 2 ≤ 1 / 4
  hcut : 8 * k.K / (1 / 32) ≤ k.R ^ 2
  hκp : 1 < k.κp
  hκA : 1 < k.κA
  hsmall : P.a * k.p * k.D ≤ 1 / 32
  hradius : k.κA * Oracle.anchorErrorScale P.a k.p k.D ≤ k.R / 4
  hδ0 : Oracle.queryScale P.a * k.δ0 ≤ k.R / 4
  hRrad : k.R ≤ Real.sqrt (Posterior.conditioningCoarseRadiusSq
    (Posterior.conditioningRadiusCoefficient (1 / 32) k.C₀ k.rate) k.D k.p)
  hL : 1 ≤ P.L
  hCov : 0 ≤ k.cCov
  hκ : 0 < P.κmom
  hθ : Tests.covarianceTestTheta P.a k.p (1 / 32) k.C₀ k.rate k.D k.B ≤ 1 / 8
  hE : Tests.covarianceTestAdditiveError k.p k.rate k.cCov P.L ≤ P.κmom * P.L / 4
  hρ : (Tests.approxMomProbeOffset P.a k.p (1 / 32) k.R k.cCov P.L k.κp +
    Tests.approxMomProbeSlope P.a k.p (1 / 32) k.κp * (9 * P.κmom * P.L)) ^ 2 ≤ P.κmom * P.L / 8

/-- The failure probability of the Gaussian exceptional events of one second moment stage. -/
def dirPropMomBudget (P : DirApproxParams) (k : DirPropConsts) : ℝ≥0∞ :=
  ENNReal.ofReal k.κA ^ (-k.p) +
    (ENNReal.ofReal ((2 : ℝ) ^ (-k.p) + 2 * Real.exp (-(P.Jcov : ℝ) / 16)) +
      ENNReal.ofReal k.κp ^ (-k.p))

section Fiber

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (k : DirPropConsts)

/-- **Score side conditions of a second moment stage** on the fresh draw `g = (g₀, gs)`: the prescribed score
error at the anchor query and the prescribed returned-estimate errors at the `2 J_cov` probe queries. -/
def DirPropMomScore (field : ℝ → (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)) (u : ℝ) (x : (EuclideanSpace ℝ ι)) (g : DirApproxCovSeed ι P.Jcov) : Prop :=
  Oracle.anchorScoreError prior field u P.a x g.1 ≤ k.δ0 ∧
    Tests.covarianceReturnedErrorBounds prior field u P.a k.cCov P.L x
      (Oracle.anchorEstimate field u P.a x g.1) P.Jcov g.2

/-- The good anchor draws: outside the exceptional set of the exact anchor estimate, and under the prescribed
score error at the anchor query. -/
def dirPropAnchorGood (field : ℝ → (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)) (u : ℝ) (x : (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι) :=
  {g0 | g0 ∉ Oracle.fineOracleException prior u P.a k.p k.D k.κA x ∧
    Oracle.anchorScoreError prior field u P.a x g0 ≤ k.δ0}

/-- **The fresh-draw exceptional set of a second moment stage** at a fixed nominal point `x` at time `u`:
the anchor exception, or a good anchor and an exceptional probe array (`Tests.approxMomGaussianBad`). -/
def dirPropMomBad (field : ℝ → (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)) (u : ℝ) (x : (EuclideanSpace ℝ ι)) (i₀ : Fin P.Jcov) :
    Set (DirApproxCovSeed ι P.Jcov) :=
  (Oracle.fineOracleException prior u P.a k.p k.D k.κA x ×ˢ univ) ∪
    {g | g.1 ∈ dirPropAnchorGood prior P k field u x ∧
      g.2 ∈ Tests.approxMomGaussianBad prior u P.a k.p (1 / 32) k.C₀ k.rate k.D k.B k.R k.κp x
        (Oracle.anchorEstimate field u P.a x g.1) P.Jcov i₀}

variable {prior P k}

theorem measurable_anchorScoreError_fixed {field : ℝ → (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)} (hfield : Measurable (Function.uncurry field))
    (u a : ℝ) (x : (EuclideanSpace ℝ ι)) :
    Measurable (fun g0 => Oracle.anchorScoreError prior field u a x g0) := by
  unfold Oracle.anchorScoreError
  have hq : Measurable (fun g0 : (EuclideanSpace ℝ ι) => Oracle.anchorQuery a x g0) := by
    unfold Oracle.anchorQuery; fun_prop
  have h1 : Measurable (fun g0 : (EuclideanSpace ℝ ι) => field (u - Real.log (Oracle.queryScale a)) (Oracle.anchorQuery a x g0)) :=
    hfield.comp (measurable_const.prodMk hq)
  have h2 : Measurable (fun g0 : (EuclideanSpace ℝ ι) => Channel.posteriorMean prior (u - Real.log (Oracle.queryScale a))
      (Oracle.anchorQuery a x g0)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk hq)
  exact (h1.sub h2).norm

theorem measurableSet_dirPropAnchorGood {field : ℝ → (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)} (hfield : Measurable (Function.uncurry field))
    (u : ℝ) (x : (EuclideanSpace ℝ ι)) : MeasurableSet (dirPropAnchorGood prior P k field u x) :=
  (Oracle.measurableSet_fineOracleException prior u P.a k.p k.D k.κA x).compl.inter
    (measurableSet_le (measurable_anchorScoreError_fixed hfield u P.a x) measurable_const)

/-- **Soundness off the exceptional set.**  A draw `g` of a second moment stage at a nominal point `x` with
cache `cache` and exponential moment bound at `x`, which accepts, satisfies the score side conditions and
violates the conclusion `|A_{u,x}|_F ≤ 11 κ L`, lies in `dirPropMomBad`. -/
theorem dirProp_mom_flag_subset (hG : DirPropMomGuards P k) {field : ℝ → (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)}
    (s v u : ℝ) (hu : u = s + Real.log v) (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (x cache : (EuclideanSpace ℝ ι)) (i₀ : Fin P.Jcov)
    (hloc : PosteriorExpMoment prior u x (1 / 32) k.K)
    (g : DirApproxCovSeed ι P.Jcov)
    (hacc : Tests.approxMomStatistic field s v P.a x (Oracle.anchorEstimate field u P.a x g.1)
      cache P.Jcov i₀ g.2 ≤ P.κmom * P.L)
    (hside : DirPropMomScore prior P k field u x g)
    (hnot : ¬ Tests.approxMomTarget prior s v cache x ≤ 11 * (P.κmom * P.L)) :
    g ∈ dirPropMomBad prior P k field u x i₀ := by
  classical
  subst hu
  by_contra hg
  have hg1 : g.1 ∉ Oracle.fineOracleException prior (s + Real.log v) P.a k.p k.D k.κA x := fun h =>
    hg (Or.inl ⟨h, mem_univ _⟩)
  have hA0 : g.1 ∈ dirPropAnchorGood prior P k field (s + Real.log v) x := ⟨hg1, hside.1⟩
  have hgb : g.2 ∉ Tests.approxMomGaussianBad prior (s + Real.log v) P.a k.p (1 / 32) k.C₀ k.rate k.D k.B
      k.R k.κp x (Oracle.anchorEstimate field (s + Real.log v) P.a x g.1) P.Jcov i₀ := fun h =>
    hg (Or.inr ⟨hA0, h⟩)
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
  exact hnot (hguar.1 hacc)

/-- **Starting point.**  The same, for the starting test at `(s, z)`: a draw that accepts (the covariance
statistic is at most `κ L`), satisfies the score side conditions and violates the conclusion
(`|C_s(z)|_F ≤ 3 κ L` and the cache accuracy `E_c`, where the retained probe is the cache) lies in
`dirPropMomBad`, provided `E_c` dominates the retained-probe accuracy
`offset + slope · 3 κ L` (`Tests.approxMomStart_gaussian_guarantee`). -/
theorem dirProp_start_flag_subset (hG : DirPropMomGuards P k) {field : ℝ → (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)}
    (s : ℝ) (z : (EuclideanSpace ℝ ι)) (i₀ : Fin P.Jcov) (Ec : ℝ)
    (hEc : Tests.approxMomProbeOffset P.a k.p (1 / 32) k.R k.cCov P.L k.κp +
      Tests.approxMomProbeSlope P.a k.p (1 / 32) k.κp * (3 * (P.κmom * P.L)) ≤ Ec)
    (hloc : PosteriorExpMoment prior s z (1 / 32) k.K)
    (g : DirApproxCovSeed ι P.Jcov)
    (hacc : Tests.covarianceEstimateStatistic field s P.a z (Oracle.anchorEstimate field s P.a z g.1)
      P.Jcov g.2 ≤ P.κmom * P.L)
    (hside : DirPropMomScore prior P k field s z g)
    (hnot : ¬ (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤
        3 * (P.κmom * P.L) ∧
      ‖Tests.approxMomRetainedProbe field s P.a z (Oracle.anchorEstimate field s P.a z g.1) P.Jcov i₀ g.2 -
        Channel.posteriorMean prior s z‖ ≤ Ec)) :
    g ∈ dirPropMomBad prior P k field s z i₀ := by
  classical
  by_contra hg
  have hg1 : g.1 ∉ Oracle.fineOracleException prior s P.a k.p k.D k.κA z := fun h =>
    hg (Or.inl ⟨h, mem_univ _⟩)
  have hA0 : g.1 ∈ dirPropAnchorGood prior P k field s z := ⟨hg1, hside.1⟩
  have hgb : g.2 ∉ Tests.approxMomGaussianBad prior s P.a k.p (1 / 32) k.C₀ k.rate k.D k.B
      k.R k.κp z (Oracle.anchorEstimate field s P.a z g.1) P.Jcov i₀ := fun h => hg (Or.inr ⟨hA0, h⟩)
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
  obtain ⟨h1, h2, _⟩ := hguar.1 hacc
  exact hnot ⟨h1, h2.trans hEc⟩

/-- **Mass of the exceptional set**: at most `κ_A^{-p} + (2^{-p} + 2 e^{-J_cov/16}) + κ_p^{-p}`, whatever the
nominal point (under the exponential moment bound at it). -/
theorem dirPropMomBad_measure_le (hG : DirPropMomGuards P k) {field : ℝ → (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)}
    (hfield : Measurable (Function.uncurry field)) (u : ℝ) (x : (EuclideanSpace ℝ ι)) (i₀ : Fin P.Jcov)
    (hloc : PosteriorExpMoment prior u x (1 / 32) k.K) :
    dirApproxGaussCov ι P.Jcov (dirPropMomBad prior P k field u x i₀) ≤ dirPropMomBudget P k := by
  classical
  set A0 := dirPropAnchorGood prior P k field u x with hA0def
  have hA0 : MeasurableSet A0 := measurableSet_dirPropAnchorGood hfield u x
  set Fb : Set ((EuclideanSpace ℝ ι) × (Fin P.Jcov → (EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι))) := {g | g.2 ∈ Tests.approxMomGaussianBad prior u P.a k.p (1 / 32)
      k.C₀ k.rate k.D k.B k.R k.κp x (Oracle.anchorEstimate field u P.a x g.1) P.Jcov i₀} with hFb
  have hanchor_meas : Measurable (Oracle.anchorEstimate field u P.a x) :=
    Oracle.measurable_anchorEstimate_fixed hfield u P.a x
  -- the anchor exception
  have hfine := (Oracle.fine_prescribed_estimate_accuracy prior u P.a k.p (1 / 32) k.K k.D k.R k.κA k.δ0
    hG.ha hG.hp (by norm_num) hG.hK1 hG.hDlower hG.hκA hG.hsmall hG.hradius hG.hδ0 x field hloc.1 hloc.2)
  have hfine_mass : (dirApproxGaussCov ι P.Jcov)
      (Oracle.fineOracleException prior u P.a k.p k.D k.κA x ×ˢ univ) ≤ ENNReal.ofReal k.κA ^ (-k.p) := by
    unfold dirApproxGaussCov
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact hfine.2.1
  -- the Gaussian events of the probes, at good anchors
  have hanchorR : ∀ᵐ g0 ∂((stdGaussian (EuclideanSpace ℝ ι)).restrict A0),
      ‖Oracle.anchorEstimate field u P.a x g0 - Channel.posteriorMean prior u x‖ ≤ k.R := by
    refine (ae_restrict_iff' hA0).2 (Filter.Eventually.of_forall fun g0 hg0 => ?_)
    exact (hfine.2.2 g0 hg0.1 hg0.2).2.trans (by linarith [hG.hR])
  have hanchorC : ∀ᵐ g0 ∂((stdGaussian (EuclideanSpace ℝ ι)).restrict A0),
      ‖Oracle.anchorEstimate field u P.a x g0 - Channel.posteriorMean prior u x‖ ≤ Real.sqrt
        (Posterior.conditioningCoarseRadiusSq
          (Posterior.conditioningRadiusCoefficient (1 / 32) k.C₀ k.rate) k.D k.p) :=
    hanchorR.mono fun g0 h => h.trans hG.hRrad
  have hexp : ∀ᵐ _g0 ∂((stdGaussian (EuclideanSpace ℝ ι)).restrict A0), Integrable (fun y => Real.exp ((1 / 32 : ℝ) *
      Posterior.eulerTiltStatistic (x - Channel.posteriorMean prior u x)
        (Channel.posteriorFluctuation prior u x y))) (Channel.posterior prior u x) :=
    Filter.Eventually.of_forall fun _ => hloc.1
  have hK : ∀ᵐ _g0 ∂((stdGaussian (EuclideanSpace ℝ ι)).restrict A0), (∫ y, Real.exp ((1 / 32 : ℝ) *
      Posterior.eulerTiltStatistic (x - Channel.posteriorMean prior u x)
        (Channel.posteriorFluctuation prior u x y)) ∂Channel.posterior prior u x) ≤ Real.exp k.K :=
    Filter.Eventually.of_forall fun _ => hloc.2
  have hmass0 : ((stdGaussian (EuclideanSpace ℝ ι)).restrict A0) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hcov := Tests.covarianceHistoryGaussianBad_probability_le (H := (EuclideanSpace ℝ ι)) ((stdGaussian (EuclideanSpace ℝ ι)).restrict A0)
    prior u P.a k.p (1 / 32) k.K k.C₀ k.rate k.D k.B (fun _ => x) (Oracle.anchorEstimate field u P.a x)
    measurable_const hanchor_meas hG.ha hG.hp (by norm_num) hG.hrate hG.hD hG.hK1 hG.hKD hexp hK hG.hprec
    hG.hB hG.hfloor hanchorC P.Jcov hG.hJ
  have hprobe := Tests.approxMomHistoryProbeBad_probability_le (H := (EuclideanSpace ℝ ι)) ((stdGaussian (EuclideanSpace ℝ ι)).restrict A0)
    prior u P.a k.p (1 / 32) k.K k.R k.κp (fun _ => x) (Oracle.anchorEstimate field u P.a x)
    measurable_const hanchor_meas hG.ha hG.hp (by norm_num) hG.hK1 hG.hR hG.hlikelihood hG.hcut hG.hκp
    hexp hK hanchorR P.Jcov i₀
  have hsub : {g : (EuclideanSpace ℝ ι) × (Fin P.Jcov → (EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι)) | g.2 ∈ Tests.approxMomGaussianBad prior u P.a k.p (1 / 32)
      k.C₀ k.rate k.D k.B k.R k.κp x (Oracle.anchorEstimate field u P.a x g.1) P.Jcov i₀} ⊆
      {g | g.2 ∈ Tests.covarianceGaussianBad prior u P.a k.p (1 / 32) k.C₀ k.rate k.D k.B x
        (Oracle.anchorEstimate field u P.a x g.1) P.Jcov} ∪
      {g | g.2 ∈ Tests.approxMomProbeBad prior u P.a k.p (1 / 32) k.R k.κp x
        (Oracle.anchorEstimate field u P.a x g.1) P.Jcov i₀} := by
    intro g hg
    exact hg
  have hprob : (((stdGaussian (EuclideanSpace ℝ ι)).restrict A0).prod (Measure.pi fun _ : Fin P.Jcov =>
      (stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) Fb ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-k.p) + 2 * Real.exp (-(P.Jcov : ℝ) / 16)) +
        ENNReal.ofReal k.κp ^ (-k.p) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · exact hcov.trans (by
        calc _ ≤ 1 * ENNReal.ofReal ((2 : ℝ) ^ (-k.p) + 2 * Real.exp (-(P.Jcov : ℝ) / 16)) := by gcongr
          _ = _ := one_mul _)
    · exact hprobe.trans (by
        calc _ ≤ 1 * ENNReal.ofReal k.κp ^ (-k.p) := by gcongr
          _ = _ := one_mul _)
  -- assemble
  have hsplit : dirPropMomBad prior P k field u x i₀ ⊆
      (Oracle.fineOracleException prior u P.a k.p k.D k.κA x ×ˢ univ) ∪ ((A0 ×ˢ univ) ∩ Fb) := by
    intro g hg
    rcases hg with hg | hg
    · exact Or.inl hg
    · exact Or.inr ⟨⟨hg.1, mem_univ _⟩, hg.2⟩
  have hrestr : (dirApproxGaussCov ι P.Jcov) ((A0 ×ˢ univ) ∩ Fb) ≤
      (((stdGaussian (EuclideanSpace ℝ ι)).restrict A0).prod (Measure.pi fun _ : Fin P.Jcov =>
        (stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) Fb := by
    unfold dirApproxGaussCov dirApproxGaussPair
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (Measure.le_restrict_apply _ _).trans_eq' (by rw [inter_comm])
  calc dirApproxGaussCov ι P.Jcov (dirPropMomBad prior P k field u x i₀)
      ≤ dirApproxGaussCov ι P.Jcov
        ((Oracle.fineOracleException prior u P.a k.p k.D k.κA x ×ˢ univ) ∪ ((A0 ×ˢ univ) ∩ Fb)) :=
        measure_mono hsplit
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal k.κA ^ (-k.p) + (ENNReal.ofReal ((2 : ℝ) ^ (-k.p) +
          2 * Real.exp (-(P.Jcov : ℝ) / 16)) + ENNReal.ofReal k.κp ^ (-k.p)) :=
        add_le_add hfine_mass (hrestr.trans hprob)

end Fiber

end SqrtDiffusion.Algorithm.DirectApprox
