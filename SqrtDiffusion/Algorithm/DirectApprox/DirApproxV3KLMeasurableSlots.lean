import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExcDef

/-!
# Measurability of the slot sets of the v3 KL assembly

`docs/implementation/T5-v3-measurable.md`.  The sets of `(starting point, flat seeds)` that enter the first exception
`dirKLMsException` (`DirApproxV3KLFirstExcDef`) are measurable for a jointly measurable approximate score:

* the localization `dirKLAsmLoc`, `dirKLGoodLoc`, the anchor accuracy `dirKLAsmAnc` and the prescribed score error bounds
  `dirKLAsmScore` of every slot;
* the conclusions of the node and validation slots, the false decisions `dirKLAsmBad` of every slot;
* the side conditions `dirKLAsmSide`, the retained sets `dirKLAsmRetained` and the good set `dirKLAsmGood`.

Everything reuses the measurability scaffolding of the program (`dirApproxV3KL_measurableSet_decisionSet`,
`dirKL_measurable_*Point`, `measurableSet_posteriorExpMoment_general`, `Tests.measurable_covarianceHistoryProbeEstimate`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

namespace MeasurableSlots

section Generic

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The returned-error bounds of the antithetic probes `±G_i` are a measurable condition on `(x, anchor, G)`. -/
theorem measurableSet_returnedErrorBoundsA {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfield : Measurable (Function.uncurry field)) (u a cCov L : ℝ) (Jc : ℕ) {Ω' : Type*} [MeasurableSpace Ω']
    {x anchor : Ω' → EuclideanSpace ℝ ι} {g : Ω' → Fin Jc → EuclideanSpace ℝ ι}
    (hx : Measurable x) (hβ : Measurable anchor) (hg : Measurable g) :
    MeasurableSet {q | Tests.covarianceReturnedErrorBoundsA prior field u a cCov L (x q) (anchor q) Jc (g q)} := by
  have hf : Measurable (field (u + Real.log (Oracle.queryScale a))) :=
    hfield.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (Channel.posteriorMean prior (u + Real.log (Oracle.queryScale a))) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hcomp (i : Fin Jc) (sgn : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hsgn : Measurable sgn) :
      MeasurableSet {q | ‖Tests.covarianceProbeEstimate field u a (x q) (anchor q) (sgn (g q i)) -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u a (x q) (anchor q) (sgn (g q i))‖ ≤
          cCov * Real.sqrt a * L} := by
    have hgi : Measurable (fun q => sgn (g q i)) := hsgn.comp ((measurable_pi_apply i).comp hg)
    exact measurableSet_le
      ((Tests.measurable_covarianceHistoryProbeEstimate field u a _ _ _ hx hβ hgi hf).sub
        (Tests.measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior) u a _ _ _ hx hβ hgi
          hm)).norm measurable_const
  have hset : {q | Tests.covarianceReturnedErrorBoundsA prior field u a cCov L (x q) (anchor q) Jc (g q)} =
      ⋂ i : Fin Jc, ({q | ‖Tests.covarianceProbeEstimate field u a (x q) (anchor q) (g q i) -
          Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u a (x q) (anchor q) (g q i)‖ ≤
            cCov * Real.sqrt a * L} ∩
          {q | ‖Tests.covarianceProbeEstimate field u a (x q) (anchor q) (-g q i) -
            Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u a (x q) (anchor q) (-g q i)‖ ≤
              cCov * Real.sqrt a * L}) := by
    ext q
    simp only [Tests.covarianceReturnedErrorBoundsA, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter fun i => (hcomp i id measurable_id).inter (hcomp i Neg.neg measurable_neg)

end Generic

section Slots

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score))
  (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

theorem measurable_slotGauss (σ : DirApproxV3KLSlot P) :
    Measurable (fun q : Ω => q.2 σ) := (measurable_pi_apply σ).comp measurable_snd

include hscore

theorem measurable_euler_center (l : Fin (P.J + 1)) :
    Measurable (fun q : Ω => dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  unfold dirApproxV3KLCenter dirApproxV3KLScale
  exact hc.const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J (l.succ : ℕ))

theorem measurable_lookAheadCenter :
    Measurable (fun q : Ω => dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  unfold dirApproxV3LookAheadCenter
  exact hc.const_smul (Real.exp (3 * h))

/-- The set `{q | ‖cache(q.1) - m_s(q.1)‖ ≤ r}` is measurable. -/
theorem measurableSet_cacheAcc (r : ℝ) :
    MeasurableSet {q : Ω | ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ r} :=
  measurableSet_le ((dirKL_measurable_cache P s score hscore).sub
    (RetainedComparison.approxAsm_measurable_posteriorMean prior s measurable_fst)).norm measurable_const

/-- The localization at the node slots is a measurable condition (`dirKLAsmNodeLoc`). -/
theorem measurableSet_asmNodeLoc (kk : Fin P.K) (i j : Fin P.J) :
    MeasurableSet (dirKLAsmNodeLoc prior P hJ s h score kn kk i j) :=
  measurableSet_posteriorExpMoment_general prior _ kn.c kn.K
    (dirKL_measurable_nodeNominal P hJ s h score hscore kk i j)

theorem measurableSet_asmValLoc (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    MeasurableSet (dirKLAsmValLoc prior P hJ hNv s h score kv i j) :=
  measurableSet_posteriorExpMoment_general prior _ kv.c kv.K
    (dirKL_measurable_valNominal P hJ hNv s h score hscore i j)

theorem measurableSet_nodeConclSet (kk : Fin P.K) (i j : Fin P.J) :
    MeasurableSet (dirKLNodeConclSet prior P hJ s h score kn kk i j) := by
  have hx := dirKL_measurable_nodeNominal P hJ s h score hscore kk i j
  have hβ := dirKL_measurable_nodeAnchor P hJ s h score hscore i j
  have hg := measurable_slotGauss P (ι := ι) (.node kk i j)
  have hf : Measurable (Oracle.normalizedField score (coarseNode hJ s h i j + Real.log (Oracle.queryScale P.a))) :=
    (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_id)
  have hest := Tests.measurable_covarianceHistoryProbeEstimate (Oracle.normalizedField score)
    (coarseNode hJ s h i j) P.a _ _ _ hx hβ hg hf
  have hmean := RetainedComparison.approxAsm_measurable_posteriorMean prior (coarseNode hJ s h i j) hx
  have hcov := RetainedComparison.approxAsm_measurable_covFrob prior (coarseNode hJ s h i j) hx
  unfold dirKLNodeConclSet dirKLNodeBound
  exact measurableSet_le (hest.sub hmean).norm (measurable_const.add (measurable_const.mul hcov))

theorem measurableSet_valConclSet (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    MeasurableSet (dirKLValConclSet prior P hJ hNv s h score kv i j) := by
  have hx := dirKL_measurable_valNominal P hJ hNv s h score hscore i j
  have hβ := dirKL_measurable_valAnchor P hNv s h score hscore i j
  have hg := measurable_slotGauss P (ι := ι) (.validation i j)
  have hf : Measurable (Oracle.normalizedField score (dirApproxValNode hNv s h i j + Real.log (Oracle.queryScale P.a))) :=
    (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_id)
  have hest := Tests.measurable_covarianceHistoryProbeEstimate (Oracle.normalizedField score)
    (dirApproxValNode hNv s h i j) P.a _ _ _ hx hβ hg hf
  have hmean := RetainedComparison.approxAsm_measurable_posteriorMean prior (dirApproxValNode hNv s h i j) hx
  have hcov := RetainedComparison.approxAsm_measurable_covFrob prior (dirApproxValNode hNv s h i j) hx
  unfold dirKLValConclSet dirKLNodeBound
  exact measurableSet_le (hest.sub hmean).norm (measurable_const.add (measurable_const.mul hcov))

/-- The set `dirKLKLLocFull` (a condition on the starting point) is measurable. -/
theorem measurableSet_klLocFull (c0 C0 rate D L κ K0 d1 : ℝ) :
    MeasurableSet {q : Ω | dirKLKLLocFull prior P s h score c0 C0 rate D L κ K0 d1 q.1} := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  have hz : Measurable (fun q : Ω => q.1) := measurable_fst
  have hloc1 : MeasurableSet {q : Ω | ∀ j : Fin (P.J + 2),
      Tests.mixedTimeMomentConditions prior s q.1 (dirApproxV3Cache score s q.1)
        (Tests.approxKLScale (Real.exp (3 * h)) P.J j) c0 C0 D L} := by
    have : {q : Ω | ∀ j : Fin (P.J + 2),
      Tests.mixedTimeMomentConditions prior s q.1 (dirApproxV3Cache score s q.1)
        (Tests.approxKLScale (Real.exp (3 * h)) P.J j) c0 C0 D L} = ⋂ j : Fin (P.J + 2), {q : Ω |
      Tests.mixedTimeMomentConditions prior s q.1 (dirApproxV3Cache score s q.1)
        (Tests.approxKLScale (Real.exp (3 * h)) P.J j) c0 C0 D L} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_mixedMomentConditions prior s _ c0 C0 D L hz hc
  have hloc2 : MeasurableSet {_q : Ω | ∀ j : Fin (P.J + 2),
      Tests.approxKLPrecision (Real.exp (3 * h)) P.a P.J j * 2 ^ 2 * D ≤
        Posterior.conditioningPrecisionThreshold (c0 / 2)
          (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate)} := MeasurableSet.const _
  have h3 : MeasurableSet {q : Ω | PosteriorExpMoment prior s q.1 κ K0} :=
    measurableSet_posteriorExpMoment_general prior s κ K0 hz
  have h4 : MeasurableSet {q : Ω | ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ^ 2 ≤ d1} := by
    exact measurableSet_le (((dirKL_measurable_cache P s score hscore).sub
      (RetainedComparison.approxAsm_measurable_posteriorMean prior s measurable_fst)).norm.pow_const 2) measurable_const
  exact (hloc1.inter hloc2).inter (h3.inter h4)

theorem measurableSet_asmLoc (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLAsmLoc prior P hJ s h score k kl σ) := by
  cases σ with
  | cache => exact MeasurableSet.univ
  | startCov => exact measurableSet_posteriorExpMoment_general prior s k.cs k.Ks measurable_fst
  | eulerCov l =>
    have h1 : MeasurableSet {q : Ω | PosteriorExpMoment prior (dirApproxV3KLTime P s h l.succ)
        (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) k.cf k.Kf} :=
      measurableSet_posteriorExpMoment_general prior _ k.cf k.Kf (dirKL_measurable_eulerPoint P s h score hscore l.succ)
    by_cases hl : l = Fin.last P.J
    · have h2 := measurableSet_klLocFull prior P s h score hscore kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1
      simpa only [dirKLAsmLoc, hl, true_implies, ofPred_and] using h1.inter h2
    · simpa only [dirKLAsmLoc, hl, false_imp_iff, imp_true_iff, and_true, ofPred_true, inter_univ] using h1
  | node kk i j => exact MeasurableSet.univ
  | auxCov kk p =>
    exact measurableSet_posteriorExpMoment_general prior _ k.cf k.Kf (dirKL_measurable_auxPoint P hJ s h score hscore kk p)
  | validation i j => exact MeasurableSet.univ

theorem measurableSet_goodLoc (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLGoodLoc prior P hJ s h score k kl σ) := by
  cases σ with
  | eulerCov l =>
    exact measurableSet_posteriorExpMoment_general prior _ k.cf k.Kf (dirKL_measurable_eulerPoint P s h score hscore l.succ)
  | cache => exact measurableSet_asmLoc prior P hJ s h score hscore k kl .cache
  | startCov => exact measurableSet_asmLoc prior P hJ s h score hscore k kl .startCov
  | node kk i j => exact measurableSet_asmLoc prior P hJ s h score hscore k kl (.node kk i j)
  | auxCov kk p => exact measurableSet_asmLoc prior P hJ s h score hscore k kl (.auxCov kk p)
  | validation i j => exact measurableSet_asmLoc prior P hJ s h score hscore k kl (.validation i j)

theorem measurableSet_asmAnc (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLAsmAnc prior P hJ hNv s h score k kn kv σ) := by
  cases σ with
  | cache => exact MeasurableSet.univ
  | startCov => exact measurableSet_cacheAcc prior P s score hscore k.R
  | eulerCov l =>
    exact measurableSet_le ((measurable_euler_center P s h score hscore l).sub
      (RetainedComparison.approxAsm_measurable_posteriorMean prior _
        (dirKL_measurable_eulerPoint P s h score hscore l.succ))).norm measurable_const
  | node kk i j =>
    by_cases hc : ¬ (i.val ≠ 0 ∧ j.val = 0)
    · simp only [dirKLAsmAnc, hc, not_false_eq_true, true_implies]
      exact measurableSet_le ((dirKL_measurable_nodeAnchor P hJ s h score hscore i j).sub
        (RetainedComparison.approxAsm_measurable_posteriorMean prior _
          (dirKL_measurable_nodeNominal P hJ s h score hscore kk i j))).norm measurable_const
    · simp only [dirKLAsmAnc, hc, false_imp_iff, ofPred_true]
      exact MeasurableSet.univ
  | auxCov kk p =>
    exact measurableSet_le ((measurable_lookAheadCenter P s h score hscore).sub
      (RetainedComparison.approxAsm_measurable_posteriorMean prior _
        (dirKL_measurable_auxPoint P hJ s h score hscore kk p))).norm measurable_const
  | validation i j =>
    by_cases hc : ¬ (i.val ≠ 0 ∧ j.val = 0)
    · simp only [dirKLAsmAnc, hc, not_false_eq_true, true_implies]
      exact measurableSet_le ((dirKL_measurable_valAnchor P hNv s h score hscore i j).sub
        (RetainedComparison.approxAsm_measurable_posteriorMean prior _
          (dirKL_measurable_valNominal P hJ hNv s h score hscore i j))).norm measurable_const
    · simp only [dirKLAsmAnc, hc, false_imp_iff, ofPred_true]
      exact MeasurableSet.univ

end Slots

end MeasurableSlots

end SqrtDiffusion.Algorithm.DirectApprox
