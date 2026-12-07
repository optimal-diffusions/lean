import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLMeasurableSlots

/-!
# Measurability of the first exception `dirKLMsException`

`docs/implementation/T5-v3-measurable.md`.  For a jointly measurable approximate score the per-step first exception
`dirKLMsException S h prior score s` (`DirApproxV3KLFirstExcDef`) is a measurable subset of `(starting point, flat seeds)`:

* `MeasurableSlots.measurableSet_asmScore`, `measurableSet_asmBad`, `measurableSet_asmSide`: the prescribed score error bounds, the false
  decisions and the side conditions of every slot;
* `measurableSet_asmRetained`, `measurableSet_asmGood`: the retained sets and the good set (generic in a finite index type);
(The component sets and `measurableSet_dirKLMsException` are proved in `DirApproxV3KLMeasurableMain`.)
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

variable {T Ω : Type*} [MeasurableSpace Ω] [Finite T] [LinearOrder T]

theorem measurableSet_asmRetained {reach side bad : T → Set Ω} (hr : ∀ t, MeasurableSet (reach t))
    (hs : ∀ t, MeasurableSet (side t)) (hb : ∀ t, MeasurableSet (bad t)) (t : T) :
    MeasurableSet (AsmRetained reach side bad t) := by
  have : AsmRetained reach side bad t = reach t ∩ ⋂ u : T, ⋂ (_ : u < t), (side u ∩ (bad u)ᶜ) := by
    ext q
    simp only [AsmRetained, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
  rw [this]
  have : Countable T := Finite.to_countable
  exact (hr t).inter (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => (hs u).inter (hb u).compl)

theorem measurableSet_asmGood {reach side bad : T → Set Ω} (hr : ∀ t, MeasurableSet (reach t))
    (hs : ∀ t, MeasurableSet (side t)) (hb : ∀ t, MeasurableSet (bad t)) :
    MeasurableSet (AsmGood reach side bad) := by
  have : AsmGood reach side bad = ⋂ t : T, ((reach t)ᶜ ∪ (side t ∩ (bad t)ᶜ)) := by
    ext q
    simp only [AsmGood, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff]
    exact forall_congr' fun t => by tauto
  rw [this]
  have : Countable T := Finite.to_countable
  exact MeasurableSet.iInter fun t => (hr t).compl.union ((hs t).inter (hb t).compl)

end Generic

section ConstProp

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_and_const (p : Prop) {B : Ω → Prop} (hB : MeasurableSet {q | B q}) :
    MeasurableSet {q | p ∧ B q} := by
  by_cases hp : p
  · simpa only [hp, true_and] using hB
  · simp only [hp, false_and, ofPred_false]; exact MeasurableSet.empty

theorem measurableSet_imp_const (p : Prop) {B : Ω → Prop} (hB : MeasurableSet {q | B q}) :
    MeasurableSet {q | p → B q} := by
  by_cases hp : p
  · simpa only [hp, true_imp_iff] using hB
  · simp only [hp, false_imp_iff, ofPred_true]; exact MeasurableSet.univ

end ConstProp

section Slots2

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score))
  (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

include hscore

theorem measurable_klStatDiff :
    Measurable (fun q : Ω =>
      |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
          (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
        Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
          (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss|) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  have hG : ∀ i j, Measurable (fun q : Ω => (dirApproxV3KLToSeeds q.2).gauss i j) := fun i j =>
    dirApproxV3KL_measurable_gauss P (F := fun q : Ω => q.2) measurable_snd i j
  have h1 := dirKL_measurable_fieldStatistic (Oracle.normalizedField score) (Oracle.measurable_normalizedField hscore)
    s (Real.exp (3 * h)) P.a P.J P.Jcov (measurable_fst (α := EuclideanSpace ℝ ι) (β := DirApproxV3KLFlat P ι)) hc hG
  have h2 := dirKL_measurable_fieldStatistic (Channel.posteriorMean prior) (Channel.measurable_posteriorMean prior)
    s (Real.exp (3 * h)) P.a P.J P.Jcov (measurable_fst (α := EuclideanSpace ℝ ι) (β := DirApproxV3KLFlat P ι)) hc hG
  exact continuous_abs.measurable.comp (h1.sub h2)

theorem measurableSet_klSideFull (c0 C0 rate D L κ K0 d1 η : ℝ) :
    MeasurableSet (dirKLKLSideFull prior P s h score c0 C0 rate D L κ K0 d1 η) := by
  have h1 := measurableSet_klLocFull prior P s h score hscore c0 C0 rate D L κ K0 d1
  have h2 : MeasurableSet {q : Ω | |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a
        P.J P.Jcov q.1 (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
      Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
        (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤ η} :=
    measurableSet_le (measurable_klStatDiff prior P s h score hscore) measurable_const
  exact h1.inter h2

theorem measurableSet_klConclusion (k0 : ℝ) :
    MeasurableSet {q : Ω | dirKLKLConclusion prior s h score k0 q.1} := by
  unfold dirKLKLConclusion
  exact measurableSet_le (RetainedComparison.approxAsm_measurable_toReal_klDiv prior s (s + 3 * h)
    measurable_fst (dirKL_measurable_lookAheadPoint P s h score hscore)) measurable_const

theorem measurableSet_klRejFlag (c0' : ℝ) :
    MeasurableSet (dirKLKLRejFlag prior P s h score kl c0') := by
  have h1 : MeasurableSet {q : Ω | dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = false} :=
    dirKL_measurable_klDecision P s h score hscore (measurableSet_singleton false)
  have h2 := measurableSet_klSideFull prior P s h score hscore kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 kl.η
  have h3 : MeasurableSet {q : Ω | Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0'} :=
    measurableSet_le (RetainedComparison.approxAsm_measurable_toReal_klDiv prior s (s + 3 * h)
      measurable_fst (dirKL_measurable_lookAheadPoint P s h score hscore)) measurable_const
  exact (h1.inter h2).inter h3

/-- The prescribed score error bounds of every slot (`eq:prescribed-score-error`) form a measurable set. -/
theorem measurableSet_asmScore (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  have hfield := Oracle.measurable_normalizedField hscore
  cases σ with
  | cache => exact measurableSet_cacheAcc prior P s score hscore Ec
  | startCov =>
    exact measurableSet_returnedErrorBoundsA prior hfield s P.a k.cCov P.L P.Jcov measurable_fst hc
      (measurable_slotGauss P (ι := ι) .startCov)
  | eulerCov l =>
    have h1 := measurableSet_returnedErrorBoundsA prior hfield (dirApproxV3KLTime P s h l.succ) P.a k.cCov P.L P.Jcov
      (dirKL_measurable_eulerPoint P s h score hscore l.succ) (measurable_euler_center P s h score hscore l)
      (measurable_slotGauss P (ι := ι) (.eulerCov l))
    have h2 : MeasurableSet {q : Ω | l = Fin.last P.J →
        |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
            (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
          Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
            (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤ kl.η} :=
      measurableSet_imp_const _ (measurableSet_le (measurable_klStatDiff prior P s h score hscore) measurable_const)
    exact h1.inter h2
  | node kk i j =>
    have hx := dirKL_measurable_nodeNominal P hJ s h score hscore kk i j
    have hβ := dirKL_measurable_nodeAnchor P hJ s h score hscore i j
    have hg := measurable_slotGauss P (ι := ι) (.node kk i j)
    have hf : Measurable (Oracle.normalizedField score (coarseNode hJ s h i j + Real.log (Oracle.queryScale P.a))) :=
      hfield.comp (measurable_const.prodMk measurable_id)
    have hm : Measurable (Channel.posteriorMean prior (coarseNode hJ s h i j + Real.log (Oracle.queryScale P.a))) :=
      (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
    refine measurableSet_imp_const _ ?_
    exact measurableSet_le ((Tests.measurable_covarianceHistoryProbeEstimate (Oracle.normalizedField score)
      (coarseNode hJ s h i j) P.a _ _ _ hx hβ hg hf).sub (Tests.measurable_covarianceHistoryProbeEstimate
        (Channel.posteriorMean prior) (coarseNode hJ s h i j) P.a _ _ _ hx hβ hg hm)).norm measurable_const
  | auxCov kk p =>
    exact measurableSet_returnedErrorBoundsA prior hfield (s + 3 * h) P.a k.cCov P.L P.Jcov
      (dirKL_measurable_auxPoint P hJ s h score hscore kk p) (measurable_lookAheadCenter P s h score hscore)
      (measurable_slotGauss P (ι := ι) (.auxCov kk p))
  | validation i j =>
    have hx := dirKL_measurable_valNominal P hJ hNv s h score hscore i j
    have hβ := dirKL_measurable_valAnchor P hNv s h score hscore i j
    have hg := measurable_slotGauss P (ι := ι) (.validation i j)
    have hf : Measurable (Oracle.normalizedField score (dirApproxValNode hNv s h i j + Real.log (Oracle.queryScale P.a))) :=
      hfield.comp (measurable_const.prodMk measurable_id)
    have hm : Measurable (Channel.posteriorMean prior (dirApproxValNode hNv s h i j + Real.log (Oracle.queryScale P.a))) :=
      (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
    refine measurableSet_imp_const _ ?_
    exact measurableSet_le ((Tests.measurable_covarianceHistoryProbeEstimate (Oracle.normalizedField score)
      (dirApproxValNode hNv s h i j) P.a _ _ _ hx hβ hg hf).sub (Tests.measurable_covarianceHistoryProbeEstimate
        (Channel.posteriorMean prior) (dirApproxValNode hNv s h i j) P.a _ _ _ hx hβ hg hm)).norm measurable_const

theorem measurableSet_asmSide (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl σ) :=
  ((measurableSet_asmLoc prior P hJ s h score hscore k kl σ).inter
    (measurableSet_asmAnc prior P hJ hNv s h score hscore k kn kv σ)).inter
    (measurableSet_asmScore prior P hJ hNv s h score hscore k kn kv Ec kl σ)

theorem measurableSet_asmBad (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl σ) := by
  cases σ with
  | cache =>
    exact (dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h .cache).inter
      (dirKL_measurableSet_conclSet prior P hJ s h score Ec hscore .cache).compl
  | startCov =>
    exact (dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h .startCov).inter
      (dirKL_measurableSet_conclSet prior P hJ s h score Ec hscore .startCov).compl
  | eulerCov l =>
    have h1 := (dirKL_measurableSet_conclSet prior P hJ s h score Ec hscore (.eulerCov l)).compl
    have h2 : MeasurableSet {q : Ω | l = Fin.last P.J ∧ ¬ dirKLKLConclusion prior s h score (kl.k0 P h) q.1} :=
      measurableSet_and_const _ (measurableSet_klConclusion prior P s h score hscore (kl.k0 P h)).compl
    exact (dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h (.eulerCov l)).inter (h1.union h2)
  | node kk i j =>
    have h1 : MeasurableSet {_q : Ω | ¬ (i.val ≠ 0 ∧ j.val = 0)} := MeasurableSet.const _
    exact (h1.inter (measurableSet_asmNodeLoc prior P hJ s h score hscore kn kk i j)).inter
      (measurableSet_nodeConclSet prior P hJ s h score hscore kn kk i j).compl
  | auxCov kk p =>
    exact (dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h (.auxCov kk p)).inter
      (dirKL_measurableSet_conclSet prior P hJ s h score Ec hscore (.auxCov kk p)).compl
  | validation i j =>
    have h1 : MeasurableSet {_q : Ω | ¬ (i.val ≠ 0 ∧ j.val = 0)} := MeasurableSet.const _
    exact (h1.inter (measurableSet_asmValLoc prior P hJ hNv s h score hscore kv i j)).inter
      (measurableSet_valConclSet prior P hJ hNv s h score hscore kv i j).compl

theorem measurableSet_dirKLAsmRetained (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ) :=
  measurableSet_asmRetained (fun t => dirApproxV3KL_measurableSet_reach score hscore P hJ s h t)
    (fun t => measurableSet_asmSide prior P hJ hNv s h score hscore k kn kv Ec kl t)
    (fun t => measurableSet_asmBad prior P hJ hNv s h score hscore kn kv Ec kl t) σ

theorem measurableSet_dirKLAsmGood :
    MeasurableSet (dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl) :=
  measurableSet_asmGood (fun t => dirApproxV3KL_measurableSet_reach score hscore P hJ s h t)
    (fun t => measurableSet_asmSide prior P hJ hNv s h score hscore k kn kv Ec kl t)
    (fun t => measurableSet_asmBad prior P hJ hNv s h score hscore kn kv Ec kl t)

theorem measurableSet_dirKLAsmFlag (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLAsmFlag prior P hJ hNv s h score k kn kv Ec kl σ) :=
  (measurableSet_asmSide prior P hJ hNv s h score hscore k kn kv Ec kl σ).inter
    (measurableSet_asmBad prior P hJ hNv s h score hscore kn kv Ec kl σ)

theorem measurableSet_dirKLGoodScoreBucket :
    MeasurableSet (dirKLGoodScoreBucket prior P hJ hNv s h score k kn kv Ec kl) := by
  have : Countable (DirApproxV3KLSlot P) := Finite.to_countable
  exact MeasurableSet.iUnion fun σ =>
    ((((measurableSet_dirKLAsmRetained prior P hJ hNv s h score hscore k kn kv Ec kl σ).inter
      (measurableSet_goodLoc prior P hJ s h score hscore k kl σ)).inter
      (measurableSet_asmAnc prior P hJ hNv s h score hscore k kn kv σ)).inter
      (measurableSet_asmScore prior P hJ hNv s h score hscore k kn kv Ec kl σ).compl)

theorem measurableSet_dirKLGoodDeliv :
    MeasurableSet (dirKLGoodDeliv prior P hJ hNv s h score k kn kv Ec kl) := by
  have : Countable (DirApproxV3KLSlot P) := Finite.to_countable
  refine ((((MeasurableSet.iUnion fun σ => (dirApproxV3KL_measurableSet_reach score hscore P hJ s h σ).inter
      (dirKL_measurableSet_flag prior P hJ s h score Ec _ hscore
        (fun σ' => measurableSet_dirKLSide hJ s h score Ec hscore σ') σ)).union
    (MeasurableSet.iUnion fun σ => (dirApproxV3KL_measurableSet_reach score hscore P hJ s h σ).inter
      (dirKL_measurableSet_nodeFlag prior P hJ s h score kn hscore σ))).union
    (MeasurableSet.iUnion fun σ => (dirApproxV3KL_measurableSet_reach score hscore P hJ s h σ).inter
      (dirKL_measurableSet_valFlag prior P hJ hNv s h score kv hscore σ)))).union ?_
  exact dirKL_measurableSet_klFlag prior P s h score (k0 := kl.k0 P h) (hscore := hscore)
    (hkl := measurableSet_klSideFull prior P s h score hscore kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 kl.η)

end Slots2

end MeasurableSlots

end SqrtDiffusion.Algorithm.DirectApprox
