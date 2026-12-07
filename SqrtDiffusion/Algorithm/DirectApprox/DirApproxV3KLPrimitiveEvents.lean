import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLitMeasurable

/-! # Primitive randomization deviations at actually executed predictor draws

Frozen `sec:certificate-statement`: unlike the historical false-decision flags,
these events test exact Gaussian tilt/concentration/median deviations. Shared
panel endpoints have no fresh estimate, and therefore no fresh-draw event.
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
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u
section Generic
variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts)
local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- Primitive Gaussian bad event of a slot, conditioned only on pre-draw
population moments and cache accuracy. There is no score-error or decision
condition. The cache and reused shared endpoints have no Gaussian draw. -/
def dirKLPrimitiveSlotBad (hJc : 0 < P.Jcov) : DirApproxV3KLSlot P → Set Ω
  | .cache => ∅
  | .startCov => {q | q.2 .startCov ∈
      if PosteriorExpMoment prior s q.1 k.cs k.Ks ∧
          ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ k.R then
        Tests.covarianceGaussianBadA prior s P.a k.p k.cs k.C₀ k.rate k.D k.B
          q.1 (dirApproxV3Cache score s q.1) P.Jcov else ∅}
  | .eulerCov l => {q | q.2 (.eulerCov l) ∈ dirKLMomBadOrEmpty prior P k k.cf k.Kf
      (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) ⟨0,hJc⟩}
  | .auxCov kk p => {q | q.2 (.auxCov kk p) ∈ dirKLMomBadOrEmpty prior P k k.cf k.Kf
      (s+3*h) (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) ⟨0,hJc⟩}
  | .node kk i j => {q | ¬(i.val≠0 ∧ j.val=0) ∧ q.2 (.node kk i j) ∈
      dirKLNodeBadOrEmpty prior P kn (coarseNode hJ s h i j)
        (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
        (dirKLNodeAnchor P hJ s h score q.1 i j)}
  | .validation i j => {q | ¬(i.val≠0 ∧ j.val=0) ∧ q.2 (.validation i j) ∈
      dirKLNodeBadOrEmpty prior P kv (dirApproxValNode hNv s h i j)
        (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
        (dirKLValAnchor P hNv s h score q.1 i j)}

/-- Primitive population-conditioned exact-median deviation. Its population
premises depend only on the starting point and fixed cache, before the shared
Euler array is exposed. -/
def dirKLPrimitiveMedianBad (kl : DirKLKLParams) : Set Ω :=
  {q | dirKLKLLoc prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L q.1 ∧
    (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h kl.δ q.1 (dirApproxV3Cache score s q.1)}

/-- One budget for each primitive draw; soundness and completeness use the
same bad set and do not incur separate copies of its probability. -/
def dirKLPrimitiveSlotBudget (σ : DirApproxV3KLSlot P) : ℝ≥0∞ :=
  dirKLStageBudget P k σ + (match σ with
    | .node _ _ _ => ENNReal.ofReal kn.κp ^ (-kn.p)
    | .validation _ _ => ENNReal.ofReal kv.κp ^ (-kv.p)
    | _ => 0)

variable {prior P hJ hNv s h score k kn kv}

theorem dirKLPrimitiveSlotBad_cache (hJc : 0<P.Jcov) :
    dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hJc .cache = ∅ := rfl

theorem dirKLPrimitiveSlotBad_shared_node (hJc : 0<P.Jcov) (kk : Fin P.K) (i j : Fin P.J)
    (hshared : i.val≠0 ∧ j.val=0) :
    dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hJc (.node kk i j) = ∅ := by
  ext q
  simp [dirKLPrimitiveSlotBad, hshared]

theorem dirKLPrimitiveSlotBad_shared_validation (hJc : 0<P.Jcov) (i : Fin P.J) (j : Fin (P.Nval+1))
    (hshared : i.val≠0 ∧ j.val=0) :
    dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hJc (.validation i j) = ∅ := by
  ext q
  simp [dirKLPrimitiveSlotBad, hshared]

/-- The nominal point, cache and conditioning population premises are fixed
before this slot's own draw. Membership reads no later seed. -/
theorem dirKLPrimitiveSlotBad_dependsThrough (hJc : 0<P.Jcov) (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hJc σ) := by
  intro z f f' hff
  cases σ with
  | cache => simp [dirKLPrimitiveSlotBad]
  | startCov => simp only [dirKLPrimitiveSlotBad, mem_ofPred_eq, hff _ le_rfl]
  | eulerCov l => simp only [dirKLPrimitiveSlotBad, mem_ofPred_eq, hff _ le_rfl]
  | node kk i j =>
    have hx := dirKLNodeNominal_flat_congr hJ s h score z kk i j (f:=f) (f':=f') (fun u hu => hff u hu.le)
    simp only [dirKLPrimitiveSlotBad, mem_ofPred_eq, hx, hff _ le_rfl]
  | auxCov kk p =>
    have hx := dirKL_auxPoint_congr_before P hJ s h score z kk p (fun u hu => hff u hu.le)
    simp only [dirKLPrimitiveSlotBad, mem_ofPred_eq, hx, hff _ le_rfl]
  | validation i j =>
    have hx := dirKLValNominal_flat_congr hJ hNv s h score z i j (f:=f) (f':=f') (fun u hu => hff u hu.le)
    simp only [dirKLPrimitiveSlotBad, mem_ofPred_eq, hx, hff _ le_rfl]

/-- Direct conditional probability bound for the primitive deviations, including
histories outside all population premises (where the event is empty). -/
theorem dirKLPrimitiveSlotBad_slice_le (hGs : DirKLMomGuards P k k.cs k.Ks)
    (hGf : DirKLMomGuards P k k.cf k.Kf) (hGn : DirKLNodeGuards P kn) (hGv : DirKLNodeGuards P kv)
    (σ : DirApproxV3KLSlot P) (q : Ω) :
    approxAsmSlice (dirApproxV3KLLaw P ι) σ
      (dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hGs.hJ σ) q ≤
        dirKLPrimitiveSlotBudget P k kn kv σ := by
  cases σ with
  | cache => simp [dirKLPrimitiveSlotBad, approxAsmSlice, dirKLPrimitiveSlotBudget, dirKLStageBudget]
  | startCov =>
    refine dirKL_slice_le_of_sound' P .startCov _ q
      (if PosteriorExpMoment prior s q.1 k.cs k.Ks ∧
        ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ k.R then
        Tests.covarianceGaussianBadA prior s P.a k.p k.cs k.C₀ k.rate k.D k.B q.1
          (dirApproxV3Cache score s q.1) P.Jcov else ∅) _ ?_ ?_
    · exact (show dirApproxV3KLGaussProbes ι P.Jcov
          (if PosteriorExpMoment prior s q.1 k.cs k.Ks ∧
            ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ k.R then
            Tests.covarianceGaussianBadA prior s P.a k.p k.cs k.C₀ k.rate k.D k.B q.1
              (dirApproxV3Cache score s q.1) P.Jcov else ∅) ≤ _ from by
        split_ifs with hc
        · simpa [dirKLPrimitiveSlotBudget, dirKLStageBudget, dirApproxV3KLLaw] using dirKLStartBad_measure_le hGs s q.1 _ hc.1 hc.2
        · simp)
    · intro g hg
      simpa only [dirKLPrimitiveSlotBad, mem_ofPred_eq, Function.update_self] using hg
  | eulerCov l =>
    refine dirKL_slice_le_of_sound' P (.eulerCov l) _ q
      (dirKLMomBadOrEmpty prior P k k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
        (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
        (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) ⟨0,hGs.hJ⟩) _ ?_ ?_
    · simpa [dirKLPrimitiveSlotBudget, dirKLStageBudget, dirApproxV3KLLaw] using
        dirKLMomBadOrEmpty_measure_le hGf (dirApproxV3KLTime P s h l.succ)
          (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
          (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) ⟨0,hGs.hJ⟩
    · intro g hg
      simpa only [dirKLPrimitiveSlotBad, mem_ofPred_eq, Function.update_self] using hg
  | auxCov kk p =>
    refine dirKL_slice_le_of_sound' P (.auxCov kk p) _ q
      (dirKLMomBadOrEmpty prior P k k.cf k.Kf (s+3*h)
        (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p)
        (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) ⟨0,hGs.hJ⟩) _ ?_ ?_
    · simpa [dirKLPrimitiveSlotBudget, dirKLStageBudget, dirApproxV3KLLaw] using
        dirKLMomBadOrEmpty_measure_le hGf (s+3*h)
          (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p)
          (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) ⟨0,hGs.hJ⟩
    · intro g hg
      have hx := dirKL_auxPoint_congr_before P hJ s h score q.1 kk p
        (f:=q.2) (f':=Function.update q.2 (.auxCov kk p) g) (fun u hu => by simp [hu.ne])
      simpa only [dirKLPrimitiveSlotBad, mem_ofPred_eq, Function.update_self, ← hx] using hg
  | node kk i j =>
    refine dirKL_slice_le_of_sound' P (.node kk i j) _ q
      (dirKLNodeBadOrEmpty prior P kn (coarseNode hJ s h i j)
        (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
        (dirKLNodeAnchor P hJ s h score q.1 i j)) _ ?_ ?_
    · simpa [dirKLPrimitiveSlotBudget, dirKLStageBudget, dirApproxV3KLLaw] using
        dirKLNodeBadOrEmpty_measure_le hGn (coarseNode hJ s h i j)
          (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
          (dirKLNodeAnchor P hJ s h score q.1 i j)
    · intro g hg
      have hx := dirKLNodeNominal_flat_congr hJ s h score q.1 kk i j
        (f:=q.2) (f':=Function.update q.2 (.node kk i j) g) (fun u hu => by simp [hu.ne])
      simpa only [Function.update_self, ← hx] using hg.2
  | validation i j =>
    refine dirKL_slice_le_of_sound' P (.validation i j) _ q
      (dirKLNodeBadOrEmpty prior P kv (dirApproxValNode hNv s h i j)
        (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
        (dirKLValAnchor P hNv s h score q.1 i j)) _ ?_ ?_
    · simpa [dirKLPrimitiveSlotBudget, dirKLStageBudget, dirApproxV3KLLaw] using
        dirKLNodeBadOrEmpty_measure_le hGv (dirApproxValNode hNv s h i j)
          (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
          (dirKLValAnchor P hNv s h score q.1 i j)
    · intro g hg
      have hx := dirKLValNominal_flat_congr hJ hNv s h score q.1 i j
        (f:=q.2) (f':=Function.update q.2 (.validation i j) g) (fun u hu => by simp [hu.ne])
      simpa only [Function.update_self, ← hx] using hg.2

end Generic
section MeasurablePrimitives
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
local notation "E" => EuclideanSpace ℝ ι

/-- Measurability of a score-free exact-estimate tail with variable pre-draw points. -/
theorem dirKLPrimitiveNodeBad_measurable (P : DirApproxParams) (kn : DirKLNodeConsts)
    (u : ℝ) (x anchor g : H → E) (hx : Measurable x) (ha : Measurable anchor) (hg : Measurable g) :
    MeasurableSet {q | g q ∈ dirKLNodeBadOrEmpty prior P kn u (x q) (anchor q)} := by
  have hm := RetainedComparison.approxAsm_measurable_posteriorMean prior u hx
  have hc := RetainedComparison.approxAsm_measurable_covFrob prior u hx
  have hf : Measurable (Channel.posteriorMean prior (u + Real.log (Oracle.queryScale P.a))) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have he := Tests.measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior)
    u P.a x anchor g hx ha hg hf
  have hb : MeasurableSet {q | g q ∈ dirKLNodeBad prior P kn u (x q) (anchor q)} := by
    unfold dirKLNodeBad Oracle.likelihoodErrorScale
    exact measurableSet_lt ((measurable_const.mul (hc.add_const _)).const_mul _)
      (he.sub hm).norm
  have hl := (measurableSet_posteriorExpMoment_general prior u kn.c kn.K hx).inter
    (measurableSet_le (ha.sub hm).norm (measurable_const (a := kn.R)))
  have eq : {q | g q ∈ dirKLNodeBadOrEmpty prior P kn u (x q) (anchor q)} =
      {q | PosteriorExpMoment prior u (x q) kn.c kn.K ∧
        ‖anchor q - Channel.posteriorMean prior u (x q)‖ ≤ kn.R} ∩
      {q | g q ∈ dirKLNodeBad prior P kn u (x q) (anchor q)} := by
    ext q
    simp only [dirKLNodeBadOrEmpty, mem_ofPred_eq, mem_inter_iff]
    split_ifs <;> simp_all
  rw [eq]
  exact hl.inter hb

/-- Measurability of the primitive antithetic tilt/concentration and fixed-probe tail. -/
theorem dirKLPrimitiveMomBad_measurable (P : DirApproxParams) (k : DirKLConsts)
    (c K u : ℝ) (i₀ : Fin P.Jcov) (x anchor : H → E) (G : H → Fin P.Jcov → E)
    (hx : Measurable x) (ha : Measurable anchor) (hg : Measurable G) :
    MeasurableSet {q | G q ∈ dirKLMomBadOrEmpty prior P k c K u (x q) (anchor q) i₀} := by
  have hc := Tests.measurableSet_covarianceHistoryGaussianBadA prior u P.a k.p c k.C₀ k.rate k.D k.B
    x anchor hx ha P.Jcov
  have hc' : MeasurableSet {q | G q ∈ Tests.covarianceGaussianBadA prior u P.a k.p c k.C₀ k.rate k.D k.B
      (x q) (anchor q) P.Jcov} := (measurable_id.prodMk hg) hc
  have hm := RetainedComparison.approxAsm_measurable_posteriorMean prior u hx
  have hcov := RetainedComparison.approxAsm_measurable_covFrob prior u hx
  have hf : Measurable (Channel.posteriorMean prior (u + Real.log (Oracle.queryScale P.a))) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have he := Tests.measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior)
    u P.a x anchor (fun q => G q i₀) hx ha ((measurable_pi_apply i₀).comp hg) hf
  have hp : MeasurableSet {q | G q ∈ Tests.approxMomProbeBadA prior u P.a k.p c k.R k.κp
      (x q) (anchor q) P.Jcov i₀} := by
    unfold Tests.approxMomProbeBadA Oracle.likelihoodErrorScale
    exact measurableSet_lt ((measurable_const.mul (hcov.add_const _)).const_mul _) (he.sub hm).norm
  have hl := (measurableSet_posteriorExpMoment_general prior u c K hx).inter
    (measurableSet_le (ha.sub hm).norm (measurable_const (a := k.R)))
  have eq : {q | G q ∈ dirKLMomBadOrEmpty prior P k c K u (x q) (anchor q) i₀} =
      {q | PosteriorExpMoment prior u (x q) c K ∧
        ‖anchor q - Channel.posteriorMean prior u (x q)‖ ≤ k.R} ∩
      ({q | G q ∈ Tests.covarianceGaussianBadA prior u P.a k.p c k.C₀ k.rate k.D k.B
        (x q) (anchor q) P.Jcov} ∪
       {q | G q ∈ Tests.approxMomProbeBadA prior u P.a k.p c k.R k.κp (x q) (anchor q) P.Jcov i₀}) := by
    ext q
    simp only [dirKLMomBadOrEmpty, dirKLMomBad, Tests.approxMomGaussianBadA, mem_ofPred_eq,
      mem_inter_iff, mem_union]
    split_ifs <;> simp_all
  rw [eq]
  exact hl.inter (hc'.union hp)
end MeasurablePrimitives
section GenericMeasurable
variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts)
local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

theorem dirKLPrimitiveSlotBad_measurable (hscore : Measurable (Function.uncurry score))
    (hJc : 0<P.Jcov) (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hJc σ) := by
  have hc := dirKL_measurable_cache P s score hscore (ι:=ι)
  have hg (σ : DirApproxV3KLSlot P) : Measurable (fun q : Ω => q.2 σ) :=
    (measurable_pi_apply σ).comp measurable_snd
  cases σ with
  | cache => exact MeasurableSet.empty
  | startCov =>
    have hb := Tests.measurableSet_covarianceHistoryGaussianBadA prior s P.a k.p k.cs k.C₀ k.rate k.D k.B
      (fun q : Ω => q.1) (fun q : Ω => dirApproxV3Cache score s q.1) measurable_fst hc P.Jcov
    have hb' := (measurable_id.prodMk (hg .startCov)) hb
    have hm := RetainedComparison.approxAsm_measurable_posteriorMean prior s (measurable_fst (α:=EuclideanSpace ℝ ι)
      (β:=DirApproxV3KLFlat P ι))
    have hl := (measurableSet_posteriorExpMoment_general prior s k.cs k.Ks
      (measurable_fst (α:=EuclideanSpace ℝ ι) (β:=DirApproxV3KLFlat P ι))).inter
      (measurableSet_le (hc.sub hm).norm (measurable_const (a:=k.R)))
    have eq : dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hJc .startCov =
        {q : Ω | PosteriorExpMoment prior s q.1 k.cs k.Ks ∧
          ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ k.R} ∩
        {q : Ω | q.2 .startCov ∈ Tests.covarianceGaussianBadA prior s P.a k.p k.cs k.C₀ k.rate k.D k.B
          q.1 (dirApproxV3Cache score s q.1) P.Jcov} := by
      ext q
      simp only [dirKLPrimitiveSlotBad, mem_ofPred_eq, mem_inter_iff]
      split_ifs <;> simp_all
    rw [eq]
    exact hl.inter hb'
  | eulerCov l =>
    exact dirKLPrimitiveMomBad_measurable prior P k k.cf k.Kf (dirApproxV3KLTime P s h l.succ) ⟨0,hJc⟩ _ _ _
      (dirKL_measurable_eulerPoint P s h score hscore l.succ)
      (MeasurableSlots.measurable_euler_center P s h score hscore l) (hg _)
  | auxCov kk p =>
    exact dirKLPrimitiveMomBad_measurable prior P k k.cf k.Kf (s+3*h) ⟨0,hJc⟩ _ _ _
      (dirKL_measurable_auxPoint P hJ s h score hscore kk p)
      (MeasurableSlots.measurable_lookAheadCenter P s h score hscore) (hg _)
  | node kk i j =>
    exact (MeasurableSet.const _).inter
      (dirKLPrimitiveNodeBad_measurable prior P kn (coarseNode hJ s h i j) _ _ _
        (dirKL_measurable_nodeNominal P hJ s h score hscore kk i j)
        (dirKL_measurable_nodeAnchor P hJ s h score hscore i j) (hg _))
  | validation i j =>
    exact (MeasurableSet.const _).inter
      (dirKLPrimitiveNodeBad_measurable prior P kv (dirApproxValNode hNv s h i j) _ _ _
        (dirKL_measurable_valNominal P hJ hNv s h score hscore i j)
        (dirKL_measurable_valAnchor P hNv s h score hscore i j) (hg _))

/-- The actual reached-draw union. Nonexecution never contributes a Gaussian
estimate/test randomization failure. -/
def dirKLPrimitiveDrawsBad (hJc : 0<P.Jcov) : Set Ω :=
  ⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩
    dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hJc σ

theorem dirKLPrimitiveDrawsBad_measurable (hscore : Measurable (Function.uncurry score)) (hJc : 0<P.Jcov) :
    MeasurableSet (dirKLPrimitiveDrawsBad prior P hJ hNv s h score k kn kv hJc) :=
  MeasurableSet.iUnion fun σ => (dirApproxV3KL_measurableSet_reach score hscore P hJ s h σ).inter
    (dirKLPrimitiveSlotBad_measurable prior P hJ hNv s h score k kn kv hscore hJc σ)

/-- Direct probability of the larger primitive union, never inferred from a
probability bound for the smaller false-decision flags. -/
theorem dirKLPrimitiveDrawsBad_measure_le (hGs : DirKLMomGuards P k k.cs k.Ks)
    (hGf : DirKLMomGuards P k k.cf k.Kf) (hGn : DirKLNodeGuards P kn) (hGv : DirKLNodeGuards P kv)
    (hscore : Measurable (Function.uncurry score)) (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι)) (dirKLPrimitiveDrawsBad prior P hJ hNv s h score k kn kv hGs.hJ) ≤
      μ univ * ∑ σ, dirKLPrimitiveSlotBudget P k kn kv σ := by
  have hmain := approxAsm_union_fail_le (G:=DirApproxV3KLFiber P ι) (dirApproxV3KLLaw P ι) μ (dirKLZeroFlat P)
    (dirApproxV3KLReach P hJ s h score) (dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hGs.hJ)
    (fun σ => dirApproxV3KL_measurableSet_reach score hscore P hJ s h σ)
    (fun σ => dirKLPrimitiveSlotBad_measurable prior P hJ hNv s h score k kn kv hscore hGs.hJ σ)
    (fun σ => dirApproxV3KL_dependsBefore_reach P hJ s h score σ)
    (fun σ => dirKLPrimitiveSlotBad_dependsThrough (prior:=prior) (P:=P) (hJ:=hJ) (hNv:=hNv)
      (s:=s) (h:=h) (score:=score) (k:=k) (kn:=kn) (kv:=kv) hGs.hJ σ)
    (dirKLPrimitiveSlotBudget P k kn kv) (fun σ q _ =>
      dirKLPrimitiveSlotBad_slice_le (prior:=prior) (P:=P) (hJ:=hJ) (hNv:=hNv) (s:=s) (h:=h) (score:=score) (k:=k) (kn:=kn) (kv:=kv) hGs hGf hGn hGv σ q)
  refine hmain.trans ?_
  have hmass : ∀ A : Set Ω, (μ.prod (dirApproxV3KLSeedLaw P ι)) A ≤ μ univ := fun A => by
    refine (measure_mono (subset_univ A)).trans ?_
    have hh := Measure.prod_prod (μ:=μ) (ν:=dirApproxV3KLSeedLaw P ι) univ univ
    simpa [measure_univ] using hh.le
  calc _ ≤ ∑ σ, dirKLPrimitiveSlotBudget P k kn kv σ * μ univ :=
      Finset.sum_le_sum fun σ _ => mul_le_mul' le_rfl (hmass _)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
end GenericMeasurable
end SqrtDiffusion.Algorithm.DirectApprox
