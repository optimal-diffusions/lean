import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireNode
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropMixed

/-!
# Direct route, wiring (gap A): measurability, stage budgets and the union bound with the node stage

Continuation of `DirApproxWireNode.lean`.  The false acceptance events `dirWireFlag` of all slots of the direct
coarse step (second moment tests, mixed-time test, **and the Picard node estimates**) are measurable and depend
only on the starting point and the draws up to their own slot, so the generic first-failure accounting of
`RetainedAssembly/StagewiseFirstFailure.lean` applies unchanged:

* `dirWire_slice_node`: at every history the fresh-draw probability of the false acceptance event at a node is at
  most `dirWireNodeBudget kn = 2 κ^{-p}`;
* `dirWire_union_flag_le`: the union bound over the stages with an arbitrary budget `δ σ` that dominates the
  slice probabilities;
* `dirWire_union_flag_le_mixed`: all stage budgets explicit
  (`μ(univ) · ∑_σ dirWireStageBudget σ`).

Off the node slots every object equals the corresponding one of `DirApproxPropStage.lean`, so the slice lemmas
there apply by definitional unfolding.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Meas

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

theorem dirWire_measurable_nodeNominal (hscore : Measurable (Function.uncurry score)) (k : ℕ) (i j : Fin P.J) :
    Measurable (fun q : Ω => dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k i j) :=
  dirApproxMeasurable_slotPoint score hscore hJ s h (z := fun q : Ω => q.1)
    (m := fun q : Ω => dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
    (st := fun q : Ω => dirApproxVStoredBefore P hJ s h score q.1 (dirApproxToSeeds q.2) k)
    measurable_fst (dirApprox_measurable_cache P s score hscore)
    (dirApprox_measurable_storedBefore P hJ s h score hscore k) i j

theorem dirWire_measurable_nodeEst (hscore : Measurable (Function.uncurry score)) (k : ℕ) (i j : Fin P.J) :
    Measurable (fun q : Ω => dirWireNodeEst P hJ s h score q.1 (dirApproxToSeeds q.2) k i j) := by
  have hsd := dirApprox_seedsMeasurable_prod (P := P) (ι := ι)
  have hg := hsd.rounds k i j
  exact approxMeasurable_estimateValue .coarse P.a score hscore (coarseNode hJ s h i j)
    (dirWire_measurable_nodeNominal P hJ s h score hscore k i j) (measurable_fst.comp hg)
    (measurable_snd.comp hg)

variable (kn : DirWireNodeConsts) (Ec j0 : ℝ)

include hJ in
theorem dirWire_measurableSet_conclSet (hscore : Measurable (Function.uncurry score)) (σ : DirApproxSlot P) :
    MeasurableSet (dirWireConclSet prior P hJ s h score kn Ec j0 σ) := by
  cases σ with
  | startCov => exact dirCert_measurableSet_conclSet prior P hJ s h score Ec j0 hscore .startCov
  | eulerCov => exact dirCert_measurableSet_conclSet prior P hJ s h score Ec j0 hscore .eulerCov
  | mixed => exact dirCert_measurableSet_conclSet prior P hJ s h score Ec j0 hscore .mixed
  | auxCov k p => exact dirCert_measurableSet_conclSet prior P hJ s h score Ec j0 hscore (.auxCov k p)
  | validation i j => exact dirCert_measurableSet_conclSet prior P hJ s h score Ec j0 hscore (.validation i j)
  | node k i j =>
    have hx := dirWire_measurable_nodeNominal P hJ s h score hscore k.val i j
    have he := dirWire_measurable_nodeEst P hJ s h score hscore k.val i j
    have hm := RetainedComparison.approxAsm_measurable_posteriorMean prior (coarseNode hJ s h i j) hx
    have hc := RetainedComparison.approxAsm_measurable_covFrob prior (coarseNode hJ s h i j) hx
    have hb : Measurable (fun q : Ω => dirWireNodeBound prior P kn (coarseNode hJ s h i j)
        (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)) := by
      unfold dirWireNodeBound Oracle.likelihoodErrorScale
      exact (measurable_const.mul (measurable_const.mul (hc.add measurable_const))).add measurable_const
    exact measurableSet_le (he.sub hm).norm hb

include hJ in
theorem dirWire_dependsThrough_conclSet (σ : DirApproxSlot P) :
    ApproxAsmDependsThrough σ (dirWireConclSet prior P hJ s h score kn Ec j0 σ) := by
  cases σ with
  | startCov => exact dirCert_dependsThrough_conclSet prior P hJ s h score Ec j0 .startCov
  | eulerCov => exact dirCert_dependsThrough_conclSet prior P hJ s h score Ec j0 .eulerCov
  | mixed => exact dirCert_dependsThrough_conclSet prior P hJ s h score Ec j0 .mixed
  | auxCov k p => exact dirCert_dependsThrough_conclSet prior P hJ s h score Ec j0 (.auxCov k p)
  | validation i j => exact dirCert_dependsThrough_conclSet prior P hJ s h score Ec j0 (.validation i j)
  | node k i j =>
    intro x f f' hff
    have hx := dirWireNodeNominal_flat_congr (hJ := hJ) (s := s) (h := h) (score := score) (z := x) k i j
      (fun u hu => hff u hu.le)
    have hg : f (.node k i j) = f' (.node k i j) := hff _ le_rfl
    have hr : (dirApproxToSeeds f).rounds k.val i j = (dirApproxToSeeds f').rounds k.val i j := by
      rw [dirApproxToSeeds_rounds_fin, dirApproxToSeeds_rounds_fin, hg]
    simp only [dirWireConclSet, dirWireConclusion, Set.mem_ofPred_eq, dirWireNodeEst, hx, hr]

end Meas

section Flags

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (km : DirPropConsts) (kn : DirWireNodeConsts) (Ec j0 : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

include hJ in
theorem dirWire_measurableSet_side (hscore : Measurable (Function.uncurry score)) {mixedSide : Set Ω}
    (hmix : MeasurableSet mixedSide) (σ : DirApproxSlot P) :
    MeasurableSet (dirWireSide prior P hJ s h score km kn mixedSide σ) := by
  cases σ with
  | startCov => exact measurableSet_dirPropSide (prior := prior) (k := km) hJ s h score hscore hmix .startCov
  | eulerCov => exact measurableSet_dirPropSide (prior := prior) (k := km) hJ s h score hscore hmix .eulerCov
  | mixed => exact measurableSet_dirPropSide (prior := prior) (k := km) hJ s h score hscore hmix .mixed
  | auxCov k p => exact measurableSet_dirPropSide (prior := prior) (k := km) hJ s h score hscore hmix (.auxCov k p)
  | validation i j => exact measurableSet_dirPropSide (prior := prior) (k := km) hJ s h score hscore hmix (.validation i j)
  | node k i j =>
    have hx := dirWire_measurable_nodeNominal P hJ s h score hscore k.val i j
    have hg : Measurable (fun q : Ω => q.2 (.node k i j)) :=
      (measurable_pi_apply (.node k i j : DirApproxSlot P)).comp measurable_snd
    have hfield := Oracle.measurable_normalizedField hscore
    have hf : ∀ t : ℝ, Measurable (Oracle.normalizedField score t) := fun t =>
      hfield.comp (measurable_const.prodMk measurable_id)
    have hloc := measurableSet_posteriorExpMoment_general prior (coarseNode hJ s h i j) kn.c kn.K hx
    have hg1 : Measurable (fun q : Ω => (q.2 (.node k i j)).1) := measurable_fst.comp hg
    have hg2 : Measurable (fun q : Ω => (q.2 (.node k i j)).2) := measurable_snd.comp hg
    have hanchor : Measurable (fun q : Ω => Oracle.anchorEstimate (Oracle.normalizedField score)
        (coarseNode hJ s h i j) P.a (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)
        (q.2 (.node k i j)).1) :=
      (Oracle.measurable_anchorEstimate hfield).comp
        (show Measurable (fun q : Ω => ((coarseNode hJ s h i j, P.a),
          (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j,
            (q.2 (.node k i j)).1, (0 : EuclideanSpace ℝ ι)))) from by fun_prop)
    have hq0 : Measurable (fun q : Ω => Oracle.anchorQuery P.a
        (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j) (q.2 (.node k i j)).1) := by
      unfold Oracle.anchorQuery; fun_prop
    have hq1 : Measurable (fun q : Ω => Oracle.estimateQuery P.a
        (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)
        (Oracle.anchorEstimate (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
          (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j) (q.2 (.node k i j)).1)
        (q.2 (.node k i j)).2) := by
      unfold Oracle.estimateQuery; fun_prop
    have h1 : Measurable (fun q : Ω => Oracle.anchorScoreError prior (Oracle.normalizedField score)
        (coarseNode hJ s h i j) P.a (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)
        (q.2 (.node k i j)).1) := by
      unfold Oracle.anchorScoreError
      have a1 : Measurable (fun q : Ω => Oracle.normalizedField score
          (coarseNode hJ s h i j - Real.log (Oracle.queryScale P.a))
          (Oracle.anchorQuery P.a (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)
            (q.2 (.node k i j)).1)) := (hf _).comp hq0
      have a2 : Measurable (fun q : Ω => Channel.posteriorMean prior
          (coarseNode hJ s h i j - Real.log (Oracle.queryScale P.a))
          (Oracle.anchorQuery P.a (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)
            (q.2 (.node k i j)).1)) :=
        (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk hq0)
      exact (a1.sub a2).norm
    have h2 : Measurable (fun q : Ω => Oracle.estimateScoreError prior (Oracle.normalizedField score)
        (coarseNode hJ s h i j) P.a (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)
        (q.2 (.node k i j)).1 (q.2 (.node k i j)).2) := by
      unfold Oracle.estimateScoreError
      have a1 : Measurable (fun q : Ω => Oracle.normalizedField score
          (coarseNode hJ s h i j + Real.log (Oracle.queryScale P.a))
          (Oracle.estimateQuery P.a (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)
            (Oracle.anchorEstimate (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
              (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j) (q.2 (.node k i j)).1)
            (q.2 (.node k i j)).2)) := (hf _).comp hq1
      have a2 : Measurable (fun q : Ω => Channel.posteriorMean prior
          (coarseNode hJ s h i j + Real.log (Oracle.queryScale P.a))
          (Oracle.estimateQuery P.a (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)
            (Oracle.anchorEstimate (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
              (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j) (q.2 (.node k i j)).1)
            (q.2 (.node k i j)).2)) :=
        (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk hq1)
      exact (a1.sub a2).norm
    have hscoreSet : MeasurableSet {q : Ω | DirWireNodeScore prior P kn (Oracle.normalizedField score)
        (coarseNode hJ s h i j) (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j)
        (q.2 (.node k i j))} :=
      (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)
    exact hloc.inter hscoreSet

theorem dirWire_dependsThrough_side {mixedSide : Set Ω}
    (hmix : ApproxAsmDependsThrough (.mixed : DirApproxSlot P) mixedSide) (σ : DirApproxSlot P) :
    ApproxAsmDependsThrough σ (dirWireSide prior P hJ s h score km kn mixedSide σ) := by
  cases σ with
  | startCov => exact dirPropSide_dependsThrough (prior := prior) (k := km) hJ s h score hmix .startCov
  | eulerCov => exact dirPropSide_dependsThrough (prior := prior) (k := km) hJ s h score hmix .eulerCov
  | mixed => exact dirPropSide_dependsThrough (prior := prior) (k := km) hJ s h score hmix .mixed
  | auxCov k p => exact dirPropSide_dependsThrough (prior := prior) (k := km) hJ s h score hmix (.auxCov k p)
  | validation i j => exact dirPropSide_dependsThrough (prior := prior) (k := km) hJ s h score hmix (.validation i j)
  | node k i j =>
    intro x f f' hff
    have hx := dirWireNodeNominal_flat_congr (hJ := hJ) (s := s) (h := h) (score := score) (z := x) k i j
      (fun u hu => hff u hu.le)
    have hg : f (.node k i j) = f' (.node k i j) := hff _ le_rfl
    simp only [dirWireSide, dirWireNodeSideSet, Set.mem_ofPred_eq, hx, hg]

include hJ in
theorem dirWire_measurableSet_flag (hscore : Measurable (Function.uncurry score)) {mixedSide : Set Ω}
    (hside : ∀ σ, MeasurableSet (dirWireSide prior P hJ s h score km kn mixedSide σ)) (σ : DirApproxSlot P) :
    MeasurableSet (dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide) σ) :=
  ((dirApprox_measurableSet_decisionSet P hJ s h score hscore σ).inter (hside σ)).inter
    (dirWire_measurableSet_conclSet prior P hJ s h score kn Ec j0 hscore σ).compl

end Flags

section Slice

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (km : DirPropConsts) (kn : DirWireNodeConsts) (Ec j0 : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

/-- **Stage budget from a soundness statement** (as `dirCert_slice_le_of_sound`, for the flags with the node
stage). -/
theorem dirWire_slice_le_of_sound (side : DirApproxSlot P → Set Ω) (σ : DirApproxSlot P) (q : Ω)
    (Bad : Set (DirApproxFiber P ι σ)) (δ : ℝ≥0∞) (hBad : dirApproxLaw P ι σ Bad ≤ δ)
    (hsound : ∀ g, (q.1, Function.update q.2 σ g) ∈
      dirWireFlag prior P hJ s h score kn Ec j0 side σ → g ∈ Bad) :
    approxAsmSlice (dirApproxLaw P ι) σ (dirWireFlag prior P hJ s h score kn Ec j0 side σ) q ≤ δ := by
  unfold approxAsmSlice
  refine le_trans (measure_mono ?_) hBad
  intro g hg
  have hg' : (q.1, Function.update q.2 σ g) ∈ dirWireFlag prior P hJ s h score kn Ec j0 side σ := by
    have e : @Function.update _ _ (fun a b => LinearOrder.toDecidableEq a b) q.2 σ g =
        Function.update q.2 σ g := by
      congr 1
      exact Subsingleton.elim _ _
    have hg2 : (q.1, @Function.update _ _ (fun a b => LinearOrder.toDecidableEq a b) q.2 σ g) ∈
        dirWireFlag prior P hJ s h score kn Ec j0 side σ := hg
    rwa [e] at hg2
  exact hsound g hg'

/-- The exceptional set of a node stage when the localization side condition holds at the nominal point, and
the empty set otherwise. -/
def dirWireNodeBadOrEmpty (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : ℝ)
    (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  if PosteriorExpMoment prior u x kn.c kn.K then
    Oracle.coarseOracleException prior field u P.a kn.p kn.c kn.D kn.R kn.κ x
  else ∅

variable {prior P kn}

theorem dirWireNodeBadOrEmpty_measure_le (hG : DirWireNodeGuards P kn)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hfield : Measurable (Function.uncurry field))
    (u : ℝ) (x : EuclideanSpace ℝ ι) :
    dirApproxGaussPair ι (dirWireNodeBadOrEmpty prior P kn field u x) ≤ dirWireNodeBudget kn := by
  unfold dirWireNodeBadOrEmpty
  split_ifs with hloc
  · exact dirWire_node_exception_mass hG hfield u x hloc
  · simp

/-- A false acceptance at the node `(k, i, j)`, with the slot's own draw replaced by `g`, lies in the
exceptional set of its estimate. -/
theorem dirWire_node_flag_subset' (hG : DirWireNodeGuards P kn)
    (hscore : Measurable (Function.uncurry score)) (mixedSide : Set Ω)
    (k : Fin P.K) (i j : Fin P.J) (f : DirApproxFlat P ι) (z : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.node k i j : DirApproxSlot P) g) ∈
      dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide)
        (.node k i j)) :
    g ∈ dirWireNodeBadOrEmpty prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i j)
      (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f) k.val i j) := by
  obtain ⟨⟨-, hside⟩, hncl⟩ := hmem
  set f' := Function.update f (.node k i j : DirApproxSlot P) g with hf'
  have hbefore : ∀ u, u < (.node k i j : DirApproxSlot P) → f u = f' u := fun u hu => by
    simp [hf', Function.update_of_ne hu.ne]
  have hx := dirWireNodeNominal_flat_congr (hJ := hJ) (s := s) (h := h) (score := score) (z := z) k i j hbefore
  have hg : f' (.node k i j) = g := by simp [hf']
  have hgr : (dirApproxToSeeds f').rounds k.val i j = g := by
    rw [dirApproxToSeeds_rounds_fin, hg]
  obtain ⟨hloc0, hscoreg⟩ := hside
  have hloc : PosteriorExpMoment prior (coarseNode hJ s h i j)
      (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f) k.val i j) kn.c kn.K := by
    have h1 : PosteriorExpMoment prior (coarseNode hJ s h i j)
        (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f') k.val i j) kn.c kn.K := hloc0
    rw [← hx] at h1
    exact h1
  have hscore' : DirWireNodeScore prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i j)
      (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f) k.val i j) g := by
    have h1 := hscoreg
    change DirWireNodeScore prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i j)
      (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f') k.val i j) (f' (.node k i j)) at h1
    rw [hg, ← hx] at h1
    exact h1
  have hncl' : ¬ ‖(Oracle.runEstimate .coarse (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
        (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f) k.val i j) g.1 g.2).value -
        Channel.posteriorMean prior (coarseNode hJ s h i j)
          (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f) k.val i j)‖ ≤
      dirWireNodeBound prior P kn (coarseNode hJ s h i j)
        (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f) k.val i j) := by
    intro hc
    apply hncl
    change ‖dirWireNodeEst P hJ s h score z (dirApproxToSeeds f') k.val i j -
          Channel.posteriorMean prior (coarseNode hJ s h i j)
            (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f') k.val i j)‖ ≤
        dirWireNodeBound prior P kn (coarseNode hJ s h i j)
          (dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f') k.val i j)
    unfold dirWireNodeEst
    rw [hgr, ← hx]
    exact hc
  unfold dirWireNodeBadOrEmpty
  simp only [hloc, ↓reduceIte]
  exact dirWire_node_flag_subset hG (Oracle.measurable_normalizedField hscore) _ _ hloc g hscore' hncl'

end Slice

section Union

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (km : DirPropConsts) (kn : DirWireNodeConsts) (Ec j0 : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

variable {prior P km kn}

/-- **At every history, the fresh-draw probability of the false acceptance event at a node is at most
`2 κ^{-p}`** (the exceptional set of the single coarse estimate at the node, under the exponential moment bound
at the nominal point). -/
theorem dirWire_slice_node (hG : DirWireNodeGuards P kn) (hscore : Measurable (Function.uncurry score))
    (mixedSide : Set Ω) (k : Fin P.K) (i j : Fin P.J) (q : Ω) :
    approxAsmSlice (dirApproxLaw P ι) (.node k i j)
      (dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide)
        (.node k i j)) q ≤ dirWireNodeBudget kn :=
  dirWire_slice_le_of_sound prior P hJ s h score kn Ec j0 _ (.node k i j) q
    (dirWireNodeBadOrEmpty prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i j)
      (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j))
    (dirWireNodeBudget kn)
    (dirWireNodeBadOrEmpty_measure_le hG (Oracle.measurable_normalizedField hscore) _ _)
    (fun g hg => dirWire_node_flag_subset' hJ s h score km Ec j0 hG hscore mixedSide k i j q.2 q.1 g hg)

/-- Off the node slots the flag with the node stage is the flag of `DirApproxPropStage.lean`. -/
theorem dirWireFlag_eq_of_not_node (mixedSide : Set Ω) (σ : DirApproxSlot P)
    (hσ : ∀ k i j, σ ≠ .node k i j) :
    dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide) σ =
      dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score km mixedSide) σ := by
  cases σ with
  | node k i j => exact absurd rfl (hσ k i j)
  | _ => rfl

include hJ in
/-- **Union bound over all stages, node stage included** (the generic first-failure accounting).  If `δ σ`
bounds the fresh-draw probability of the false acceptance event at every retained history, then the probability
that some reached stage has a false acceptance is at most `∑_σ δ σ (μ ⊗ ν)(retained set of σ)`. -/
theorem dirWire_union_flag_le (hscore : Measurable (Function.uncurry score))
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] {mixedSide : Set Ω}
    (hmS : MeasurableSet mixedSide) (hmD : ApproxAsmDependsThrough (.mixed : DirApproxSlot P) mixedSide)
    (δ : DirApproxSlot P → ℝ≥0∞)
    (hδ : ∀ σ, ∀ q ∈ approxAsmRetained (G := DirApproxFiber P ι) (dirApproxReach P hJ s h score)
        (dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide)) σ,
      approxAsmSlice (dirApproxLaw P ι) σ
        (dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide) σ) q ≤
        δ σ) :
    (μ.prod (dirApproxSeedLaw P ι))
        (⋃ σ, dirApproxReach P hJ s h score σ ∩
          dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide) σ) ≤
      ∑ σ, δ σ * (μ.prod (dirApproxSeedLaw P ι))
        (approxAsmRetained (G := DirApproxFiber P ι) (dirApproxReach P hJ s h score)
          (dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide))
          σ) :=
  approxAsm_union_fail_le (G := DirApproxFiber P ι) (dirApproxLaw P ι) μ (dirCertZeroFlat P)
    (dirApproxReach P hJ s h score)
    (dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide))
    (fun σ => dirApprox_measurableSet_reach P hJ s h score hscore σ)
    (fun σ => dirWire_measurableSet_flag prior P hJ s h score km kn Ec j0 hscore
      (dirWire_measurableSet_side prior P hJ s h score km kn hscore hmS) σ)
    (fun σ => dirApprox_dependsBefore_reach P hJ s h score σ)
    (fun σ => by
      have h1 := dirApprox_dependsThrough_decisionSet P hJ s h score σ
      have h2 := dirWire_dependsThrough_side prior P hJ s h score km kn hmD σ
      have h3 := dirWire_dependsThrough_conclSet prior P hJ s h score kn Ec j0 σ
      intro x f f' hff
      have a1 := h1 x f f' hff
      have a2 := h2 x f f' hff
      have a3 := h3 x f f' hff
      simp only [dirWireFlag, Set.mem_inter_iff, Set.mem_compl_iff]
      rw [a1, a2, a3])
    δ hδ

include hJ in
/-- **Union bound with every stage budget explicit.**  Under the guards of the second moment stages
(`DirPropMomGuards`), of the node stage (`DirWireNodeGuards`) and a mixed-time budget `δmix`, the probability
that some reached stage has a false acceptance (accepted, localization and score side conditions hold,
conclusion fails) is at most `μ(univ) · ∑_σ δ_σ`: `dirPropMomBudget` at the starting, Euler and auxiliary
slots, `δmix` at the mixed-time slot, `2 κ^{-p}` at every Picard node, and `0` at the validation nodes. -/
theorem dirWire_union_flag_le_mixed (hG : DirPropMomGuards P km) (hGn : DirWireNodeGuards P kn)
    (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hEc : Tests.approxMomProbeOffset P.a km.p (1 / 32) km.R km.cCov P.L km.κp +
      Tests.approxMomProbeSlope P.a km.p (1 / 32) km.κp * (3 * (P.κmom * P.L)) ≤ Ec)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] {mixedSide : Set Ω}
    (hmS : MeasurableSet mixedSide) (hmD : ApproxAsmDependsThrough (.mixed : DirApproxSlot P) mixedSide)
    (δmix : ℝ≥0∞)
    (hmix : ∀ q : Ω, approxAsmSlice (dirApproxLaw P ι) .mixed
      (dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score km mixedSide) .mixed) q ≤
        δmix) :
    (μ.prod (dirApproxSeedLaw P ι))
        (⋃ σ, dirApproxReach P hJ s h score σ ∩
          dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide) σ) ≤
      μ univ * ∑ σ, dirWireStageBudget P km kn δmix σ := by
  refine (dirWire_union_flag_le (prior := prior) (km := km) (kn := kn) hJ s h score Ec j0 hscore μ hmS hmD
    (dirWireStageBudget P km kn δmix) ?_).trans ?_
  · intro σ q _
    cases σ with
    | startCov =>
      exact dirProp_slice_startCov (prior := prior) hJ s h score mixedSide Ec j0 hG hscore hEc q
    | eulerCov =>
      exact dirProp_slice_eulerCov (prior := prior) hJ s h score mixedSide Ec j0 hG hscore hh h3 q
    | mixed => exact hmix q
    | node kk i i' => exact dirWire_slice_node hJ s h score Ec j0 hGn hscore mixedSide kk i i' q
    | auxCov kk p =>
      exact dirProp_slice_auxCov (prior := prior) hJ s h score mixedSide Ec j0 hG hscore hh h3 kk p q
    | validation i j =>
      exact dirProp_slice_validation (prior := prior) (k := km) hJ s h score mixedSide Ec j0 i j q
  · have hmass : ∀ A : Set Ω, (μ.prod (dirApproxSeedLaw P ι)) A ≤ μ univ := fun A => by
      refine (measure_mono (subset_univ A)).trans ?_
      have := Measure.prod_prod (μ := μ) (ν := dirApproxSeedLaw P ι) univ univ
      rw [Set.univ_prod_univ, measure_univ (μ := dirApproxSeedLaw P ι), mul_one] at this
      exact this.le
    calc _ ≤ ∑ σ, dirWireStageBudget P km kn δmix σ * μ univ :=
          Finset.sum_le_sum fun σ _ => mul_le_mul' le_rfl (hmass _)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

end Union

end SqrtDiffusion.Algorithm.DirectApprox
