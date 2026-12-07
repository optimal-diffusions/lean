import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropNode
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropStage

/-!
# `main_upper_v3` with the forward KL program: the node slots (accuracy of the Picard nodal estimates)

Retarget of `DirApproxWireNode.lean` / `DirApproxWireUnion.lean` (node part).  The nodal estimate of round `k` at the node `(i, j)` is
`covarianceProbeEstimate field u a x (e^{u-s} m̂_s^cache) g` with `u = coarseNode i j`, `x` the stored curve before round `k` at `u`, and
the slot's own Gaussian `g` (`dirApproxV3RowField`); there is no anchor draw.  Its accuracy is `dirKLNodeBound` (x-dependent), outside the
likelihood tail event of probability `κ_p^{-p}` and under the returned-error bound:

* `dirKL_node_flag_subset`, `dirKLNodeBad_measure_le`: fibre level (`approxMomRetainedProbeA_error_le`, `approxMomProbe_gaussian_tail`);
* `dirKLNodeFlag`: the false acceptance event at a node slot (a separate family, empty off the nodes: `dirKLFlag` has the conclusion `True`
  there); `dirKL_slice_node_flag`: slice bound `κ_p^{-p}` at every history; `dirKL_union_nodeFlag_le`: the union bound.

A shared panel endpoint (`i ≥ 1`, `j = 0`) carries a flag with its own unread draw, which only enlarges the sum (the estimate is controlled at the owner
slot, `dirApproxV3RowField_node`).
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

/-! ### Fibre level -/

section Fiber

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (kn : DirKLNodeConsts)

/-- The numerical guards of the node stage (`approxMomProbe_gaussian_tail`, `approxMomRetainedProbeA_error_le`). -/
structure DirKLNodeGuards (P : DirApproxParams) (kn : DirKLNodeConsts) : Prop where
  ha : 0 < P.a
  hp : 2 ≤ kn.p
  hc : 0 < kn.c
  hK1 : 1 ≤ kn.K
  hR : 0 ≤ kn.R
  hsmall : P.a * kn.p * kn.R ^ 2 ≤ 1 / 4
  hcut : 8 * kn.K / kn.c ≤ kn.R ^ 2
  hκp : 1 < kn.κp

/-- The likelihood tail event of the node estimate at a nominal point `(u, x)` with anchor. -/
def dirKLNodeBad (u : ℝ) (x anchor : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {g | kn.κp * Oracle.likelihoodErrorScale prior u P.a kn.p kn.c kn.R x <
    ‖Oracle.exactEstimateAtAnchor prior u P.a x anchor g - Channel.posteriorMean prior u x‖}

/-- The side condition at a node: localization, anchor accuracy and the returned-error bound of the slot's own query. -/
def DirKLNodeSide (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : ℝ)
    (x anchor g : EuclideanSpace ℝ ι) : Prop :=
  PosteriorExpMoment prior u x kn.c kn.K ∧ ‖anchor - Channel.posteriorMean prior u x‖ ≤ kn.R ∧
    ‖Tests.covarianceProbeEstimate field u P.a x anchor g -
      Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u P.a x anchor g‖ ≤ kn.cCov * Real.sqrt P.a * P.L

variable {prior P kn}

/-- **Soundness off the tail event.**  A node estimate that satisfies the side conditions and violates `dirKLNodeBound` has its draw in
`dirKLNodeBad`. -/
theorem dirKL_node_flag_subset {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (u : ℝ) (x anchor g : EuclideanSpace ℝ ι) (hside : DirKLNodeSide prior P kn field u x anchor g)
    (hnot : ¬ ‖Tests.covarianceProbeEstimate field u P.a x anchor g - Channel.posteriorMean prior u x‖ ≤
      dirKLNodeBound prior P kn u x) :
    g ∈ dirKLNodeBad prior P kn u x anchor := by
  by_contra hg
  have hgood : (fun _ : Fin 1 => g) ∉ Tests.approxMomProbeBadA prior u P.a kn.p kn.c kn.R kn.κp x anchor 1 ⟨0, one_pos⟩ :=
    hg
  have := Tests.approxMomRetainedProbeA_error_le prior field u P.a kn.p kn.c kn.R kn.κp kn.cCov P.L x anchor 1
    ⟨0, one_pos⟩ (fun _ => g) hgood hside.2.2
  exact hnot this

/-- Mass of the tail event: at most `κ_p^{-p}`. -/
theorem dirKLNodeBad_measure_le (hG : DirKLNodeGuards P kn) (u : ℝ) (x anchor : EuclideanSpace ℝ ι)
    (hloc : PosteriorExpMoment prior u x kn.c kn.K) (hanc : ‖anchor - Channel.posteriorMean prior u x‖ ≤ kn.R) :
    stdGaussian (EuclideanSpace ℝ ι) (dirKLNodeBad prior P kn u x anchor) ≤ ENNReal.ofReal kn.κp ^ (-kn.p) := by
  have hrad := Oracle.radial_moment_of_matched_moment prior u kn.c kn.K x hG.hc hloc.1 hloc.2
  exact Tests.approxMomProbe_gaussian_tail prior u P.a kn.p kn.c kn.K kn.R kn.κp x anchor hG.ha hG.hp hG.hc hG.hK1
    hG.hR hG.hsmall hG.hcut hG.hκp hanc hrad.1 hrad.2

/-- The tail event when the localization and anchor conditions hold at the node, and the empty set otherwise. -/
def dirKLNodeBadOrEmpty (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (P : DirApproxParams)
    (kn : DirKLNodeConsts) (u : ℝ) (x anchor : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  if PosteriorExpMoment prior u x kn.c kn.K ∧ ‖anchor - Channel.posteriorMean prior u x‖ ≤ kn.R then
    dirKLNodeBad prior P kn u x anchor else ∅

theorem dirKLNodeBadOrEmpty_of_mem {u : ℝ} {x anchor g : EuclideanSpace ℝ ι}
    (hloc : PosteriorExpMoment prior u x kn.c kn.K) (hanc : ‖anchor - Channel.posteriorMean prior u x‖ ≤ kn.R)
    (hg : g ∈ dirKLNodeBad prior P kn u x anchor) : g ∈ dirKLNodeBadOrEmpty prior P kn u x anchor := by
  unfold dirKLNodeBadOrEmpty
  simp only [hloc, hanc, and_self, ↓reduceIte]
  exact hg

theorem dirKLNodeBadOrEmpty_measure_le (hG : DirKLNodeGuards P kn) (u : ℝ) (x anchor : EuclideanSpace ℝ ι) :
    stdGaussian (EuclideanSpace ℝ ι) (dirKLNodeBadOrEmpty prior P kn u x anchor) ≤ ENNReal.ofReal kn.κp ^ (-kn.p) := by
  unfold dirKLNodeBadOrEmpty
  split_ifs with hloc
  · exact dirKLNodeBad_measure_le hG u x anchor hloc.1 hloc.2
  · simp

end Fiber

/-! ### The node slots of the program -/

section Program

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (kn : DirKLNodeConsts)

/-- **The nominal point of the node `(i, j)` in round `k`**: the stored curve before round `k` at the node time (reads the rounds `< k`). -/
def dirKLNodeNominal (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι) (k : ℕ) (i j : Fin P.J) :
    EuclideanSpace ℝ ι :=
  dirApproxNodePoint hJ s h z (dirApproxV3Cache score s z) (dirApproxV3VStoredBefore P hJ s h score z sd.toV3 k) i j

/-- The anchor of the node estimate: the rescaled cache `e^{u-s} m̂_s^cache`. -/
def dirKLNodeAnchor (z : EuclideanSpace ℝ ι) (i j : Fin P.J) : EuclideanSpace ℝ ι :=
  Real.exp (coarseNode hJ s h i j - s) • dirApproxV3Cache score s z

/-- **The posterior mean estimate at the node `(i, j)` of round `k` with the slot's own draw `g`.** -/
def dirKLNodeEst (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι) (k : ℕ) (i j : Fin P.J)
    (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Tests.covarianceProbeEstimate (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
    (dirKLNodeNominal P hJ s h score z sd k i j) (dirKLNodeAnchor P hJ s h score z i j) g

/-- The conclusion at the node `(k, i, j)`: the estimate error is at most `dirKLNodeBound`. -/
def dirKLNodeConclSet (k : Fin P.K) (i j : Fin P.J) :
    Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | ‖dirKLNodeEst P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) k i j (q.2 (.node k i j)) -
      Channel.posteriorMean prior (coarseNode hJ s h i j)
        (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) k i j)‖ ≤
    dirKLNodeBound prior P kn (coarseNode hJ s h i j)
      (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) k i j)}

/-- The side condition at the node `(k, i, j)`. -/
def dirKLNodeSideSet (k : Fin P.K) (i j : Fin P.J) : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | DirKLNodeSide prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i j)
    (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) k i j)
    (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node k i j))}

/-- **The false acceptance events of the node stage** (empty off the node slots). -/
def dirKLNodeFlag : DirApproxV3KLSlot P → Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
  | .node k i j => dirKLNodeSideSet prior P hJ s h score kn k i j ∩ (dirKLNodeConclSet prior P hJ s h score kn k i j)ᶜ
  | _ => ∅

variable {P}

theorem dirKL_node_lt_node {j k : Fin P.K} (hjk : j < k) (a b c d : Fin P.J) :
    (.node j a b : DirApproxV3KLSlot P) < .node k c d := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex, hjk]

/-- Two flat seed families that agree strictly before the node slot `(k, i, j)` give the same rounds `< k`. -/
theorem dirKL_node_before {f f' : DirApproxV3KLFlat P ι} (k : Fin P.K) (i j : Fin P.J)
    (hff : ∀ u, u < (.node k i j : DirApproxV3KLSlot P) → f u = f' u) :
    ∀ j', j' < k.val → (dirApproxV3KLToSeeds f).toV3.rounds j' = (dirApproxV3KLToSeeds f').toV3.rounds j' := by
  intro j' hj'
  have hjk : j' < P.K := lt_trans hj' k.2
  exact dirApproxV3KL_toSeeds_rounds_congr P f f' ⟨j', hjk⟩
    (fun a b => hff _ (dirKL_node_lt_node (by exact hj') a b i j))

theorem dirKLNodeNominal_flat_congr {f f' : DirApproxV3KLFlat P ι} (z : EuclideanSpace ℝ ι) (k : Fin P.K)
    (i j : Fin P.J) (hff : ∀ u, u < (.node k i j : DirApproxV3KLSlot P) → f u = f' u) :
    dirKLNodeNominal P hJ s h score z (dirApproxV3KLToSeeds f) k i j =
      dirKLNodeNominal P hJ s h score z (dirApproxV3KLToSeeds f') k i j := by
  unfold dirKLNodeNominal
  rw [dirApproxV3VStoredBefore_congr P hJ s h score z _ _ k (dirKL_node_before k i j hff)]

variable (P)

/-- A false acceptance at the node `(kk, i, i')`, with the draw of the slot replaced by `g`, lies in the tail event (if the
localization and anchor conditions hold, and the empty set otherwise). -/
theorem dirKL_node_flag_subset' (kk : Fin P.K) (i i' : Fin P.J)
    (f : DirApproxV3KLFlat P ι) (z : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.node kk i i' : DirApproxV3KLSlot P) g) ∈
      dirKLNodeFlag prior P hJ s h score kn (.node kk i i')) :
    g ∈ dirKLNodeBadOrEmpty prior P kn (coarseNode hJ s h i i')
      (dirKLNodeNominal P hJ s h score z (dirApproxV3KLToSeeds f) kk i i')
      (dirKLNodeAnchor P hJ s h score z i i') := by
  obtain ⟨hside, hncl⟩ := hmem
  set f' := Function.update f (.node kk i i' : DirApproxV3KLSlot P) g with hf'
  have hbefore : ∀ u, u < (.node kk i i' : DirApproxV3KLSlot P) → f u = f' u := fun u hu => by
    simp [hf', Function.update_of_ne hu.ne]
  have hx := dirKLNodeNominal_flat_congr hJ s h score z kk i i' hbefore
  have hg : f' (.node kk i i') = g := by simp [hf']
  have hside' : DirKLNodeSide prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i i')
      (dirKLNodeNominal P hJ s h score z (dirApproxV3KLToSeeds f') kk i i')
      (dirKLNodeAnchor P hJ s h score z i i') g := by
    have h1 := hside
    change DirKLNodeSide prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i i')
      (dirKLNodeNominal P hJ s h score z (dirApproxV3KLToSeeds f') kk i i')
      (dirKLNodeAnchor P hJ s h score z i i') (f' (.node kk i i')) at h1
    rwa [hg] at h1
  have hncl' : ¬ ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (coarseNode hJ s h i i') P.a
      (dirKLNodeNominal P hJ s h score z (dirApproxV3KLToSeeds f') kk i i')
      (dirKLNodeAnchor P hJ s h score z i i') g -
      Channel.posteriorMean prior (coarseNode hJ s h i i')
        (dirKLNodeNominal P hJ s h score z (dirApproxV3KLToSeeds f') kk i i')‖ ≤
      dirKLNodeBound prior P kn (coarseNode hJ s h i i')
        (dirKLNodeNominal P hJ s h score z (dirApproxV3KLToSeeds f') kk i i') := by
    intro hc
    apply hncl
    simp only [dirKLNodeConclSet, Set.mem_ofPred_eq, dirKLNodeEst, hg]
    exact hc
  generalize dirKLNodeNominal P hJ s h score z (dirApproxV3KLToSeeds f') kk i i' = x' at hside' hncl' hx
  subst hx
  exact dirKLNodeBadOrEmpty_of_mem hside'.1 hside'.2.1 (dirKL_node_flag_subset _ _ _ g hside' hncl')

/-- Stage budget from a soundness statement, for an arbitrary event `B`. -/
theorem dirKL_slice_le_of_sound' (σ : DirApproxV3KLSlot P) (B : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (Bad : Set (DirApproxV3KLFiber P ι σ)) (δ : ℝ≥0∞) (hBad : dirApproxV3KLLaw P ι σ Bad ≤ δ)
    (hsound : ∀ g, (q.1, Function.update q.2 σ g) ∈ B → g ∈ Bad) :
    approxAsmSlice (dirApproxV3KLLaw P ι) σ B q ≤ δ := by
  unfold approxAsmSlice
  refine le_trans (measure_mono ?_) hBad
  intro g hg
  have hg' : (q.1, Function.update q.2 σ g) ∈ B := by
    have e : @Function.update _ _ (fun a b => LinearOrder.toDecidableEq a b) q.2 σ g =
        Function.update q.2 σ g := by
      congr 1
      exact Subsingleton.elim _ _
    have hg2 : (q.1, @Function.update _ _ (fun a b => LinearOrder.toDecidableEq a b) q.2 σ g) ∈ B := hg
    rwa [e] at hg2
  exact hsound g hg'

/-- Slice at a node slot: at most `κ_p^{-p}` at every history. -/
theorem dirKL_slice_node_flag (hG : DirKLNodeGuards P kn) (kk : Fin P.K) (i i' : Fin P.J)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    approxAsmSlice (dirApproxV3KLLaw P ι) (.node kk i i')
      (dirKLNodeFlag prior P hJ s h score kn (.node kk i i')) q ≤ ENNReal.ofReal kn.κp ^ (-kn.p) :=
  dirKL_slice_le_of_sound' P (.node kk i i') _ q
    (dirKLNodeBadOrEmpty prior P kn (coarseNode hJ s h i i')
      (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i i')
      (dirKLNodeAnchor P hJ s h score q.1 i i')) _
    (dirKLNodeBadOrEmpty_measure_le (prior := prior) hG _ _ _)
    (fun g hg => dirKL_node_flag_subset' prior P hJ s h score kn kk i i' q.2 q.1 g hg)

/-! ### Measurability, dependence and the union bound over the node slots -/

section NodeUnion

theorem dirKL_measurable_nodeNominal (hscore : Measurable (Function.uncurry score)) (k : ℕ) (i j : Fin P.J) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) k i j) := by
  have hsd := dirApproxV3KL_seedsMeasurable_prod (P := P) (ι := ι)
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  unfold dirKLNodeNominal dirApproxNodePoint
  exact measurable_coarseStoredEval hJ s h (coarseNode hJ s h i j) measurable_fst hc
    (dirApproxV3Measurable_storedRecurrence score hscore hJ s h P.a measurable_fst hc
      (g := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3.rounds)
      (fun k i j => hsd.rounds k i j) k)

theorem dirKL_measurable_nodeAnchor (hscore : Measurable (Function.uncurry score)) (i j : Fin P.J) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => dirKLNodeAnchor P hJ s h score q.1 i j) :=
  (dirKL_measurable_cache P s score hscore).const_smul (Real.exp (coarseNode hJ s h i j - s))

theorem dirKL_measurableSet_nodeFlag (hscore : Measurable (Function.uncurry score)) (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLNodeFlag prior P hJ s h score kn σ) := by
  cases σ with
  | node k i j =>
    have hx := dirKL_measurable_nodeNominal P hJ s h score hscore k i j
    have hβ := dirKL_measurable_nodeAnchor P hJ s h score hscore i j
    have hg : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => q.2 (.node k i j)) :=
      (measurable_pi_apply (.node k i j : DirApproxV3KLSlot P)).comp measurable_snd
    have hf : Measurable (Oracle.normalizedField score (coarseNode hJ s h i j + Real.log (Oracle.queryScale P.a))) :=
      (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_id)
    have hm : Measurable (Channel.posteriorMean prior (coarseNode hJ s h i j + Real.log (Oracle.queryScale P.a))) :=
      (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
    have hest := Tests.measurable_covarianceHistoryProbeEstimate (Oracle.normalizedField score)
      (coarseNode hJ s h i j) P.a _ _ _ hx hβ hg hf
    have hmean := RetainedComparison.approxAsm_measurable_posteriorMean prior (coarseNode hJ s h i j) hx
    have hcov := RetainedComparison.approxAsm_measurable_covFrob prior (coarseNode hJ s h i j) hx
    have hside : MeasurableSet (dirKLNodeSideSet prior P hJ s h score kn k i j) := by
      have : dirKLNodeSideSet prior P hJ s h score kn k i j =
          {q | PosteriorExpMoment prior (coarseNode hJ s h i j)
              (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) k i j) kn.c kn.K} ∩
          ({q | ‖dirKLNodeAnchor P hJ s h score q.1 i j - Channel.posteriorMean prior (coarseNode hJ s h i j)
              (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) k i j)‖ ≤ kn.R} ∩
          {q | ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
              (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) k i j)
              (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node k i j)) -
            Tests.covarianceProbeEstimate (Channel.posteriorMean prior) (coarseNode hJ s h i j) P.a
              (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) k i j)
              (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node k i j))‖ ≤ kn.cCov * Real.sqrt P.a * P.L}) := by
        ext q; rfl
      rw [this]
      exact (measurableSet_posteriorExpMoment_general prior _ kn.c kn.K hx).inter
        ((measurableSet_le (hβ.sub hmean).norm measurable_const).inter
          (measurableSet_le (hest.sub (Tests.measurable_covarianceHistoryProbeEstimate
            (Channel.posteriorMean prior) (coarseNode hJ s h i j) P.a _ _ _ hx hβ hg hm)).norm measurable_const))
    have hconcl : MeasurableSet (dirKLNodeConclSet prior P hJ s h score kn k i j) := by
      unfold dirKLNodeConclSet dirKLNodeBound
      exact measurableSet_le (hest.sub hmean).norm
        (measurable_const.add (measurable_const.mul hcov))
    exact hside.inter hconcl.compl
  | cache => exact MeasurableSet.empty
  | startCov => exact MeasurableSet.empty
  | eulerCov l => exact MeasurableSet.empty
  | auxCov k p => exact MeasurableSet.empty
  | validation i j => exact MeasurableSet.empty

theorem dirKL_dependsThrough_nodeFlag (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirKLNodeFlag prior P hJ s h score kn σ) := by
  intro z f f' hff
  cases σ with
  | node k i j =>
    have hg : f (.node k i j) = f' (.node k i j) := hff _ le_rfl
    have hx := dirKLNodeNominal_flat_congr hJ s h score z k i j (f := f) (f' := f') (fun u hu => hff u hu.le)
    have hest : ∀ g, dirKLNodeEst P hJ s h score z (dirApproxV3KLToSeeds f) k i j g =
        dirKLNodeEst P hJ s h score z (dirApproxV3KLToSeeds f') k i j g := fun g => by
      unfold dirKLNodeEst; rw [hx]
    simp only [dirKLNodeFlag, dirKLNodeSideSet, dirKLNodeConclSet, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, hg, hx,
      hest]
  | cache => simp [dirKLNodeFlag]
  | startCov => simp [dirKLNodeFlag]
  | eulerCov l => simp [dirKLNodeFlag]
  | auxCov k p => simp [dirKLNodeFlag]
  | validation i j => simp [dirKLNodeFlag]

/-- **Union bound over the node slots.** -/
theorem dirKL_union_nodeFlag_le (hG : DirKLNodeGuards P kn) (hscore : Measurable (Function.uncurry score))
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLNodeFlag prior P hJ s h score kn σ) ≤
      μ univ * ∑ σ : DirApproxV3KLSlot P, (match σ with
        | .node _ _ _ => ENNReal.ofReal kn.κp ^ (-kn.p)
        | _ => 0) := by
  have hmain := approxAsm_union_fail_le (G := DirApproxV3KLFiber P ι) (dirApproxV3KLLaw P ι) μ (dirKLZeroFlat P)
    (dirApproxV3KLReach P hJ s h score) (dirKLNodeFlag prior P hJ s h score kn)
    (fun σ => dirApproxV3KL_measurableSet_reach score hscore P hJ s h σ)
    (fun σ => dirKL_measurableSet_nodeFlag prior P hJ s h score kn hscore σ)
    (fun σ => dirApproxV3KL_dependsBefore_reach P hJ s h score σ)
    (fun σ => dirKL_dependsThrough_nodeFlag prior P hJ s h score kn σ)
    (fun σ => match σ with
        | .node _ _ _ => ENNReal.ofReal kn.κp ^ (-kn.p)
        | _ => 0) (by
      intro σ q _
      cases σ with
      | node kk i i' => exact dirKL_slice_node_flag prior P hJ s h score kn hG kk i i' q
      | cache => simp [dirKLNodeFlag, approxAsmSlice]
      | startCov => simp [dirKLNodeFlag, approxAsmSlice]
      | eulerCov l => simp [dirKLNodeFlag, approxAsmSlice]
      | auxCov k p => simp [dirKLNodeFlag, approxAsmSlice]
      | validation i j => simp [dirKLNodeFlag, approxAsmSlice])
  refine hmain.trans ?_
  have hmass : ∀ A : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι),
      (μ.prod (dirApproxV3KLSeedLaw P ι)) A ≤ μ univ := fun A => by
    refine (measure_mono (subset_univ A)).trans ?_
    have := Measure.prod_prod (μ := μ) (ν := dirApproxV3KLSeedLaw P ι) univ univ
    rw [Set.univ_prod_univ, measure_univ (μ := dirApproxV3KLSeedLaw P ι), mul_one] at this
    exact this.le
  calc _ ≤ ∑ σ : DirApproxV3KLSlot P, (match σ with
        | .node _ _ _ => ENNReal.ofReal kn.κp ^ (-kn.p)
        | _ => 0) * μ univ :=
        Finset.sum_le_sum fun σ _ => mul_le_mul' le_rfl (hmass _)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

end NodeUnion

end Program

end SqrtDiffusion.Algorithm.DirectApprox
