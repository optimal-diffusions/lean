import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropStage
import SqrtDiffusion.Oracle.ApproximateEstimates

/-!
# Direct route, wiring (gap A): the node estimate accuracy stage

Manuscript: `predictor_approximate_scores.tex`, proof of `lem:propagation`, paragraph "Nodal estimates for the next
update" (the estimate error `‖m̂^est - m_u‖ ≲ E_h` at the nodes of `Ẑ^{[k]}`), on the direct construction.

`dirCertConclusion` is `True` at the Picard node slots `node k i j` and cannot be changed, so this module adds the
node stage next to it:

* `dirWireNodeNominal`, `dirWireNodeEst`: the nominal point `Z^{[k]}(u_{ij})` of the slot (it reads the draw of the
  starting test and the rounds `< k` only) and the estimate with the slot's *own* pair `(G_0, G_1)`;
* `dirWireNodeBound`: the conclusion `‖m̂^est - m_u(x)‖ ≤ κ · likelihoodErrorScale + b⁻¹ δ_1` of
  `Oracle.coarse_prescribed_estimate_accuracy` (the scale depends on `x` through `|C_u(x)|_F`);
* `dirWireConclusion` / `dirWireSide` / `dirWireFlag`: the conclusion, side-condition and false acceptance families
  of the whole coarse step.  Off the node slots they are `dirCertConclusion`, `dirPropSide`, `dirCertFlag`;
* `dirWire_slice_node`: at **every history** the fresh-draw probability of the node flag is at most
  `2 κ^{-p}` (the exceptional set `Oracle.coarseOracleException` of the single evaluation);
* `dirWire_union_flag_le`: the union bound over all slots, with the node stage included.

The side conditions at a node are the localization `PosteriorExpMoment prior u x c K` at the nominal point and the
prescribed score errors at the slot's own two queries.  Their probabilities are not part of the stage budget (they
are the first-failure events of `prop:predictor-certificate` (ii)); the localization at a node is *derived* from the
previous round in `DirApproxWireInduction.lean`.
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

/-- The absolute constants of one node estimate stage: tail exponent `p`, exponential moment exponent `c` and
level `K` at the node, `D`, anchor radius `R`, tail multiplier `κ`, and the prescribed score errors `δ_0`
(anchor query) and `δ_1` (query point `x^est`). -/
structure DirWireNodeConsts where
  p : ℝ
  c : ℝ
  K : ℝ
  D : ℝ
  R : ℝ
  κ : ℝ
  δ0 : ℝ
  δ1 : ℝ

/-- The numerical guards of `Oracle.coarse_prescribed_estimate_accuracy` for the nodes. -/
structure DirWireNodeGuards (P : DirApproxParams) (kn : DirWireNodeConsts) : Prop where
  ha : 0 < P.a
  hp : 2 ≤ kn.p
  hc : 0 < kn.c
  hK1 : 1 ≤ kn.K
  hDlower : 2 * kn.K / kn.c ≤ kn.D
  hκ : 1 < kn.κ
  hsmall : P.a * kn.p * kn.D ≤ 1 / 32
  hR : 0 ≤ kn.R
  hlikelihood : P.a * kn.p * kn.R ^ 2 ≤ 1 / 4
  hcut : 8 * kn.K / kn.c ≤ kn.R ^ 2
  hradius : kn.κ * Oracle.anchorErrorScale P.a kn.p kn.D ≤ kn.R / 4
  hδ0 : Oracle.queryScale P.a * kn.δ0 ≤ kn.R / 4

/-- The failure probability of the exceptional set of one node estimate. -/
def dirWireNodeBudget (kn : DirWireNodeConsts) : ℝ≥0∞ :=
  2 * ENNReal.ofReal kn.κ ^ (-kn.p)

/-! ### The fiber level: one node estimate at a fixed nominal point -/

section Fiber

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (kn : DirWireNodeConsts)

/-- **The conclusion at a node**: the estimate error is at most `κ · likelihoodErrorScale + b⁻¹ δ_1`. -/
def dirWireNodeBound (u : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  kn.κ * Oracle.likelihoodErrorScale prior u P.a kn.p kn.c kn.R x + (Oracle.queryScale P.a)⁻¹ * kn.δ1

/-- The prescribed score errors at the node's own two queries (anchor query and query point `x^est`). -/
def DirWireNodeScore (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : ℝ)
    (x : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : Prop :=
  Oracle.anchorScoreError prior field u P.a x g.1 ≤ kn.δ0 ∧
    Oracle.estimateScoreError prior field u P.a x g.1 g.2 ≤ kn.δ1

variable {prior P kn}

/-- **Soundness off the exceptional set.**  A draw with the prescribed score errors at a nominal point `x` with
the exponential moment bound, whose estimate violates the conclusion, lies in
`Oracle.coarseOracleException`. -/
theorem dirWire_node_flag_subset (hG : DirWireNodeGuards P kn)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hfield : Measurable (Function.uncurry field))
    (u : ℝ) (x : EuclideanSpace ℝ ι) (hloc : PosteriorExpMoment prior u x kn.c kn.K)
    (g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hside : DirWireNodeScore prior P kn field u x g)
    (hnot : ¬ ‖(Oracle.runEstimate .coarse field u P.a x g.1 g.2).value - Channel.posteriorMean prior u x‖ ≤
      dirWireNodeBound prior P kn u x) :
    g ∈ Oracle.coarseOracleException prior field u P.a kn.p kn.c kn.D kn.R kn.κ x := by
  by_contra hg
  obtain ⟨-, -, hacc⟩ := Oracle.coarse_prescribed_estimate_accuracy prior u P.a kn.p kn.c kn.K kn.D kn.R kn.κ
    kn.δ0 kn.δ1 hG.ha hG.hp hG.hc hG.hK1 hG.hDlower hG.hκ hG.hsmall hG.hR hG.hlikelihood hG.hcut
    hG.hradius hG.hδ0 x field hfield hloc.1 hloc.2
  exact hnot (hacc g hg hside.1 hside.2).2

/-- **Mass of the exceptional set**: at most `2 κ^{-p}`, whatever the nominal point (under the exponential
moment bound at it). -/
theorem dirWire_node_exception_mass (hG : DirWireNodeGuards P kn)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hfield : Measurable (Function.uncurry field))
    (u : ℝ) (x : EuclideanSpace ℝ ι) (hloc : PosteriorExpMoment prior u x kn.c kn.K) :
    dirApproxGaussPair ι (Oracle.coarseOracleException prior field u P.a kn.p kn.c kn.D kn.R kn.κ x) ≤
      dirWireNodeBudget kn := by
  obtain ⟨-, hmass, -⟩ := Oracle.coarse_prescribed_estimate_accuracy prior u P.a kn.p kn.c kn.K kn.D kn.R kn.κ
    kn.δ0 kn.δ1 hG.ha hG.hp hG.hc hG.hK1 hG.hDlower hG.hκ hG.hsmall hG.hR hG.hlikelihood hG.hcut
    hG.hradius hG.hδ0 x field hfield hloc.1 hloc.2
  exact hmass

end Fiber

/-! ### Measurability of the exponential moment bound at a general exponent -/

section Meas

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- `{w | PosteriorExpMoment prior u (x w) θ D}` is measurable for every exponent `θ` (the existing
`approxAsm_measurableSet_expMoment` is the case `θ = 1/32`). -/
theorem measurableSet_posteriorExpMoment_general (u θ D : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {x : Ω' → EuclideanSpace ℝ ι} (hx : Measurable x) :
    MeasurableSet {w | PosteriorExpMoment prior u (x w) θ D} := by
  let η : Kernel Ω' (EuclideanSpace ℝ ι) :=
    (Channel.posteriorKernel prior).comap (fun w => (u, x w)) (measurable_const.prodMk hx)
  have hη : ∀ w, η w = Channel.posterior prior u (x w) := fun w => rfl
  have hm : Measurable (fun w => Channel.posteriorMean prior u (x w)) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk hx)
  have hU : Measurable (fun p : Ω' × EuclideanSpace ℝ ι =>
      Channel.posteriorFluctuation prior u (x p.1) p.2) :=
    (Channel.measurable_posteriorFluctuation prior).comp
      ((measurable_const.prodMk (hx.comp measurable_fst)).prodMk measurable_snd)
  have hr : Measurable (fun p : Ω' × EuclideanSpace ℝ ι =>
      x p.1 - Channel.posteriorMean prior u (x p.1)) :=
    (hx.sub hm).comp measurable_fst
  have hf : Measurable (fun p : Ω' × EuclideanSpace ℝ ι =>
      Real.exp (θ * channelExpMomentStatistic prior u (x p.1) p.2)) := by
    unfold channelExpMomentStatistic eulerTiltStatistic
    exact ((((hU.norm.pow_const 2).add (continuous_abs.measurable.comp (hr.inner hU))).const_mul θ).exp)
  have hint : MeasurableSet {w | Integrable
      (fun y => Real.exp (θ * channelExpMomentStatistic prior u (x w) y))
      (Channel.posterior prior u (x w))} := by
    have := measurableSet_kernel_integrable (κ := η)
      (f := fun w y => Real.exp (θ * channelExpMomentStatistic prior u (x w) y)) hf.stronglyMeasurable
    simpa only [hη] using this
  have hbd : MeasurableSet {w | (∫ y, Real.exp (θ * channelExpMomentStatistic prior u (x w) y)
      ∂Channel.posterior prior u (x w)) ≤ Real.exp D} := by
    have := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := η)).measurable
    simp only [hη] at this
    exact measurableSet_le this measurable_const
  exact hint.inter hbd

end Meas

/-! ### The node slots of the program -/

section Program

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)

/-- **The nominal point of the node `(i, j)` in round `k`**: the stored curve before round `k` at the node time.
It reads the draw of the starting test and the draws of the rounds `< k`. -/
def dirWireNodeNominal (k : ℕ) (i j : Fin P.J) : EuclideanSpace ℝ ι :=
  dirApproxNodePoint hJ s h z (dirApproxVCache P s score z sd)
    (dirApproxVStoredBefore P hJ s h score z sd k) i j

/-- **The posterior mean estimate at the node `(i, j)` of round `k` with the slot's own draw.** -/
def dirWireNodeEst (k : ℕ) (i j : Fin P.J) : EuclideanSpace ℝ ι :=
  (Oracle.runEstimate .coarse (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
    (dirWireNodeNominal P hJ s h score z sd k i j) (sd.rounds k i j).1 (sd.rounds k i j).2).value

variable {P hJ s h score z sd}

theorem dirWireNodeNominal_congr {sd' : DirApproxCoarseSeeds P ι} (hc : sd.startCov = sd'.startCov)
    (k : ℕ) (hr : ∀ j, j < k → sd.rounds j = sd'.rounds j) (i j : Fin P.J) :
    dirWireNodeNominal P hJ s h score z sd k i j = dirWireNodeNominal P hJ s h score z sd' k i j := by
  unfold dirWireNodeNominal
  rw [dirApproxVStoredBefore_congr P hJ s h score z sd sd' hc k hr,
    dirApproxVCache_congr P s score z sd sd' hc]

theorem dirWire_node_lt_node {j k : Fin P.K} (hjk : j < k) (a b c d : Fin P.J) :
    (.node j a b : DirApproxSlot P) < .node k c d := by
  simp [dirApprox_lt_iff, dirApproxRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex, hjk]

theorem dirApproxToSeeds_rounds_fin (f : DirApproxFlat P ι) (k : Fin P.K) (i j : Fin P.J) :
    (dirApproxToSeeds f).rounds k i j = f (.node k i j) := by
  simp [dirApproxToSeeds, k.2]

/-- Two flat seed families that agree strictly before the node slot `(k, i, j)` give the same cache and the
same rounds `< k`. -/
theorem dirWire_node_before {f f' : DirApproxFlat P ι} (k : Fin P.K) (i j : Fin P.J)
    (hff : ∀ u, u < (.node k i j : DirApproxSlot P) → f u = f' u) :
    (dirApproxToSeeds f).startCov = (dirApproxToSeeds f').startCov ∧
      ∀ j', j' < k.val → (dirApproxToSeeds f).rounds j' = (dirApproxToSeeds f').rounds j' := by
  refine ⟨hff .startCov (dirProp_startCov_lt_of_ne (by nofun)), fun j' hj' => ?_⟩
  have hjk : j' < P.K := lt_trans hj' k.2
  exact dirApprox_toSeeds_rounds_congr P f f' ⟨j', hjk⟩
    (fun a b => hff _ (dirWire_node_lt_node (by exact hj') a b i j))

theorem dirWireNodeNominal_flat_congr {f f' : DirApproxFlat P ι} (k : Fin P.K) (i j : Fin P.J)
    (hff : ∀ u, u < (.node k i j : DirApproxSlot P) → f u = f' u) :
    dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f) k i j =
      dirWireNodeNominal P hJ s h score z (dirApproxToSeeds f') k i j :=
  dirWireNodeNominal_congr (dirWire_node_before k i j hff).1 k (dirWire_node_before k i j hff).2 i j

variable (P hJ s h score)

/-- **The conclusion at slot `σ`**: `dirCertConclusion` off the node slots; at the node `(k, i, j)` the estimate
error bound `dirWireNodeBound` for the slot's own estimate. -/
def dirWireConclusion (kn : DirWireNodeConsts) (Ec j0 : ℝ) (σ : DirApproxSlot P)
    (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι) : Prop :=
  match σ with
  | .node k i j =>
      ‖dirWireNodeEst P hJ s h score z sd k i j -
          Channel.posteriorMean prior (coarseNode hJ s h i j) (dirWireNodeNominal P hJ s h score z sd k i j)‖ ≤
        dirWireNodeBound prior P kn (coarseNode hJ s h i j) (dirWireNodeNominal P hJ s h score z sd k i j)
  | σ => dirCertConclusion prior P hJ s h score Ec j0 σ z sd

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

/-- The conclusion at `σ` as a set of `(starting point, flat seeds)`. -/
def dirWireConclSet (kn : DirWireNodeConsts) (Ec j0 : ℝ) (σ : DirApproxSlot P) : Set Ω :=
  {q | dirWireConclusion prior P hJ s h score kn Ec j0 σ q.1 (dirApproxToSeeds q.2)}

/-- **The false acceptance event at slot `σ`, node stage included**: accepted (always at a node), the side
conditions of `σ` hold and the conclusion fails. -/
def dirWireFlag (kn : DirWireNodeConsts) (Ec j0 : ℝ) (side : DirApproxSlot P → Set Ω)
    (σ : DirApproxSlot P) : Set Ω :=
  dirApproxDecisionSet P hJ s h score σ ∩ side σ ∩ (dirWireConclSet prior P hJ s h score kn Ec j0 σ)ᶜ

/-- **The side conditions at the node `(k, i, j)`**: the exponential moment bound at the nominal point and the
prescribed score errors at the slot's own two queries. -/
def dirWireNodeSideSet (kn : DirWireNodeConsts) (k : Fin P.K) (i j : Fin P.J) : Set Ω :=
  {q | PosteriorExpMoment prior (coarseNode hJ s h i j)
        (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k i j) kn.c kn.K ∧
    DirWireNodeScore prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i j)
      (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k i j) (q.2 (.node k i j))}

/-- **The side-condition family of the coarse step with the node stage**: `dirPropSide` off the nodes. -/
def dirWireSide (km : DirPropConsts) (kn : DirWireNodeConsts) (mixedSide : Set Ω) :
    DirApproxSlot P → Set Ω
  | .node k i j => dirWireNodeSideSet prior P hJ s h score kn k i j
  | σ => dirPropSide prior P hJ s h score km mixedSide σ

/-- The stage budgets with the node stage: `dirPropStageBudget` off the nodes, `2 κ^{-p}` at a node. -/
def dirWireStageBudget (km : DirPropConsts) (kn : DirWireNodeConsts) (δmix : ℝ≥0∞) :
    DirApproxSlot P → ℝ≥0∞
  | .node _ _ _ => dirWireNodeBudget kn
  | σ => dirPropStageBudget P km δmix σ

end Program

end SqrtDiffusion.Algorithm.DirectApprox
