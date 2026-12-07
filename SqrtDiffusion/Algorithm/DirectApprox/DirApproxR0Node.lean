import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomAssemble
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomStage
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireNode

/-!
# Domination of the query law at the nodes of round 0 (the computed Euler curve)

Manuscript: `predictor_approximate_scores.tex`, proof of `lem:propagation`, paragraph "Starting point and Euler
initialization": the computed initial curve `Z^{[0]}_u = z + (e^{u-s} - 1) m̂^cache` differs from its exact-score
counterpart `Z^{[0],⋆}_u = z + (e^{u-s} - 1) m_s(z)` by `(e^{u-s} - 1)(m̂^cache - m_s(z))`, and `lem:euler-density` gives
domination along `Z^{[0],⋆}_u` for every `s ≤ u ≤ u₊`, not only at the look-ahead point.

`dirDom_node_*` (`DirApproxDomStage.lean`, `DirApproxDomAssemble.lean`) cover the nodes of the rounds `k + 1 ≥ 1`
(candidate values `canonicalCoarsePicard … (k+1) u`).  The nodes of round 0 lie on the Euler curve.  This file shows

* `canonicalCoarsePicard … 0 u = eulerMap prior s (u - s)` and
  `dirApproxCoarsePicard … 0 u = directEulerCurve s z m̂ u` (definitional);
* `dirApproxR0_eulerMap_domination`: for every `τ ∈ [0, 3h]`, `(μ.restrict S).map (eulerMap prior s τ) ≤ e • q_{s+τ}`,
  from the **starting certificates only** (`R0Start`: the exponential moment bound at `(s, z)` and `|C_s(z)|_F ≤ 12 L`);
  no certificate at the look-ahead point, no auxiliary point and no Jeffreys premise is used;
* `dirApproxR0_node_domination`: the same for the candidate values of round 0, `u ∈ [s, s + 3h]`;
* `dirApproxR0_node_displacement`: the computed Euler curve is within `(e^{u-s} - 1) ε ≤ 6 h ε` of the exact one on
  `[s, s + 3h]`, from the cache error alone;
* the query laws in the form consumed by `dirProp_firstScoreFailure_le`: `dirApproxR0_node_anchor_domination_of_computed`
  (computed anchor query at a node of round 0; the displacement hypothesis `(6hε)²/a ≤ c/L` is derived from the cache
  error) and `dirApproxR0_node_estimate_domination` (evaluation at `x^{est}`; the estimate-shift hypothesis and the trace
  budget are inputs, exactly as for `dirDom_node_estimate_domination_schedule`).

The hypotheses on the retained set `R` (`R ⊆ zOf ⁻¹' S`, `μ_H.map zOf ≤ μ ≤ q_s`, measurability) are those of `DirApproxDomDom.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.RhoJ SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.Execution

section Identification

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

/-- **Round 0 of the exact-score comparison is the Euler curve**: `Z^{[0],⋆}_u = eulerMap prior s (u - s)`. -/
theorem dirApproxR0_canonical_eq_eulerMap (u : ℝ) :
    canonicalCoarsePicard prior hJ s h 0 u = eulerMap prior s (u - s) := by
  funext z
  rfl

/-- **Round 0 of the computed construction is the computed Euler curve** (cache `m̂`). -/
theorem dirApproxR0_computed_eq_euler (z mhat : EuclideanSpace ℝ ι)
    (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : ℝ) :
    dirApproxCoarsePicard hJ s h z mhat F' 0 u = z + (Real.exp (u - s) - 1) • mhat := rfl

/-- The displacement of the computed Euler curve from the exact one: `(e^{u-s} - 1)(m̂ - m_s(z))`. -/
theorem dirApproxR0_computed_sub_exact (z mhat : EuclideanSpace ℝ ι)
    (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : ℝ) :
    dirApproxCoarsePicard hJ s h z mhat F' 0 u - canonicalCoarsePicard prior hJ s h 0 u z =
      (Real.exp (u - s) - 1) • (mhat - Channel.posteriorMean prior s z) := by
  change z + (Real.exp (u - s) - 1) • mhat - (z + (Real.exp (u - s) - 1) • Channel.posteriorMean prior s z) = _
  rw [smul_sub]
  abel

/-- **Displacement at the nodes of round 0** (and on all of `[s, s + 3h]`): from the cache error alone,
`‖Ẑ^{[0]}_u − Z^{[0],⋆}_u‖ ≤ (e^{u-s} − 1) ε ≤ 6 h ε`.  No Lipschitz bound and no certificate is used. -/
theorem dirApproxR0_node_displacement (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) {ε : ℝ} (hε : 0 ≤ ε)
    (z mhat : EuclideanSpace ℝ ι) (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ ε) (u : ℝ) (hu : u ∈ Icc s (s + 3 * h)) :
    ‖dirApproxCoarsePicard hJ s h z mhat F' 0 u - canonicalCoarsePicard prior hJ s h 0 u z‖ ≤ 6 * h * ε := by
  rw [dirApproxR0_computed_sub_exact prior hJ s h z mhat F' u, norm_smul, Real.norm_eq_abs]
  have h0 : 0 ≤ Real.exp (u - s) - 1 := by
    have := Real.one_le_exp (show 0 ≤ u - s by linarith [hu.1])
    linarith
  rw [abs_of_nonneg h0]
  have h1 : Real.exp (u - s) - 1 ≤ Real.exp (3 * h) - 1 := by
    have := Real.exp_le_exp.mpr (show u - s ≤ 3 * h by linarith [hu.2])
    linarith
  have hn := norm_dirDom_euler_shift_le prior s h ε z mhat hh h3 hε hcache
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
    have := Real.one_le_exp (show 0 ≤ 3 * h by linarith)
    linarith : 0 ≤ Real.exp (3 * h) - 1), norm_sub_rev] at hn
  calc (Real.exp (u - s) - 1) * ‖mhat - Channel.posteriorMean prior s z‖
      ≤ (Real.exp (3 * h) - 1) * ‖mhat - Channel.posteriorMean prior s z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ 6 * h * ε := hn

end Identification

section Domination

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The starting certificates**: the only certificates that the domination along the Euler curve uses
(exponential moment bound `(1/32, 16 d₁)` at the starting point and `|C_s(z)|_F ≤ 12 L`; the constants of
`RhoGood.exp_start`, `RhoGood.cov_start`). -/
def R0Start (s L d1 : ℝ) (z : EuclideanSpace ℝ ι) : Prop :=
  PosteriorExpMoment prior s z (1 / 32) (16 * d1) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12 * L

/-- A `RhoGood` record contains the starting certificates. -/
theorem rhoGood_toR0Start {cρ : ℝ} {J : ℕ} [RhoJOK J cρ] {hJ : 2 ≤ J} {s h Cstar eps L b d1 : ℝ}
    {z : EuclideanSpace ℝ ι} {m : ℕ} (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m) :
    R0Start prior s L d1 z :=
  ⟨hg.exp_start, hg.cov_start⟩

/-- A generic record at constants at least as good as the hard-wired ones contains the starting certificates. -/
theorem rhoGoodG_toR0Start {cρ : ℝ} {J : ℕ} [RhoJOK J cρ] {hJ : 2 ≤ J} {s h Cstar L b d1 : ℝ}
    {κ : RhoGoodConsts} {z : EuclideanSpace ℝ ι} {m : ℕ}
    (hg : RhoGoodG cρ prior hJ s h Cstar κ z m) (hle : κ.LE (RhoGoodConsts.hard L b d1)) :
    R0Start prior s L d1 z := by
  have h1 := hg.of_le hle
  exact ⟨h1.exp_start, by simpa [RhoGoodConsts.hard] using h1.cov_start⟩

variable {J : ℕ} (s h Cstar L b d1 : ℝ)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2)
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
variable (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
variable (hS0 : ∀ x ∈ S, R0Start prior s L d1 x)
variable (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ ≤ Channel.outputLaw prior s)

include hprior p h3 hS hS0 hμ in
/-- **Domination along the exact-score Euler curve** (`lem:euler-density`, used for `s ≤ u ≤ u₊`): for every
`τ ∈ [0, 3h]`, the image of the restricted measure of starting points under the exact Euler map is at most
`e q_{s+τ}`.  Only the starting certificates `R0Start` enter. -/
theorem dirApproxR0_eulerMap_domination (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (3 * h)) :
    (μ.restrict S).map (eulerMap prior s τ) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (s + τ) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hb := Oracle.eulerMap_pushforward_le prior hp s τ hτ.1 hS hμ
    (B := RhoJ.eulerLookaheadBudget h d1 L) ?_
  · refine hb.trans ?_
    refine Measure.le_iff.2 fun B hB => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (RhoJ.eulerLookaheadBudget_le_one h Cstar L b d1 p h3))) _
  · intro x hx
    obtain ⟨hexp, hcov⟩ := hS0 x hx
    have htr := posteriorTrace_le_of_nominalMoment prior hexp
    have hf : frobeniusSq (channelCovMat prior s x) ≤ 9 * (12 * L) ^ 2 := by
      have h0 : 0 ≤ frobeniusSq (channelCovMat prior s x) := by unfold frobeniusSq; positivity
      have h1 := Real.sq_sqrt h0
      have h2 := Real.sqrt_nonneg (frobeniusSq (channelCovMat prior s x))
      have h3' : Real.sqrt (frobeniusSq (channelCovMat prior s x)) ≤ 12 * L := hcov
      nlinarith
    -- monotonicity in τ: `(e^τ - 1)² ≤ (e^{3h} - 1)²`
    have hh : 0 ≤ h := p.step_pos.le
    have hτ0 : 0 ≤ Real.exp τ - 1 := by
      have := Real.one_le_exp hτ.1
      linarith
    have hτ1 : Real.exp τ - 1 ≤ Real.exp (3 * h) - 1 := by
      have := Real.exp_le_exp.mpr hτ.2
      linarith
    have hsq : (Real.exp τ - 1) ^ 2 ≤ (Real.exp (3 * h) - 1) ^ 2 := pow_le_pow_left₀ hτ0 hτ1 2
    have hq : 0 ≤ Matrix.trace (channelCovMat prior s x) + frobeniusSq (channelCovMat prior s x) := by
      have h0 : 0 ≤ frobeniusSq (channelCovMat prior s x) := by unfold frobeniusSq; positivity
      have ht0 : 0 ≤ Matrix.trace (channelCovMat prior s x) := by
        have := (channelCovMat_posSemidef prior s x).trace_nonneg
        exact this
      linarith
    unfold RhoJ.eulerLookaheadBudget
    calc (Real.exp τ - 1) ^ 2 / 2 * (Matrix.trace (channelCovMat prior s x) +
          frobeniusSq (channelCovMat prior s x))
        ≤ (Real.exp (3 * h) - 1) ^ 2 / 2 * (Matrix.trace (channelCovMat prior s x) +
          frobeniusSq (channelCovMat prior s x)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by norm_num)) hq
      _ ≤ (Real.exp (3 * h) - 1) ^ 2 / 2 * (32 * (16 * d1) + 9 * (12 * L) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add htr hf) (by positivity)

include hprior p h3 hS hS0 hμ in
/-- **Domination at the nodes of round 0**: the candidate values `Z^{[0],⋆}_u = eulerMap prior s (u - s)`,
`u ∈ [s, s + 3h]` (in particular every node `u ∈ [s, s + h]`). -/
theorem dirApproxR0_node_domination {J' : ℕ} (hJ : 2 ≤ J') (u : ℝ) (hu : u ∈ Icc s (s + 3 * h)) :
    (μ.restrict S).map (canonicalCoarsePicard prior hJ s h 0 u) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior u := by
  have := dirApproxR0_eulerMap_domination prior s h Cstar L b d1 p h3 hprior S hS hS0 μ hμ (u - s)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rwa [add_sub_cancel, ← dirApproxR0_canonical_eq_eulerMap prior hJ s h u] at this

end Domination

section Schedule

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {c : Constants} {data : ProblemData}
variable (D : SchedBridgeData c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
variable (s h : ℝ)
variable (hD : D.Admissible) (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32 ≤ Cstar)
variable (hlo : D.hF ≤ h) (hhi : h ≤ D.hC)
variable (S : Set (EuclideanSpace ℝ (Fin data.d))) (hS : MeasurableSet S)
variable (hS0 : ∀ x ∈ S, R0Start prior s (D.tolerance h) D.common.d1 x)
variable (μ : Measure (EuclideanSpace ℝ (Fin data.d))) (hμ : μ ≤ Channel.outputLaw prior s)

include hprior hD hcal hC hlo hhi hS hS0 hμ in
/-- **Round-0 node domination under the schedule `eq:schedule`** (admissible `SchedBridgeData`, `h_F ≤ h ≤ h_c`):
the scalar guards come from `schedBridge_coarse_source_guards`; the constant is the absolute `e`.  The hypotheses are
the starting certificates only. -/
theorem dirApproxR0_node_domination_schedule (u : ℝ) (hu : u ∈ Icc s (s + 3 * h)) :
    (μ.restrict S).map (canonicalCoarsePicard prior D.common.two_le_J s h 0 u) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior u := by
  obtain ⟨hp, h3, -, -⟩ := schedBridge_coarse_source_guards D Cstar h hD hcal hC hlo hhi
  exact dirApproxR0_node_domination prior s h Cstar (D.tolerance h) D.common.L2 D.common.d1 hp h3 hprior S hS hS0
    μ hμ D.common.two_le_J u hu

end Schedule

section Program

universe u'
variable {ι : Type u'} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)

/-- **The nominal point of a round-0 node slot of the program is the computed Euler curve** at the node time, with the
cache `m̂ = dirApproxVCache` (the first positive probe of the starting test): `dirApproxVStoredBefore … 0 = none`. -/
theorem dirApproxR0_wireNodeNominal_zero (i j : Fin P.J) :
    dirWireNodeNominal P hJ s h score z sd 0 i j =
      z + (Real.exp (coarseNode hJ s h i j - s) - 1) • dirApproxVCache P s score z sd := by
  simp [dirWireNodeNominal, dirApproxNodePoint, dirApproxVStoredBefore, dirApproxCoarseStoredRecurrence,
    coarseStoredEval, Predictor.directEulerCurve]

/-- Every node time lies in `[s, s + h] ⊆ [s, s + 3h]`. -/
theorem dirApproxR0_coarseNode_mem {hpos : 0 < h} (i j : Fin P.J) :
    coarseNode hJ s h i j ∈ Icc s (s + 3 * h) := by
  have : coarseNode hJ s h i j ∈ Icc s (s + h) := Predictor.directCoarseNode_mem hJ s hpos (i, j)
  exact ⟨this.1, by linarith [this.2]⟩

end Program

/-! ### The query laws at the nodes of round 0 -/

section Query

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar L b d1 : ℝ)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2)
variable (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
variable (hS0 : ∀ x ∈ S, R0Start prior s L d1 x)
variable (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ ≤ Channel.outputLaw prior s)
variable {H : Type*} [MeasurableSpace H] (μH : Measure H) [IsFiniteMeasure μH]
variable (zOf : H → EuclideanSpace ℝ ι) (hz : Measurable zOf) (hμH : μH.map zOf ≤ μ)
variable {R : Set H} (hRm : MeasurableSet R) (hR : R ⊆ zOf ⁻¹' S)
variable (a Lq cc : ℝ) (ha : 0 < a) (hL : 0 < Lq) (hcc : 0 < cc)

include hprior p h3 hS hS0 hμ hμH hz hRm hR ha hL hcc in
/-- **Anchor evaluation at a node of round 0** (nominal point: the exact Euler curve `Z^{[0],⋆}_u`), for a general
displacement `Δ` of the computed nominal point. -/
theorem dirApproxR0_node_anchor_domination (u : ℝ) (hu : u ∈ Icc s (s + 3 * h))
    (Δ : H → EuclideanSpace ℝ ι) (hΔ : Measurable Δ)
    (hsmall : ∀ x ∈ R, ‖Δ x‖ ^ 2 / a ≤ cc / Lq) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ ι)))
        (Oracle.anchorQueryRetention a Δ ∩ R ×ˢ univ)
        (Oracle.displacedAnchorQuery a (canonicalCoarsePicard prior hJ s h 0 u ∘ zOf) Δ) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (1 + cc / (2 * Lq))) •
        Channel.outputLaw prior (u - Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  exact dirDom_anchor_domination μH prior u a Lq cc (Real.exp 1) ha hL hcc (Real.exp_pos _).le zOf hz μ hμH
    hS hRm hR (measurable_canonicalCoarsePicard prior hJ s h hp 0 u)
    (dirApproxR0_node_domination prior s h Cstar L b d1 p h3 hprior S hS hS0 μ hμ hJ u hu) Δ hΔ hsmall

include hprior p h3 hS hS0 hμ hμH hz hRm hR ha hL hcc in
/-- **Computed anchor query at a node of round 0** (the analogue of `dirDom_node_anchor_domination_of_computed`).
On the retained histories the computed nominal point is the computed Euler curve `z + (e^{u-s} - 1) m̂`, within
`(e^{u-s} - 1) ε ≤ 6 h ε` of the exact one (`dirApproxR0_node_displacement`); the displacement hypothesis
`(6 h ε)²/a ≤ c/L` of the Gaussian-query lemma is the only margin.  No Lipschitz bound, no tested posterior and no
exact-score certificate other than `R0Start` is used. -/
theorem dirApproxR0_node_anchor_domination_of_computed (u : ℝ) (hu : u ∈ Icc s (s + 3 * h))
    (mhat : H → EuclideanSpace ℝ ι) (F' : H → ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (xhat : H → EuclideanSpace ℝ ι) (hxhat : Measurable xhat) {ε : ℝ} (hε : 0 ≤ ε)
    (hcache : ∀ x ∈ R, ‖mhat x - Channel.posteriorMean prior s (zOf x)‖ ≤ ε)
    (hxhat_eq : ∀ x ∈ R, xhat x = dirApproxCoarsePicard hJ s h (zOf x) (mhat x) (F' x) 0 u)
    (hrs : (6 * h * ε) ^ 2 / a ≤ cc / Lq) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ ι)))
        (Oracle.anchorQueryRetention a
          (fun x => xhat x - canonicalCoarsePicard prior hJ s h 0 u (zOf x)) ∩ R ×ˢ univ)
        (fun q => Oracle.anchorQuery a (xhat q.1) q.2) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (1 + cc / (2 * Lq))) •
        Channel.outputLaw prior (u - Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hh : 0 ≤ h := p.step_pos.le
  have hT : Measurable (canonicalCoarsePicard prior hJ s h 0 u) :=
    measurable_canonicalCoarsePicard prior hJ s h hp 0 u
  have hΔ : Measurable (fun x => xhat x - canonicalCoarsePicard prior hJ s h 0 u (zOf x)) :=
    hxhat.sub (hT.comp hz)
  have hsmall : ∀ x ∈ R, ‖xhat x - canonicalCoarsePicard prior hJ s h 0 u (zOf x)‖ ^ 2 / a ≤ cc / Lq := by
    intro x hx
    have hd := dirApproxR0_node_displacement prior hJ s h hh h3 hε (zOf x) (mhat x) (F' x) (hcache x hx) u hu
    rw [hxhat_eq x hx]
    exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2) ha.le) hrs
  have key := dirApproxR0_node_anchor_domination prior hprior hJ s h Cstar L b d1 p h3 S hS hS0 μ hμ μH zOf hz
    hμH hRm hR a Lq cc ha hL hcc u hu _ hΔ hsmall
  have hq : Oracle.displacedAnchorQuery a (canonicalCoarsePicard prior hJ s h 0 u ∘ zOf)
      (fun x => xhat x - canonicalCoarsePicard prior hJ s h 0 u (zOf x)) =
      fun q => Oracle.anchorQuery a (xhat q.1) q.2 := by
    funext q
    simp [Oracle.displacedAnchorQuery]
  rw [hq] at key
  exact key

variable (traceBudget : ℝ) (hT0 : 0 ≤ traceBudget)

include hprior p h3 hS hS0 hμ hμH hz hRm hR ha hL hcc hT0 in
/-- **Evaluation at `x^{est}` for a node of round 0** (the analogue of `dirDom_node_estimate_domination_schedule`
at the exact Euler curve).  As there, the shift of the estimate query point (`estimateHistoryShift`: it involves
the anchor error `β − m_u(x̄)`) and the trace budget `a tr C_u(Z^{[0],⋆}_u)` are inputs. -/
theorem dirApproxR0_node_estimate_domination (u : ℝ) (hu : u ∈ Icc s (s + 3 * h))
    (Δ β : H → EuclideanSpace ℝ ι) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hsmall : ∀ x ∈ R, ‖Oracle.estimateHistoryShift prior u a
      (canonicalCoarsePicard prior hJ s h 0 u ∘ zOf) Δ β x‖ ^ 2 ≤ cc / Lq)
    (htrace : ∀ x ∈ R, a * Matrix.trace (channelCovarianceMatrix prior u
      (canonicalCoarsePicard prior hJ s h 0 u (zOf x))) ≤ traceBudget) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ ι)))
        (Oracle.estimateQueryRetention prior u a
          (canonicalCoarsePicard prior hJ s h 0 u ∘ zOf) Δ β ∩ R ×ˢ univ)
        (Oracle.displacedEstimateQuery a
          (canonicalCoarsePicard prior hJ s h 0 u ∘ zOf) Δ β) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (1 + cc / (2 * Lq) + traceBudget / 2)) •
        Channel.outputLaw prior (u + Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  exact dirDom_estimate_domination μH prior u a Lq cc (Real.exp 1) traceBudget ha hL hcc (Real.exp_pos _).le hT0
    zOf hz μ hμH hS hRm hR (measurable_canonicalCoarsePicard prior hJ s h hp 0 u)
    (dirApproxR0_node_domination prior s h Cstar L b d1 p h3 hprior S hS hS0 μ hμ hJ u hu) Δ β hΔ hβ hsmall htrace

end Query

/-! ### The trace budget at the round-0 nodes -/

section Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (cρ : ℝ) [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι) (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar) (heps : 0 < eps) (hepsL : eps ≤ L)

include hg p h3 hC heps hepsL in
/-- **The trace `tr C_t(Z^{[0],⋆}_t)` along the exact Euler curve on the coarse panels** (hence at the round-0 nodes), from the
real-time exponential moment of the prior-hull family (`coarseTrajectory_prefix_real_moment` at `n = 0`) and
`posteriorTrace_le_of_expMoment` (`tr C ≤ D/θ`, `θ = 1/1920`).  It supplies the input `htrace` of
`dirApproxR0_node_estimate_domination` (with `traceBudget = a · 1920 D`), under `RhoGood` for `m ≥ 0` rows. -/
theorem dirApproxR0_node_trace_le (hm : m ≤ J) (q : Fin J) {t : ℝ} (ht : t ∈ Predictor.directCoarsePanel J s h q) :
    Matrix.trace (channelCovarianceMatrix prior t (canonicalCoarsePicard prior hJ s h 0 t z)) ≤
      1920 * (3 * (coarseTrajectoryDbar J b d1 h L Cstar + Real.log 4) +
        (4 / 3 * coarseContractionFirstBound (J := J) h b L) ^ 2) := by
  have hmom := coarseTrajectory_prefix_real_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm 0
    (Nat.zero_le _) q ht
  have htr := (posteriorTrace_le_of_expMoment prior (by norm_num : (0 : ℝ) < 1 / 1920) hmom).2
  have e : Matrix.trace (channelCovarianceMatrix prior t (canonicalCoarsePicard prior hJ s h 0 t z)) =
      Channel.operatorTrace (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h 0 t z)) :=
    Posterior.trace_channelCovMat prior t _
  rw [e]
  refine htr.trans (le_of_eq ?_)
  field_simp

end Trace

end SqrtDiffusion.Algorithm.DirectApprox
