import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLastCoarseSmall
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsCert
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireMain
import SqrtDiffusion.Algorithm.ForestChildren
import SqrtDiffusion.Algorithm.AdaptiveController

/-!
# `lem:last-coarse-acceptance` for the approximate-score coarse step

`docs/implementation/T5-v3-lastcoarse.md`.  Manuscript: `predictor_approximate_scores.tex`, `lem:last-coarse-acceptance`; its role in `global_accuracy.tex` (first exception).

* `lastCoarse_exactComparison_small`: the exact-score comparison hypotheses of `prop:predictor-certificate` (iii) (`dirKLPred_completeness_nodes`), at the scale `θ c = κ/8000`,
  from the starting moment event `PosteriorExpMoment prior s z (1/32) (16 d₁)` alone: starting covariance, second moments at the Euler look-ahead point and at every exact auxiliary
  point (`dirKLExactAux`, `ρ_J`), forward KL to the Euler look-ahead posterior.
* `lastCoarse_hexact_nodes`: the exact-score residual of the final candidate at the validation nodes is at most `ε_h/(2 C_est log J_val)` (the wide chain `ρ_*`,
  `lastCoarse_hexact_wide`, and the schedule margin `panel_residual_margin`).
* `lastCoarse_acceptance_approx_of_le`, `lastCoarse_acceptance_approx`: every history outside the first exception (`dirKLPredFirstException`) is accepted by the coarse step
  (no exact-score comparison hypothesis), for `h_f ≤ h ≤ min{h_c, 2 h_f}` (resp. `h_f < h`).
* `lastCoarse_no_fine_children`: the form for the adaptive controller (`ShiftedGrid.ControllerStep`): at a coarse address of the last dyadic depth the step size lies in `(h_f, 2 h_f]`,
  its two children (those created by a `fail` transition) are fine, and the coarse step accepts outside the first exception.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

section Cert

variable (S : DirApproxSchedData)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- **The exact-score comparison hypotheses of `prop:predictor-certificate` (iii) from the starting moment event alone** (last coarse scale `h_f ≤ h ≤ min{h_c, 2 h_f}`,
`c_m = 1/32`, `C_m = 16`): starting covariance `≤ θ c L_h`, second moments `|A_{u,x}|_F ≤ θ c L_h` at the Euler look-ahead point and at every exact auxiliary point `dirKLExactAux`
(`ρ_J = 1 + c_ρ/J`), forward KL to the Euler look-ahead posterior `≤ θ c/𝔏₂`, with `θ c = κ/8000`. -/
theorem lastCoarse_exactComparison_small (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF) (z : EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ S.X.κ * S.tol h / 8000 ∧
    Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000 ∧
    Tests.approxKLForward prior s h z (Channel.posteriorMean prior s z) ≤ S.X.κ / (8000 * S.L2) ∧
    (∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
        (dirKLExactAux S prior s h z kk pp) ≤ S.X.κ * S.tol h / 8000) := by
  have hL2 := S.L2_pos
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hd1 : 1 ≤ S.d1 := LastCoarse.hd1_one S
  have hc : (0 : ℝ) < 1 / 32 := by norm_num
  have hC16 : (1 : ℝ) ≤ 16 := by norm_num
  have hLoc : LocalMoments prior s z (1 / 32) 16 S.d1 := hstart
  have hτ := LastCoarse.tau_margin S hcm hCm hlo h2
  have hδm := LastCoarse.delta_margin S hcm hCm hlo hhi h2
  have hsmall := LastCoarse.small_num_margin S hcm hCm hlo hhi h2
  have hEulerEq : channelEulerPoint prior s (3 * h) z 0 =
      Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)) := by
    unfold channelEulerPoint Tests.cachedEulerPoint
    rw [add_zero]
  have hEulerEq' : channelEulerPoint prior s (3 * h) z 0 = coarseTrajectoryEuler prior s h z := by
    rw [channelEulerPoint_zero_eq_eulerMap, coarseTrajectoryEuler_eq_eulerMap]
  have hδ0 := (S.scale hlo hhi).delta_nonneg
  have hsq0 : 0 ≤ (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) +
      fineLocalMeanSpaceConstant (1 / 32) 16 *
        coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * S.d1) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- starting covariance
    have hτ0 : |(0 : ℝ)| ≤ fineLocalRadius (1 / 32) 16 / S.d1 := by
      rw [abs_zero]; exact div_nonneg (fineLocalRadius_pos hc hC16).le (by linarith)
    have := (fineLocal_real_bounds prior s 0 z 0 hc hC16 hd1 hLoc hτ0
      (by rw [norm_zero]; exact div_nonneg (fineLocalRadius_pos hc hC16).le (Real.sqrt_nonneg _))).2
    have hz : channelEulerPoint prior s 0 z 0 = z := by simp [channelEulerPoint]
    rw [hz, add_zero] at this
    linarith
  · -- Euler look-ahead point
    rw [← hEulerEq]
    have := approxMomTarget_exactCache_le_local prior s h z 0 hc hC16 hd1 hh.le hLoc hτ (δ := 0)
      (by simp) (by
        have := fineLocalRadius_pos hc hC16
        positivity)
    refine this.trans ?_
    have h0 : fineLocalMeanSpaceConstant (1 / 32) 16 * (0 : ℝ) * S.d1 = 0 := by ring
    have hle : fineLocalMeanSpaceConstant (1 / 32) 16 * (0 : ℝ) * S.d1 ≤
        fineLocalMeanSpaceConstant (1 / 32) 16 *
          coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * S.d1 := by
      rw [h0]
      have hB0 : 0 ≤ fineLocalMeanSpaceConstant (1 / 32) 16 :=
        fineLocalMeanSpaceConstant_nonneg (by norm_num) (by norm_num)
      positivity
    have hA0 : 0 ≤ fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) := by
      have := (fineLocalMeanTimeConstant_pos (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num : (1 : ℝ) ≤ 16)).le
      have := S.d1_pos
      positivity
    have hmono : (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) +
          fineLocalMeanSpaceConstant (1 / 32) 16 * (0 : ℝ) * S.d1) ^ 2 ≤
        (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) +
          fineLocalMeanSpaceConstant (1 / 32) 16 *
            coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * S.d1) ^ 2 := by
      apply pow_le_pow_left₀
      · rw [h0]; linarith
      · linarith
    linarith
  · -- forward KL
    have hj := fineEuler_jeffreys_le prior s (3 * h) z 0 hc hC16 hd1 hstart (by linarith)
      (by simp; positivity) (LastCoarse.euler_margins S hlo h2).1
    rw [hEulerEq'] at hj
    have hne := Posterior.klDiv_posterior_pair_ne_top prior s (s + 3 * h) z (coarseTrajectoryEuler prior s h z)
    have hkl : (klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))).toReal ≤
        1792 * ((Real.exp (3 * h) ^ 2 - 1) * ((5 / 2) * 16 * S.d1) / (1 / 32)) ^ 2 := by
      have h1 := klDiv_le_jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))
      have h2' := ENNReal.toReal_mono hj.1 h1
      exact h2'.trans hj.2
    exact hkl.trans (LastCoarse.small_kl_margin S hlo h2)
  · -- exact auxiliary points
    intro kk pp
    have hρ := S.A.cRho
    have p := RhoJ.ExpG.CoarseTrajectoryScale.mk' (S.scale hlo hhi) RhoJ.ExpG.lastExp_range.1
      RhoJ.ExpG.lastExp_range.2
    have hg := lastCoarse_rhoGood_exp_gen (ι := Fin S.data.d) S S.A.cRho hcm hCm hlo hhi h2 prior z s hstart S.J le_rfl
    have heps : 0 < 1 / S.L2 ^ 2 := by positivity
    have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
      have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
      have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := S.L2_ge_big
        nlinarith
      linarith
    have hdisp := RhoJ.ExpG.rhoGood_aux_displacement prior S.A.cRho S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2)
      (S.tol h) S.L2 S.d1 z hg p (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL kk pp
    rw [dirKLExactAux_eq_potential prior s z kk pp]
    set x := RhoJ.coarsePotentialPoint S.A.cRho (schedParams_two_le_J S h) prior s h S.X.Cstar z (kk, pp) with hx
    have hxe : x = channelEulerPoint prior s (3 * h) z (channelPosteriorPairDisplacement prior s (s + 3 * h) z x) := by
      unfold channelEulerPoint channelPosteriorPairDisplacement
      simp only [add_sub_cancel_left]
      abel
    rw [hxe]
    refine (approxMomTarget_exactCache_le_local prior s h z _ hc hC16 hd1 hh.le hLoc hτ hdisp hδm).trans hsmall

end Cert

section Residual

variable {S : DirApproxSchedData} (G : DirKLSchedCal S)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

include G in
/-- **The exact-score residual at the validation nodes** (`lem:wide-residual`, `eq:completeness-hypotheses`): at the last coarse scale the exact-score candidate of the wide
comparison, at every validation node and for every one-sided derivative within the panel, has residual at most `r'` for every `r' ≥ prefactor J³ √d₁/(26/25)^J`, in particular
for `r' = ε_h/(2 C_est log J_val)` (`panel_residual_margin`). -/
theorem lastCoarse_hexact_nodes (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF) (z : EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)) :
    ∀ i : Fin (schedParams S h).J, ∀ j : Fin ((schedParams S h).Nval + 1),
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i)
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j) →
      ‖d - Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
        (directCoarsePicard (schedParams_two_le_J S h) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) (schedParams S h).K
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j))‖ ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
  intro i j d hd
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hNv := schedParams_Nval_pos S h
  have hab : directCoarseEndpoint (schedParams S h).J s h i.castSucc < directCoarseEndpoint (schedParams S h).J s h i.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (schedParams S h).J s hh i)
  have hmem : dirApproxValNode (schedParams_Nval_pos S h) s h i j ∈ directCoarsePanel (schedParams S h).J s h i :=
    lobattoNode_mem (by omega : 2 ≤ (schedParams S h).Nval + 1) _ _ hab.le j
  have := lastCoarse_hexact_wide S prior hcm hCm hlo hhi h2 z s hstart i _ hmem d hd
  exact this.trans (S.panel_residual_margin G.compBounds hh hhi)

variable (GLc : DirKLSchedCalLast S)
variable {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF)
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G GLc hlo hhi h2 hprior hscore hass hu

/-- **`lem:last-coarse-acceptance` (approximate scores, `h_f ≤ h ≤ min{h_c, 2 h_f}`).**  Every history outside the first exception (`dirKLPredFirstException`) is accepted by the
coarse local step (every test and the residual test accept).  No exact-score comparison hypothesis: the hypotheses of `prop:predictor-certificate` (iii) are derived from the
starting moment event, which is a component of the first exception (`dirKLPred_of_not_firstException`): at `ρ_J` (second moments, forward KL, starting covariance;
`lastCoarse_exactComparison_small`) and at `ρ_*` (the residual, `lastCoarse_hexact_nodes`). -/
theorem lastCoarse_acceptance_approx_of_le :
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLPredFirstException S h prior score s →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  intro q hq
  obtain ⟨hgood, hrej, hrejKL⟩ := dirKLPred_of_not_firstException hq
  have hmS : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) :=
    (hgood .startCov (dirKLPred_reach_start score s q)).1.1.1
  obtain ⟨h1, h2', h3, h4⟩ := lastCoarse_exactComparison_small S prior GLc.cm_eq GLc.Cm_eq hlo hhi h2 q.1 s hmS
  exact dirKLPred_completeness_nodes G hlo hhi prior hprior score hscore s umax εsc hass hu q hgood hrej hrejKL h1 h2' h3 h4
    le_rfl (lastCoarse_hexact_nodes G prior GLc.cm_eq GLc.Cm_eq hlo hhi h2 q.1 s hmS)

omit hlo in
/-- **`lem:last-coarse-acceptance` (approximate scores) for a coarse step size `h_f < h ≤ min{h_c, 2 h_f}`** (the manuscript's statement). -/
theorem lastCoarse_acceptance_approx (hF : S.hF < h) :
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLPredFirstException S h prior score s →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  lastCoarse_acceptance_approx_of_le G prior GLc hF.le hhi h2 hprior score hscore s umax εsc hass hu

end Residual

section Controller

open SqrtDiffusion.Algorithm

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score))
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)

include G GLc hprior hscore hass in
/-- **No adaptive fine children before the first exception** (`lem:last-coarse-acceptance`, in the vocabulary of the controller `ShiftedGrid.ControllerStep`).  Let `a` be a coarse
address of the last dyadic depth (`a.2.1 + 1 = fineDepth h_f`, the addresses whose children are the fine intervals of a `fail` transition `ControllerStep.fail a`) whose
interval has length at most `h_c`.  Then its length `ℓ` lies in `(h_f, 2 h_f]`, the two children `coarseLeft a`, `coarseRight a` that a rejection would create have length at most `h_f`,
and every history outside the first exception (`dirKLPredFirstException`, at the starting time `s` = the left endpoint, step size `ℓ`) is accepted by the coarse step.  This is the geometry
of the children plus acceptance; it is **not** a Lean statement that the controller's `fail` transition is unreachable (see below).

(The controller is an abstract state machine whose `fail`/`coarseSample` replies are values; that the reply is `fail` exactly when the coarse step rejects is the specification of the
local step and is not a Lean statement, see the documentation.) -/
theorem lastCoarse_no_fine_children (g : ShiftedGrid) {m : ℕ} (hf : 0 < S.hF) (a : g.CoarseAddress S.hF m)
    (ha : a.2.1.val + 1 = g.fineDepth S.hF)
    (hC : (g.intervalView (g.coarseInclusion a)).length ≤ S.hC)
    (hu : (g.intervalView (g.coarseInclusion a)).left + 3 * (g.intervalView (g.coarseInclusion a)).length +
      Real.log (Oracle.queryScale (S.prec (g.intervalView (g.coarseInclusion a)).length)) ≤ umax) :
    S.hF < (g.intervalView (g.coarseInclusion a)).length ∧
    (g.intervalView (g.coarseInclusion a)).length ≤ 2 * S.hF ∧
    (g.intervalView (g.coarseLeft a)).length ≤ S.hF ∧ (g.intervalView (g.coarseRight a)).length ≤ S.hF ∧
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) ×
        DirApproxV3KLFlat (schedParams S (g.intervalView (g.coarseInclusion a)).length) (Fin S.data.d),
      q ∉ dirKLPredFirstException S (g.intervalView (g.coarseInclusion a)).length prior score
        (g.intervalView (g.coarseInclusion a)).left →
      (dirApproxV3KLCoarsePotential (schedParams S (g.intervalView (g.coarseInclusion a)).length)
        (schedParams_two_le_J S _) (schedParams_Nval_pos S _) (g.intervalView (g.coarseInclusion a)).left
        (g.intervalView (g.coarseInclusion a)).length q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hK : 0 < g.fineDepth S.hF := by omega
  have hlen : (g.intervalView (g.coarseInclusion a)).length = g.mesh (g.fineDepth S.hF - 1) := by
    show (g.descendantView _ _ _).length = _
    rw [g.descendantView_length]
    congr 1
    show a.2.1.val = _
    omega
  have hb := g.final_coarse_parent_bounds hf hK
  have hc := g.finalChildren_lengths hf a ha
  rw [hlen]
  refine ⟨hb.1, hb.2, hc.2.1, hc.2.2.2, ?_⟩
  rw [← hlen] at hb ⊢
  exact lastCoarse_acceptance_approx G prior GLc (by rw [hlen] at hC ⊢; exact hC) (by linarith [hb.2]) hprior score hscore _ umax εsc hass hu hb.1

end Controller

end SqrtDiffusion.Algorithm.DirectApprox
