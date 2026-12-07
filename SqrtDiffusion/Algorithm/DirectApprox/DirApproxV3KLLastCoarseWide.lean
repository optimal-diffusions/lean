import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLastCoarseWideInd

/-!
# `lem:last-coarse-acceptance`, wide residual: `lem:wide-residual` from the starting moment event alone

`docs/implementation/T5-v3-lastcoarse.md`.  `lastCoarse_hexact_wide` is `schedComp_hexact_wide` (`DirApproxRhoStarWide`) with the record-free wide certificates
`WideCert` (own-centered exponential moments `(1/32, 16 d₁)` at the Euler look-ahead point and at every `ρ_*` auxiliary point, which are *not* derivable from the starting
event) replaced by the exponent-generic wide record `RhoStar.ExpG.RhoGood ϑ` at `ϑ = 1/10400` (`ExpG/Predictor/RhoStar`), built for every row from the starting event
`PosteriorExpMoment prior s z (1/32) (16 d₁)` alone (`rhoStarGood_of_local_exp`).

* `lastCoarse_rhoStarGood`: `RhoStar.ExpG.RhoGood lastExp (J/25) … z m` for every `m ≤ J` at the last coarse scale `h_f ≤ h ≤ min{h_c, 2 h_f}`;
* `lastCoarse_hexact_wide`: the exact-score candidate `Z^{P,⋆} = Z^{[J]}` of the comparison with the wide ellipse has residual at most
  `prefactor J³ √d₁/(26/25)^J` at every point of every panel (every one-sided derivative).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters

section Wide

variable (S : DirApproxSchedData)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- **The exponent-generic wide record at the last coarse scale, from the starting event alone** (`ρ_* = 26/25`, `cρ = J/25`; no `hmE`, `hmA`). -/
theorem lastCoarse_rhoStarGood (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (h2 : h ≤ 2 * S.hF) (z : EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)) :
    ∀ m : ℕ, m ≤ S.J →
      let _ : RhoStar.RhoStarOK S.J ((S.J : ℝ) / 25) := RhoStar.rhoStarOK_wide S.sched.common.J_pos
      RhoStar.ExpG.RhoGood RhoJ.ExpG.lastExp ((S.J : ℝ) / 25) prior S.sched.common.two_le_J s h S.X.Cstar
        (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z m := by
  intro m hm
  let _ : RhoStar.RhoStarOK S.J ((S.J : ℝ) / 25) := RhoStar.rhoStarOK_wide S.sched.common.J_pos
  have hL2 := S.L2_pos
  obtain ⟨hε, hjeff⟩ := LastCoarse.euler_margins S hlo h2
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have h3e := RhoJ.ExpG.exp_three_h_le S hhi hh
  have hδ1 : coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar ≤ 1 := by
    have hbig := S.L2_ge_big
    have h1 := LastCoarse.delta_sqrt_d1_le S hlo hhi h2
    have hd := S.d1_pos
    have hs : 1 ≤ Real.sqrt S.d1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (LastCoarse.hd1_one S)
    have hδ0 := (S.scale hlo hhi).delta_nonneg
    have h3 : 2 / S.L2 ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : S.L2 ≤ S.L2 ^ 3 := LastCoarse.L2_pow_ge S 3 (by norm_num)
      linarith
    nlinarith
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := S.L2_ge_big
      nlinarith
    linarith
  have p := RhoJ.ExpG.CoarseTrajectoryScale.mk' (S.scale hlo hhi) RhoJ.ExpG.lastExp_range.1 RhoJ.ExpG.lastExp_range.2
  exact RhoStar.ExpG.rhoStarGood_of_local_exp prior ((S.J : ℝ) / 25) S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2)
    (S.tol h) S.L2 S.d1 z p (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL hstart (LastCoarse.hd1_one S) h3e
    (by exact RhoJ.ExpG.instExp_le (LastCoarse.hd1_one S)) hδ1
    (LastCoarse.tau_margin S hcm hCm hlo h2) (LastCoarse.delta_margin S hcm hCm hlo hhi h2)
    (LastCoarse.num_margin S hcm hCm hlo hhi h2) hε hjeff m hm

/-- **`lem:wide-residual` at the last coarse scale from the starting moment event alone**: the residual of the exact-score candidate of the wide comparison
(`directCoarsePicard … (m_s(z)) m J`) at every point of every panel, for every one-sided derivative `d`, is at most `prefactor J³ √d₁/(26/25)^J`. -/
theorem lastCoarse_hexact_wide (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (h2 : h ≤ 2 * S.hF) (z : EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)) :
    ∀ q : Fin S.J, ∀ t ∈ directCoarsePanel S.J s h q, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard S.sched.common.two_le_J s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J) d
        (directCoarsePanel S.J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard S.sched.common.two_le_J s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J t)‖ ≤
        directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J := by
  intro q t ht d hd
  let _ : RhoStar.RhoStarOK S.J ((S.J : ℝ) / 25) := RhoStar.rhoStarOK_wide S.sched.common.J_pos
  have hL2 := S.L2_pos
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hgR := lastCoarse_rhoStarGood S prior hcm hCm hlo hhi h2 z s hstart S.J le_rfl
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := S.L2_ge_big
      nlinarith
    linarith
  have p := RhoJ.ExpG.CoarseTrajectoryScale.mk' (S.scale hlo hhi) RhoJ.ExpG.lastExp_range.1 RhoJ.ExpG.lastExp_range.2
  have hw := S.sched.schedBridge_window (schedBridgeExact S.c S.data) hlo hhi
  have htol : (schedBridgeExact S.c S.data).tolerance h = S.tol h :=
    (S.sched.schedBridge_tolerance_eq (schedBridgeExact S.c S.data) h).symm
  have hab : directCoarseEndpoint S.J s h q.castSucc < directCoarseEndpoint S.J s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos S.J s p.step_pos q)
  have hder := hasDerivWithinAt_canonicalCoarsePicard_panel prior S.sched.common.two_le_J s h z
    p.step_pos S.sched.common.J (by have := S.sched.common.two_le_J; omega) q ht
  have hb := RhoStar.ExpG.coarseTrajectory_final_panel_residual_wide ((S.J : ℝ) / 25) prior
    S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z S.J hgR p
    (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL rfl rfl q ht
  have hpf := (schedBridgeExact S.c S.data).directResidual_final_panel_prefactor hw.1 hw.2
  rw [htol] at hpf
  have huniq : d = coarseCanonicalPanelDerivative prior S.sched.common.two_le_J s h z S.J q t :=
    (uniqueDiffOn_Icc hab t ht).eq_deriv _ hd hder
  rw [huniq]
  exact hb.trans hpf

end Wide

end SqrtDiffusion.Algorithm.DirectApprox
