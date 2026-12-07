import SqrtDiffusion.Algorithm.Execution.ExactCoarseResidual

/-! # Completeness (iii), exact-score residual export without the `ε_h/4` weakening

`exactCoarseTrajectory_panel_residual` (`ExactCoarseResidual.lean`) exports the final panel residual of the
exact-score candidate only as `ε_h/4`.  The completeness argument of `prop:predictor-certificate`(iii) needs the
unweakened bound: the nodal residual of the exact-score comparison candidate must be at most
`ε_h/(C log J_val)`.  Here the bound of `coarseTrajectory_final_panel_residual`,
`105 J M/(26/25)^J` with `M = coarseTrajectoryFieldBound`, is exported in the form

  `directCoarseResidualPrefactor · J³ √d₁ / (26/25)^J`

(the exact-score comparison candidate is the narrow one at `ρ_* = 26/25`, the ellipse of the exact-score
construction), and in the shape of the hypothesis `hexact` of `DirRes.dirRes_coarse_accepts_of_exact`.
No numerical calibration is used in this file; the margin against `ε_h/(C log J_val)` is in
`Parameters/DirApproxCompMargins`.
-/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Set
namespace SqrtDiffusion.Parameters.ExactSchedule
open Posterior Predictor Algorithm.Execution
variable {c : Constants} {data : ProblemData} (p : ExactSchedule c data)
variable {h : ℝ} (hlo : p.hF≤h) (hhi : h≤p.hC)
include hlo hhi

/-- The unweakened final panel bound `105 J M/(26/25)^J ≤ prefactor · J³ √d₁/(26/25)^J`
(the first part of `directResidual_final_panel_budget`, before the calibration is used). -/
theorem directResidual_final_panel_prefactor :
    105*(p.common.J:ℝ)*coarseTrajectoryFieldBound p.common.J p.common.L2 (p.tolerance h)/
      (26/25:ℝ)^p.common.J≤
    directCoarseResidualPrefactor*(p.common.J:ℝ)^3*Real.sqrt p.common.d1/(26/25:ℝ)^p.common.J := by
  have hL := p.common.L2_pos
  have hD := p.common.d1_pos
  have hM : coarseTrajectoryFieldBound p.common.J p.common.L2 (p.tolerance h)≤
      128*Real.sqrt (6*interpolationRemainderConstant 2)*(p.common.J:ℝ)^2*Real.sqrt p.common.d1 := by
    unfold coarseTrajectoryFieldBound
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    exact (div_le_iff₀ hL).mpr (by simpa [mul_comm] using p.coarseTrajectory_tolerance_upper hlo)
  calc _ ≤105*(p.common.J:ℝ)*
            (128*Real.sqrt (6*interpolationRemainderConstant 2)*(p.common.J:ℝ)^2*Real.sqrt p.common.d1)/
              (26/25:ℝ)^p.common.J :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
       _ = _ := by unfold directCoarseResidualPrefactor; ring

end SqrtDiffusion.Parameters.ExactSchedule

namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {c : Constants} {data : ProblemData} {H : Type*}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (hc : DirectCoarseResidualCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC) (w : H)
variable (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs p.common.J w)
include hc hC hlo hhi hg

/-- **The exact-score residual of the final candidate without the `ε_h/4` weakening**
(`eq:single-panel-fine-residual` for the narrow ellipse `ρ_* = 26/25`, coarse analogue): on every closed panel
the literal panel derivative of `Z^{P,⋆}` has residual at most
`directCoarseResidualPrefactor · J³ √d₁ / (26/25)^J`.  No calibration. -/
theorem exactCoarseTrajectory_panel_residual_prefactor (q : Fin p.common.J) {u : ℝ}
    (hu : u∈directCoarsePanel p.common.J s h q) :
    HasDerivWithinAt (fun t => canonicalCoarsePicard prior p.common.two_le_J s h p.common.J t (z w))
      (coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u)
      (directCoarsePanel p.common.J s h q) u ∧
    ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior p.common.two_le_J s h p.common.J u (z w))‖≤
      directCoarseResidualPrefactor*(p.common.J:ℝ)^3*Real.sqrt p.common.d1/(26/25:ℝ)^p.common.J := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hc.1 hC hlo hhi
  refine ⟨hasDerivWithinAt_canonicalCoarsePicard_panel prior p.common.two_le_J s h (z w)
    hp.step_pos p.common.J (by have := p.common.two_le_J; omega) q hu,?_⟩
  exact (coarseTrajectory_final_panel_residual prior p.common.two_le_J s h Cstar _ _ _ _
    z g0 g1 gs w p.common.J hg hp h3 hC heps hepsL rfl q hu).trans
      (p.directResidual_final_panel_prefactor hlo hhi)

/-- **`hexact` of `dirRes_coarse_accepts_of_exact`**, with the unweakened residual `r`: for every one-sided
derivative `d` of the exact-score candidate within a panel, at every point of the panel,
`‖d - m_t(Z^{P,⋆}(t))‖ ≤ r`, `r = prefactor J³ √d₁/(26/25)^J`.  The candidate is
`directCoarsePicard … (m_s(z)) (m) J`, the `(K+1)`-st iterate with `K+1 = K_Pic = J`. -/
theorem exactCoarseTrajectory_hexact (q : Fin p.common.J) {t : ℝ}
    (ht : t∈directCoarsePanel p.common.J s h q) (d : EuclideanSpace ℝ (Fin data.d))
    (hd : HasDerivWithinAt (directCoarsePicard p.common.two_le_J s h (z w)
      (Channel.posteriorMean prior s (z w)) (Channel.posteriorMean prior) p.common.J) d
      (directCoarsePanel p.common.J s h q) t) :
    ‖d - Channel.posteriorMean prior t (directCoarsePicard p.common.two_le_J s h (z w)
      (Channel.posteriorMean prior s (z w)) (Channel.posteriorMean prior) p.common.J t)‖ ≤
      directCoarseResidualPrefactor*(p.common.J:ℝ)^3*Real.sqrt p.common.d1/(26/25:ℝ)^p.common.J := by
  obtain ⟨hder, hb⟩ := exactCoarseTrajectory_panel_residual_prefactor p Cstar prior s h z g0 g1 gs hc hC
    hlo hhi w hg q ht
  have hab : directCoarseEndpoint p.common.J s h q.castSucc < directCoarseEndpoint p.common.J s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos p.common.J s
      ((exactCoarseTrajectory_source_guards p Cstar h hc.1 hC hlo hhi).1.step_pos) q)
  have huniq : d = coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q t :=
    (uniqueDiffOn_Icc hab t ht).eq_deriv _ hd hder
  rw [huniq]
  exact hb

end SqrtDiffusion.Algorithm.Execution
