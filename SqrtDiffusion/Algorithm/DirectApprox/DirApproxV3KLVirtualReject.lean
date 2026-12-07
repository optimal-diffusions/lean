import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLastCoarseMs
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLVirtualInd

/-!
# `lem:rejection`: before the first exception, the virtual certificates at the starting point force acceptance of the coarse step

`docs/implementation/T5-v3-virtual.md`.  Manuscript: `top_down_proof.tex`, Section 7.1 (`sec:virtual`, certificates (V1)--(V4)), `lem:rejection` ("Rejections are virtual failures"),
Section 7.2 (`prop:completeness`, `lem:wide-residual`, `lem:wide-to-narrow`, proof of `lem:rejection`, l. 2009--2011).

* `VirtualCerts S h prior s z cv`: the virtual certificates (V1)--(V4) at the starting point `(s,z)` of a coarse step of length `h`, for the absolute constant `c_v = cv`, in the
  notation of the schedule `S` (`L_h = S.tol h`, `𝔏₂ = S.L2`, `𝔡₁ = S.d1`).  (V4) is stated at every auxiliary point of the virtual construction (the exact-score iterates, `ρ_* = 26/25`,
  i.e. `cρ = J/25`) of every row `k < J`.
* `virtual_rhoStarGood`: the hypotheses `eq:geometry-hypotheses` for `ρ_*` through the last iterate, i.e. the exponent-generic wide record, from (V1)--(V4) (`rhoStarGood_of_virtual`).
* `virtual_hexact_nodes`: `lem:wide-residual`: the exact-score residual of the final candidate at the validation nodes is at most `ε_h/(2 C_est log J_val)`.
* `virtual_exactComparison_small`: the hypotheses of `prop:completeness` (starting covariance, forward KL, second moment at the Euler look-ahead point and at every exact auxiliary point
  formed with `ρ_J`, all at the scale `θ c = κ/8000`), from (V1)--(V4) with `c_v ≤ κ/32000` (the second moments at the `ρ_J` points through `lem:wide-to-narrow`).
* `rejection_of_virtual_certs`: **`lem:rejection`**: for every history outside the first exception `dirKLMsException` whose starting point satisfies the virtual certificates with
  `0 ≤ c_v ≤ κ/32000`, every test of the coarse step accepts. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

/-- The wide parameter `ρ_* = 26/25 = 1 + c_ρ/J` for `c_ρ = J/25` is admissible for every schedule. -/
instance rhoStarOK_sched (S : DirApproxSchedData) : RhoStar.RhoStarOK S.J ((S.J : ℝ) / 25) :=
  RhoStar.rhoStarOK_wide S.sched.common.J_pos

section Def

variable (S : DirApproxSchedData) (h : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- **The virtual certificates (V1)--(V4) at the starting point `(s,z)`** of a coarse step of length `h` (`top_down_proof.tex`, `sec:virtual`), for the absolute constant `c_v = cv`.
With `u₊ = s + 3h`, `Z^E(u₊) = coarseTrajectoryEuler prior s h z` and the auxiliary points of the virtual construction (cached value `m_s(z)`, exact-score iterates, `ρ_* = 26/25`):

* `start_moment` (V1): the starting moment bound `PosteriorExpMoment prior s z (1/32) (16 𝔡₁)`;
* `cov_start`, `cov_euler` (V2): `|C_s(z)|_F ≤ c_v L_h` and `|C_{u₊}(Z^E(u₊))|_F ≤ c_v L_h`;
* `kl_euler` (V3): `KL(ν_{s,z} ‖ ν_{u₊,Z^E(u₊)}) ≤ c_v/𝔏₂`;
* `aux` (V4): at every auxiliary point of every row `k < J` the second moment about the exact starting mean,
  `A*_{u₊,x} = E_{ν_{u₊,x}}[(e^s X_0 - m_s(z))(e^s X_0 - m_s(z))ᵀ]` (`testedSecondMomentMatrix`), satisfies `|A*_{u₊,x}|_F ≤ c_v L_h`.

Whether these hold is a deterministic function of `z`. -/
structure VirtualCerts (s : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d)) (cv : ℝ) : Prop where
  start_moment : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ cv * S.tol h
  cov_euler : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
    (coarseTrajectoryEuler prior s h z))) ≤ cv * S.tol h
  kl_euler : klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (cv / S.L2)
  aux : ∀ (k : Fin S.J) (a : Posterior.HullIndex S.J),
    Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (k, a)))) ≤
        cv * S.tol h

end Def

section Wide

variable (S : DirApproxSchedData)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- `coarseTrajectoryDelta ≤ 1` for every coarse scale record (from the displacement budget `delta_kl_margin` and `1/𝔏₂² ≤ L_h`). -/
theorem coarseTrajectoryDelta_le_one {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar) :
    coarseTrajectoryDelta J b h L Cstar ≤ 1 := by
  have hb := p.b_pos
  have hm := p.delta_kl_margin
  have hδ0 := p.delta_nonneg
  have hL : 1 / b ≤ Real.sqrt L := by
    apply Real.le_sqrt_of_sq_le
    have := p.tolerance_lower
    rw [div_pow, one_pow]
    exact this
  have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : 3 * Real.sqrt 3 * coarseTrajectoryDelta J b h L Cstar * (1 / b) ≤ 1 / b := by
    refine le_trans ?_ hm
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have h2 : 3 * Real.sqrt 3 * coarseTrajectoryDelta J b h L Cstar ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hb.le
    field_simp at this
    linarith
  nlinarith

/-- **The wide record from the virtual certificates.**  If `c_v ≤ 1/32000`, the exponent-generic wide record (the hypotheses `eq:geometry-hypotheses` of `prop:geometry` for
`ρ_* = 26/25`) holds through every row `m ≤ J`: (V2), (V3) give the Euler look-ahead point (`eq:mean-H`), (V4) the auxiliary points, and the row induction supplies the displacements
and the exponential moments (`rhoStarGood_of_virtual`). -/
theorem virtual_rhoStarGood {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv1 : cv ≤ 1 / 32000)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d)) (V : VirtualCerts S h prior s z cv) :
    ∀ m : ℕ, m ≤ S.J →
      RhoStar.ExpG.RhoGood RhoJ.ExpG.lastExp ((S.J : ℝ) / 25) prior S.sched.common.two_le_J s h S.X.Cstar
        (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z m := by
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have h3e := RhoJ.ExpG.exp_three_h_le S hhi hh
  have p := RhoJ.ExpG.CoarseTrajectoryScale.mk' (S.scale hlo hhi) RhoJ.ExpG.lastExp_range.1
    RhoJ.ExpG.lastExp_range.2
  have hd1 : 1 ≤ S.d1 := S.sched.common.one_lt_d1.le
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have htol := S.tol_pos h
  have hη0 : 0 ≤ cv / S.L2 := by positivity
  refine RhoStar.ExpG.rhoStarGood_of_virtual prior ((S.J : ℝ) / 25) S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2)
    (S.tol h) S.L2 S.d1 z p (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL V.start_moment hd1 h3e
    (RhoJ.ExpG.instExp_le hd1) (coarseTrajectoryDelta_le_one (S.scale hlo hhi))
    (Lv := cv * S.tol h) (η := cv / S.L2) (mul_nonneg hcv0 htol.le) ?_ hη0 ?_ ?_ V.cov_start V.cov_euler V.kl_euler V.aux
  · nlinarith
  · rw [div_le_iff₀ hL2]; nlinarith
  · rw [div_le_div_iff₀ hL2 hL2]; nlinarith

/-- **`lem:wide-residual` at the validation nodes from the virtual certificates**: the exact-score candidate of the wide comparison has residual at most
`prefactor J³ √𝔡₁/(26/25)^J` at every point of every panel (every one-sided derivative). -/
theorem virtual_hexact_wide {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv1 : cv ≤ 1 / 32000)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d)) (V : VirtualCerts S h prior s z cv) :
    ∀ q : Fin S.J, ∀ t ∈ directCoarsePanel S.J s h q, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard S.sched.common.two_le_J s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J) d
        (directCoarsePanel S.J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard S.sched.common.two_le_J s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J t)‖ ≤
        directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J := by
  intro q t ht d hd
  have hL2 := S.L2_pos
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hgR := virtual_rhoStarGood S prior hlo hhi hcv0 hcv1 s z V S.J le_rfl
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

/-- A crude numerical bound on the startup constant `C = 3456/((1/32)√(1/32))` of
`canonicalCoarsePicard_startup_residual`. -/
theorem coarseStartupMeanConstant_le : coarseStartupMeanConstant ≤ 1000000 := by
  have hr : (0.176 : ℝ) ≤ Real.sqrt (1 / 32 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hpos : (0 : ℝ) < (1 / 32 : ℝ) * Real.sqrt (1 / 32 : ℝ) := by
    have : (0 : ℝ) < Real.sqrt (1 / 32 : ℝ) := by linarith
    positivity
  unfold coarseStartupMeanConstant
  rw [div_le_iff₀ hpos]
  linarith

/-- **The startup residual margin.**  The startup bound `C τ₀ D √D` of
`canonicalCoarsePicard_startup_residual` with `D = 16 𝖽₁` fits in the same budget
`ε_h/(2 C_est log J_val)` as the panel residual (`panel_residual_margin`): it is bounded by
`τ₀ 𝖽₂²`, which is the manuscript's startup margin `retainedCal_startup_margin`. -/
theorem startup_residual_margin (hB : DirApproxCompBounds S.A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) :
    coarseStartupMeanConstant * directCoarseStartup S.J h * (16 * S.d1) * Real.sqrt (16 * S.d1) ≤
      S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
  have hstart := S.sched.retainedCal_startup_margin S.A S.retained hh hhi
  have hℓ := S.one_le_log_Jval
  have hCest := S.A.Cest_pos
  have hε := S.sched.epsilon_pos h
  have hd1 := S.d1_pos
  have hd1' := S.sched.common.one_lt_d1
  have hbig := S.L2_ge_big
  have hC := coarseStartupMeanConstant_le
  have hC0 := coarseStartupMeanConstant_pos
  have hτ0 : 0 ≤ directCoarseStartup S.J h := (directCoarseStartup_pos S.J hh).le
  have hs : Real.sqrt (16 * S.d1) = 4 * Real.sqrt S.d1 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
      show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have hsq : Real.sqrt S.d1 * Real.sqrt S.d1 = S.d1 := Real.mul_self_sqrt hd1.le
  have hs1 : 1 ≤ Real.sqrt S.d1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsd : Real.sqrt S.d1 ≤ S.d1 := by nlinarith
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  have hkey : coarseStartupMeanConstant * directCoarseStartup S.J h * (16 * S.d1) *
      Real.sqrt (16 * S.d1) ≤ S.sched.startup h * S.d2 ^ 2 := by
    have heq : S.sched.startup h = directCoarseStartup S.J h := rfl
    rw [hs, hd2, heq]
    have hL2sq : (64000000 : ℝ) ≤ S.L2 ^ 2 := by nlinarith
    have hprod : coarseStartupMeanConstant * (S.d1 * Real.sqrt S.d1) ≤
        1000000 * (S.d1 * S.d1) :=
      mul_le_mul hC (mul_le_mul_of_nonneg_left hsd hd1.le) (by positivity) (by norm_num)
    have hinner : coarseStartupMeanConstant * (16 * S.d1) * (4 * Real.sqrt S.d1) ≤
        (S.L2 * S.d1) ^ 2 := by
      have hscale := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 64)
      have hbound : (64000000 : ℝ) * (S.d1 * S.d1) ≤ S.L2 ^ 2 * (S.d1 * S.d1) :=
        mul_le_mul_of_nonneg_right hL2sq (by positivity)
      have hsqr : (S.L2 * S.d1) ^ 2 = S.L2 ^ 2 * (S.d1 * S.d1) := by ring
      rw [hsqr]
      linarith
    calc coarseStartupMeanConstant * directCoarseStartup S.J h * (16 * S.d1) * (4 * Real.sqrt S.d1)
        = directCoarseStartup S.J h *
            (coarseStartupMeanConstant * (16 * S.d1) * (4 * Real.sqrt S.d1)) := by ring
      _ ≤ directCoarseStartup S.J h * (S.L2 * S.d1) ^ 2 :=
          mul_le_mul_of_nonneg_left hinner hτ0
  have hconv : S.eps h / (S.A.Cres * Real.log (S.Jval : ℝ)) ≤
      S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    exact mul_le_mul_of_nonneg_right hB.Cres_ge (by linarith)
  exact hkey.trans (hstart.trans hconv)

/-- **`lem:wide-residual` on the startup interval `[s, s+τ₀]`**, where the exact candidate is the
exact Euler trajectory.  The manuscript's `lem:local-posterior` bound `O(τ₀ 𝖽₁^{3/2})`
(`canonicalCoarsePicard_startup_residual`, with the exponential moment (V1) and the startup radius
margin) is at most the same budget `ε_h/(2 C_est log J_val)` as on the panels. -/
theorem virtual_hexact_startup (hB : DirApproxCompBounds S.A) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    {cv : ℝ} (s : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d)) (V : VirtualCerts S h prior s z cv) :
    ∀ t ∈ directCoarseStartupInterval S.J s h,
      HasDerivWithinAt (directCoarsePicard S.sched.common.two_le_J s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J)
        (Real.exp (t - s) • Channel.posteriorMean prior s z)
        (directCoarseStartupInterval S.J s h) t ∧
      ‖Real.exp (t - s) • Channel.posteriorMean prior s z -
        Channel.posteriorMean prior t (directCoarsePicard S.sched.common.two_le_J s h z
          (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J t)‖ ≤
        S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
  intro t ht
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hD : 1 ≤ 16 * S.d1 := by linarith [S.sched.common.one_lt_d1]
  refine ⟨hasDerivWithinAt_canonicalCoarsePicard_startup prior S.sched.common.two_le_J s h z
    hh S.J ht, ?_⟩
  exact (canonicalCoarsePicard_startup_residual prior S.sched.common.two_le_J s h z hh hD
    V.start_moment (S.startup_margins hh hhi).1 S.J ht).trans
      (startup_residual_margin S hB hh hhi)

/-- **`lem:wide-residual` on the whole step `[s, s+h]`** (the manuscript's
`sup_{s ≤ u ≤ s+h}`): every point of the step lies in a mesh piece — the startup interval
`[s, s+τ₀]` or one of the `J` interpolation panels — on which every one-sided derivative of the
exact candidate has residual at most `ε_h/(2 C_est log J_val)`.  The panels are
`virtual_hexact_wide` with `panel_residual_margin`; the startup interval is
`virtual_hexact_startup`. -/
theorem virtual_hexact_interval (hB : DirApproxCompBounds S.A) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv1 : cv ≤ 1 / 32000)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d)) (V : VirtualCerts S h prior s z cv) :
    ∀ t ∈ Set.Icc s (s + h), ∃ I : Set ℝ, t ∈ I ∧ I ⊆ Set.Icc s (s + h) ∧
      (∃ d : EuclideanSpace ℝ (Fin S.data.d),
        HasDerivWithinAt (directCoarsePicard S.sched.common.two_le_J s h z
          (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J) d I t) ∧
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
        HasDerivWithinAt (directCoarsePicard S.sched.common.two_le_J s h z
          (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J) d I t →
        ‖d - Channel.posteriorMean prior t (directCoarsePicard S.sched.common.two_le_J s h z
          (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J t)‖ ≤
          S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
  intro t ht
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hcover := directCoarseStartupInterval_union_panels S.sched.common.two_le_J s (h := h) hh
  have hsub0 : directCoarseStartupInterval S.J s h ⊆ Set.Icc s (s + h) :=
    hcover ▸ Set.subset_union_left
  have hsubq : ∀ q : Fin S.J, directCoarsePanel S.J s h q ⊆ Set.Icc s (s + h) := by
    intro q
    exact (Set.subset_iUnion (fun i : Fin S.J => directCoarsePanel S.J s h i) q).trans
      (hcover ▸ Set.subset_union_right)
  have p := RhoJ.ExpG.CoarseTrajectoryScale.mk' (S.scale hlo hhi) RhoJ.ExpG.lastExp_range.1
    RhoJ.ExpG.lastExp_range.2
  rw [← hcover] at ht
  rcases ht with h0 | hp
  · have hstart := virtual_hexact_startup S prior hB hlo hhi s z V t h0
    refine ⟨directCoarseStartupInterval S.J s h, h0, hsub0, ⟨_, hstart.1⟩, fun d hd => ?_⟩
    have hτ : 0 < directCoarseStartup S.J h := directCoarseStartup_pos S.J hh
    have huniq : d = Real.exp (t - s) • Channel.posteriorMean prior s z :=
      (uniqueDiffOn_Icc (by linarith : s < s + directCoarseStartup S.J h) t h0).eq_deriv _ hd hstart.1
    rw [huniq]
    exact hstart.2
  · obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hp
    refine ⟨directCoarsePanel S.J s h q, hq, hsubq q,
      ⟨_, hasDerivWithinAt_canonicalCoarsePicard_panel prior S.sched.common.two_le_J s h z
        p.step_pos S.sched.common.J (by have := S.sched.common.two_le_J; omega) q hq⟩,
      fun d hd => ?_⟩
    exact (virtual_hexact_wide S prior hlo hhi hcv0 hcv1 s z V q t hq d hd).trans
      (S.panel_residual_margin hB hh hhi)

variable {S} (G : DirKLSchedCal S)

include G in
/-- **`lem:wide-residual` (`eq:completeness-residual`) at the validation nodes**: at every validation node and for every one-sided derivative within the panel, the exact-score
residual of the final candidate is at most `ε_h/(2 C_est log J_val)`. -/
theorem virtual_hexact_nodes {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv1 : cv ≤ 1 / 32000)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d)) (V : VirtualCerts S h prior s z cv) :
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
  have hab : directCoarseEndpoint (schedParams S h).J s h i.castSucc < directCoarseEndpoint (schedParams S h).J s h i.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (schedParams S h).J s hh i)
  have hmem : dirApproxValNode (schedParams_Nval_pos S h) s h i j ∈ directCoarsePanel (schedParams S h).J s h i :=
    lobattoNode_mem (by have := schedParams_Nval_pos S h; omega : 2 ≤ (schedParams S h).Nval + 1) _ _ hab.le j
  have := virtual_hexact_wide S prior hlo hhi hcv0 hcv1 s z V i _ hmem d hd
  exact this.trans (S.panel_residual_margin G.compBounds hh hhi)

end Wide

section Comparison

variable (S : DirApproxSchedData)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- The equal-time squared Hellinger distance between the Euler look-ahead posterior and the posterior at an auxiliary point formed with `ρ_*` is at most `4/(3 𝔏₂)`, hence `≤ 1/16`:
the equal-time Jeffreys bound `4√3 δ √L_h` of the wide record (`coarseTrajectory_prefix_slot_certificates`) and the displacement budget `3√3 δ √L_h ≤ 1/𝔏₂`. -/
theorem virtual_wide_hellinger {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv1 : cv ≤ 1 / 32000)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d)) (V : VirtualCerts S h prior s z cv)
    (k : Fin S.J) (a : Posterior.HullIndex S.J) :
    squaredHellinger (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s + 3 * h)
        (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (k, a))) ≤ 1 / 16 := by
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hgR := virtual_rhoStarGood S prior hlo hhi hcv0 hcv1 s z V S.J le_rfl
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have p := RhoJ.ExpG.CoarseTrajectoryScale.mk' (S.scale hlo hhi) RhoJ.ExpG.lastExp_range.1 RhoJ.ExpG.lastExp_range.2
  have hcert := RhoStar.ExpG.coarseTrajectory_prefix_slot_certificates ((S.J : ℝ) / 25) prior S.sched.common.two_le_J s h
    S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z S.J hgR p (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL
    le_rfl k k.isLt a
  have hjeff := hcert.1
  have hmargin := (S.scale hlo hhi).delta_kl_margin
  have hδ0 := (S.scale hlo hhi).delta_nonneg
  have hjb : (jeffreysDiv (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s + 3 * h)
        (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (k, a)))).toReal ≤
      4 / 3 * (1 / S.L2) := by
    refine hjeff.trans ?_
    have : 4 * Real.sqrt 3 * coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * Real.sqrt (S.tol h) =
        4 / 3 * (3 * Real.sqrt 3 * coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * Real.sqrt (S.tol h)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hmargin (by norm_num)
  have hne := Tests.jeffreys_equalTime_ne_top prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)
    (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (k, a))
  have hkl : (klDiv (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s + 3 * h)
        (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (k, a)))).toReal ≤
      (jeffreysDiv (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s + 3 * h)
        (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (k, a)))).toReal :=
    ENNReal.toReal_mono hne (klDiv_le_jeffreysDiv _ _)
  have hH := squaredHellinger_le_finite_klDiv (posterior_pair_absolutelyContinuous prior _ _ _ _)
    (klDiv_posterior_pair_ne_top prior (s + 3 * h) (s + 3 * h) (coarseTrajectoryEuler prior s h z)
      (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (k, a)))
  refine hH.trans (hkl.trans (hjb.trans ?_))
  have : 4 / 3 * (1 / S.L2) ≤ 1 / 16 := by
    rw [show 4 / 3 * (1 / S.L2) = 4 / (3 * S.L2) by ring, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact this

/-- **The hypotheses of `prop:completeness` from the virtual certificates** (proof of `lem:rejection`): with `0 ≤ c_v ≤ κ/32000`, the exact-score counterpart has starting covariance,
second moment at the Euler look-ahead point, forward KL and second moments at every exact auxiliary point formed with `ρ_J` all at most `θ c L_h` resp. `θ c/𝔏₂`, `θ c = κ/8000`.
The Euler look-ahead point uses (V2), (V3) and `eq:mean-H`; the `ρ_J` points are chord points between the Euler look-ahead point and the `ρ_*` points (`lem:wide-to-narrow`). -/
theorem virtual_exactComparison_small {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) {cv : ℝ} (hcv0 : 0 ≤ cv)
    (hcv : cv ≤ S.X.κ / 32000) (s : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d)) (V : VirtualCerts S h prior s z cv) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ S.X.κ * S.tol h / 8000 ∧
    Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000 ∧
    Tests.approxKLForward prior s h z (Channel.posteriorMean prior s z) ≤ S.X.κ / (8000 * S.L2) ∧
    (∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
        (dirKLExactAux S prior s h z kk pp) ≤ S.X.κ * S.tol h / 8000) := by
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hκ0 := S.X.κ_pos
  have hκ1 := S.X.κ_le
  have htol := S.tol_pos h
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hcv1 : cv ≤ 1 / 32000 := by
    have : S.X.κ / 32000 ≤ 1 / 32000 := by linarith
    linarith
  have hκt : 0 ≤ S.X.κ * S.tol h := mul_nonneg hκ0.le htol.le
  have hacv : cv * S.tol h ≤ S.X.κ * S.tol h / 32000 := by
    have := mul_le_mul_of_nonneg_right hcv htol.le
    linarith [show S.X.κ / 32000 * S.tol h = S.X.κ * S.tol h / 32000 by ring]
  have hη0 : 0 ≤ cv / S.L2 := by positivity
  have hη8 : cv / S.L2 ≤ 1 / 8 := by
    rw [div_le_iff₀ hL2]; nlinarith
  have hKLr : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))).toReal ≤ cv / S.L2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top V.kl_euler
    rwa [ENNReal.toReal_ofReal hη0] at this
  obtain ⟨hoff, hAE⟩ := RhoStar.ExpG.virtual_euler_moment prior s h hh.le z (mul_nonneg hcv0 htol.le) hη0
    (by linarith) V.cov_start V.cov_euler hKLr
  have hAE2 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (coarseTrajectoryEuler prior s h z))) ≤ 2 * (cv * S.tol h) := by
    have h0 : 0 ≤ cv * S.tol h := mul_nonneg hcv0 htol.le
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine V.cov_start.trans ?_
    linarith
  · show Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (coarseTrajectoryEuler prior s h z))) ≤ _
    refine hAE2.trans ?_
    linarith
  · show (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))).toReal ≤ _
    refine hKLr.trans ?_
    rw [div_le_div_iff₀ hL2 (by positivity)]
    nlinarith
  · intro kk pp
    have hle : Predictor.rhoJ S.A.cRho S.J ≤ Predictor.rhoJ ((S.J : ℝ) / 25) S.J := by
      have hJL : S.L1 ≤ (S.J : ℝ) := by
        have hJ : S.c.C0 * S.L1 ≤ (S.J : ℝ) := Nat.le_ceil _
        have hC0 := S.c.one_le_C0
        have hL1 := S.L1_ge
        nlinarith
      have hc1 := S.A.cRho_le_one
      have hL1 := S.L1_ge
      have hJ0 : (0 : ℝ) < S.J := by linarith
      change 1 + S.A.cRho / S.J ≤ 1 + ((S.J : ℝ) / 25) / S.J
      have : S.A.cRho / S.J ≤ ((S.J : ℝ) / 25) / S.J := by
        apply div_le_div_of_nonneg_right _ hJ0.le
        linarith
      linarith
    have hJ1 : 1 ≤ Predictor.rhoJ S.A.cRho S.J := RhoJ.rhoJ_ge_one S.A.cRho S.J
    have hchord := rhoJ_aux_eq_chord (J := S.J) prior S.A.cRho ((S.J : ℝ) / 25) (schedParams_two_le_J S h) s h
      S.X.Cstar z (kk, pp) hle
    have hθ := rhoRatio_mem_Icc hJ1 hle pp.1.2.val
    have hx := (dirKLExactAux_eq_potential prior s z kk pp).trans hchord
    rw [hx]
    set θ := (Predictor.rhoJ S.A.cRho S.J / Predictor.rhoJ ((S.J : ℝ) / 25) S.J) ^ pp.1.2.val with hθdef
    show Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      ((1 - θ) • coarseTrajectoryEuler prior s h z + θ • RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25)
        S.sched.common.two_le_J prior s h S.X.Cstar z (kk, pp)))) ≤ _
    have hH := virtual_wide_hellinger S prior hlo hhi hcv0 hcv1 s z V kk pp
    have hH' : squaredHellinger (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
        (coarseTrajectoryEuler prior s h z)) (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
        (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (kk, pp))) ≤ 1 / 16 := by
      rw [Real.log_exp]; exact hH
    have hc := sqrt_testedSecondMoment_chord_le prior s (Real.exp (3 * h)) (Real.exp_pos _) z
      (coarseTrajectoryEuler prior s h z)
      (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (kk, pp)) hH' θ hθ
    have hAx := V.aux kk pp
    have h0 : 0 ≤ cv * S.tol h := mul_nonneg hcv0 htol.le
    have e1 : (1 - θ) * Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
        (coarseTrajectoryEuler prior s h z))) ≤ (1 - θ) * (2 * (cv * S.tol h)) :=
      mul_le_mul_of_nonneg_left hAE2 (by linarith [hθ.2])
    have e2 : θ * Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
        (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z (kk, pp)))) ≤
        θ * (2 * (cv * S.tol h)) :=
      mul_le_mul_of_nonneg_left (hAx.trans (by linarith)) hθ.1
    have hsum : (1 - θ) * (2 * (cv * S.tol h)) + θ * (2 * (cv * S.tol h)) = 2 * (cv * S.tol h) := by ring
    refine hc.trans ?_
    nlinarith

end Comparison

section Rejection

variable {S : DirApproxSchedData} (G : DirKLSchedCal S)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
variable {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hlo hhi hprior hscore hass hu

/-- **`lem:rejection` (Rejections are virtual failures), for every coarse step size `h_f ≤ h ≤ h_c`.**  Before the first exception (`dirKLMsException`: the failure of a starting
posterior moment bound, a randomization bound or a prescribed score error bound), if the virtual certificates (V1)--(V4) hold at the starting point `q.1` of a coarse step with
the absolute constant `0 ≤ c_v ≤ κ/32000`, then all tests of the step accept (so the step is accepted).  Proof as in `top_down_proof.tex`: (V2), (V3), `eq:mean-H` bound `A*` at the
Euler look-ahead point (`virtual_euler_moment`); the row induction turns (V4) into the hypotheses `eq:geometry-hypotheses` for `ρ_*` (`virtual_rhoStarGood`), whence `lem:wide-residual`
(`virtual_hexact_nodes`); `lem:wide-to-narrow` transfers the second moments to the `ρ_J` points (`virtual_exactComparison_small`); `prop:completeness` is `dirKLPred_completeness_nodes`. -/
theorem rejection_of_virtual_certs {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv : cv ≤ S.X.κ / 32000) :
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLMsException S h prior score s → VirtualCerts S h prior s q.1 cv →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  intro q hq V
  have hκ0 := S.X.κ_pos
  have hκ1 := S.X.κ_le
  have hcv1 : cv ≤ 1 / 32000 := by
    have : S.X.κ / 32000 ≤ 1 / 32000 := by linarith
    linarith
  obtain ⟨h1, h2', h3, h4⟩ := virtual_exactComparison_small S prior hlo hhi hcv0 hcv s q.1 V
  have hgood := dirKLMs_good_of_completeness G hlo hhi prior score s q hq h1 h2' h3 h4
  have hq' := hq
  simp only [dirKLMsException, dirKLMsRandomization, dirKLMsFalseRejection, mem_union, not_or] at hq'
  exact dirKLPred_completeness_nodes G hlo hhi prior hprior score hscore s umax εsc hass hu q hgood hq'.2.1.2.1
    hq'.2.1.2.2 h1 h2' h3 h4 le_rfl (virtual_hexact_nodes prior G hlo hhi hcv0 hcv1 s q.1 V)

end Rejection

end SqrtDiffusion.Algorithm.DirectApprox
