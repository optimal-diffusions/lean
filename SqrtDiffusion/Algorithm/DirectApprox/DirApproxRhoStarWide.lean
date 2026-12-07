import SqrtDiffusion.Predictor.RhoStar.CoarsePanelResidual
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompSched

/-! # `lem:wide-residual` without the execution record: `hexact` from the record-free wide certificates

`exactCoarseTrajectory_hexact` and `schedComp_hexact` (`DirApproxCompExact`, `DirApproxCompSched`) give the
exact-score nodal residual `r = prefactor J³ √d₁/(26/25)^J` of the comparison candidate, the hypothesis `hexact`
of `dirApprox_completeness_sched`, but only under the *record-based* hypothesis
`ExactCoarseTrajectoryGoodPrefix` (an execution record: seeds, test histories, retained joint observations).
The manuscript's `lem:wide-residual` needs only the *posterior certificates formed with `ρ_* = 1.04`* (covariance and
forward KL, plus the starting exponential moment): no execution is involved.

* `WideCert prior hJ s h Cstar L b d1 z m`: these certificates, record-free, with the auxiliary points of the first `m` rows
  formed with `ρ_* = 26/25` (the original `Execution.coarsePotentialPoint`).  Fields: the exponential moment bound at the
  starting point and at the Euler look-ahead point; covariance `≤ 12 L` at both; mean displacement `≤ 3 L` and
  forward KL `≤ 2/𝔏₂` at the Euler look-ahead point; and for every auxiliary point of the first `m` rows the second moment
  test certificates (`AuxMomentCert`: covariance and mean offset `≤ 3L`) and the exponential moment bound.  (The
  equal-time Jeffreys certificate at the auxiliary points is derived, `coarseTrajectory_auxiliary_kl_of_kl`.)
* `WideCert.toRhoGood`: the bridge to `RhoStar.RhoGood` at `c_ρ = J/25`, whose chain is the record-free copy
  `Predictor/RhoStar/*` of the `Coarse*` modules (obtained from `Predictor/RhoJ/*`).
* `exactCoarseTrajectory_hexact_wide`, `schedComp_hexact_wide`: the same conclusions as
  `exactCoarseTrajectory_hexact`, `schedComp_hexact`, with `hg : WideCert ... z J` and `z : E` a point (no `z : H → E`,
  seeds, or `w`).

The record-based hypothesis is not implied by `WideCert` (a record contains seeds and executed tests); the converse
direction (record ⇒ `WideCert`) is the content of `coarseTrajectoryGoodPrefix_prefix`/`_aux_moment`/`_aux_certificates`
and is proved at the end of this file as `ExactCoarseTrajectoryGoodPrefix.toWideCert`.
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
  SqrtDiffusion.Predictor

section Wide
variable {ι : Type*} [Fintype ι] {J : ℕ}

/-- **Record-free wide certificates** (`ρ_* = 26/25`) at a starting point `z`, with the auxiliary points of the
first `m` Picard rows: the hypotheses of `lem:wide-residual` ("the covariance and forward KL certificates of
`prop:exact-score` hold with `ρ = ρ_*`, and `eq:local-moments` holds at the starting point"). -/
structure WideCert (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hJ : 2 ≤ J) (s h Cstar L b d1 : ℝ) (z : EuclideanSpace ℝ ι) (m : ℕ) : Prop where
  exp_start : PosteriorExpMoment prior s z (1 / 32) (16 * d1)
  exp_euler : PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) (1 / 32) (16 * d1)
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12 * L
  cov_euler : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
    (coarseTrajectoryEuler prior s h z))) ≤ 12 * L
  mean_euler : ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z
    (coarseTrajectoryEuler prior s h z)‖ ^ 2 ≤ 3 * L
  kl_euler : klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2 / b)
  aux : ∀ k : Fin J, k.val < m → ∀ a : HullIndex J,
    RhoStar.AuxMomentCert prior s (Real.exp (3 * h)) L z
      (coarsePotentialPoint hJ prior s h Cstar z (k, a)) ∧
    PosteriorExpMoment prior (s + 3 * h) (coarsePotentialPoint hJ prior s h Cstar z (k, a))
      (1 / 32) (16 * d1)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar L b d1 : ℝ) (z : EuclideanSpace ℝ ι) (m : ℕ)

/-- At `c_ρ = J/25` the auxiliary point of `RhoStar` is the `ρ_* = 26/25` one of the `Execution` chain. -/
theorem rhoStar_coarsePotentialPoint_wide (cρ : ℝ) [RhoStar.RhoStarOK J cρ] (hcw : cρ = (J : ℝ) / 25)
    (k : Fin J × HullIndex J) :
    RhoStar.coarsePotentialPoint cρ hJ prior s h Cstar z k = coarsePotentialPoint hJ prior s h Cstar z k := by
  have hw : RhoStar.rhoJ cρ J = 26 / 25 := by
    rw [hcw]; exact RhoStar.rhoJ_wide (RhoStar.RhoStarOK.J_pos (cρ := cρ))
  simp only [RhoStar.coarsePotentialPoint, RhoStar.coarseAuxPoint, coarsePotentialPoint, coarseAuxPoint, hw]

/-- **Bridge** `WideCert ⇒ RhoStar.RhoGood` at `c_ρ = J/25` (the dummy tolerance `eps` is arbitrary). -/
theorem WideCert.toRhoGood (cρ : ℝ) [RhoStar.RhoStarOK J cρ] (hcw : cρ = (J : ℝ) / 25) (eps : ℝ)
    (hg : WideCert prior hJ s h Cstar L b d1 z m) :
    RhoStar.RhoGood cρ prior hJ s h Cstar eps L b d1 z m where
  exp_start := hg.exp_start
  exp_euler := hg.exp_euler
  cov_start := hg.cov_start
  cov_euler := hg.cov_euler
  mean_euler := hg.mean_euler
  kl_euler := hg.kl_euler
  aux := fun k hk a => by
    rw [rhoStar_coarsePotentialPoint_wide prior hJ s h Cstar z cρ hcw (k, a)]
    exact hg.aux k hk a

end Wide

section Hexact
variable {c : Constants} {data : ProblemData}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : EuclideanSpace ℝ (Fin data.d))
variable (hc : DirectCoarseResidualCalibration c Cstar) (hC : 32 ≤ Cstar)
variable (hlo : p.hF ≤ h) (hhi : h ≤ p.hC)
variable (hg : WideCert prior p.common.two_le_J s h Cstar (p.tolerance h) p.common.L2 p.common.d1 z p.common.J)
include hc hC hlo hhi hg

/-- **`hexact` of `dirRes_coarse_accepts_of_exact` from record-free wide certificates.**  Same conclusion as
`exactCoarseTrajectory_hexact`: for every one-sided derivative `d` of the exact-score candidate
`directCoarsePicard … (m_s(z)) m J` within a panel, `‖d - m_t(Z^{P,⋆}(t))‖ ≤ prefactor J³ √d₁/(26/25)^J`; the
hypothesis is `WideCert` (no execution record). -/
theorem exactCoarseTrajectory_hexact_wide (q : Fin p.common.J) {t : ℝ}
    (ht : t ∈ directCoarsePanel p.common.J s h q) (d : EuclideanSpace ℝ (Fin data.d))
    (hd : HasDerivWithinAt (directCoarsePicard p.common.two_le_J s h z
      (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) p.common.J) d
      (directCoarsePanel p.common.J s h q) t) :
    ‖d - Channel.posteriorMean prior t (directCoarsePicard p.common.two_le_J s h z
      (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) p.common.J t)‖ ≤
      directCoarseResidualPrefactor * (p.common.J : ℝ) ^ 3 * Real.sqrt p.common.d1 /
        (26 / 25 : ℝ) ^ p.common.J := by
  obtain ⟨hp, h3, heps, hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hc.1 hC hlo hhi
  let _ : RhoStar.RhoStarOK p.common.J ((p.common.J : ℝ) / 25) :=
    RhoStar.rhoStarOK_wide p.common.J_pos
  have hgR := hg.toRhoGood prior p.common.two_le_J s h Cstar _ _ _ z p.common.J ((p.common.J : ℝ) / 25) rfl
    (1 / p.common.L2 ^ 2)
  have hab : directCoarseEndpoint p.common.J s h q.castSucc < directCoarseEndpoint p.common.J s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos p.common.J s hp.step_pos q)
  have hder := hasDerivWithinAt_canonicalCoarsePicard_panel prior p.common.two_le_J s h z
    hp.step_pos p.common.J (by have := p.common.two_le_J; omega) q ht
  have hb := (RhoStar.coarseTrajectory_final_panel_residual_wide ((p.common.J : ℝ) / 25) prior
    p.common.two_le_J s h Cstar (1 / p.common.L2 ^ 2) (p.tolerance h) p.common.L2 p.common.d1 z p.common.J
    hgR hp h3 hC heps hepsL rfl rfl q ht).trans (p.directResidual_final_panel_prefactor hlo hhi)
  have huniq : d = coarseCanonicalPanelDerivative prior p.common.two_le_J s h z p.common.J q t :=
    (uniqueDiffOn_Icc hab t ht).eq_deriv _ hd hder
  rw [huniq]
  exact hb

end Hexact

section Sched
variable (S : DirApproxSchedData)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- **`hexact` for the schedule `eq:schedule` from record-free wide certificates** (`lem:wide-residual`): the
exact-score comparison candidate has residual at most `prefactor J³ √d₁/(26/25)^J` on every panel, from
`WideCert` at the starting point `z` (no seeds or execution record). -/
theorem schedComp_hexact_wide (s h : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d))
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hg : WideCert prior S.sched.common.two_le_J s h S.X.Cstar (S.tol h) S.L2 S.d1 z S.J) :
    ∀ q : Fin S.J, ∀ t ∈ directCoarsePanel S.J s h q, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard S.sched.common.two_le_J s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J) d
        (directCoarsePanel S.J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard S.sched.common.two_le_J s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) S.J t)‖ ≤
        directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J := by
  intro q t ht d hd
  have hw := S.sched.schedBridge_window (schedBridgeExact S.c S.data) hlo hhi
  have htol : (schedBridgeExact S.c S.data).tolerance h = S.tol h :=
    (S.sched.schedBridge_tolerance_eq (schedBridgeExact S.c S.data) h).symm
  have hg' : WideCert prior (schedBridgeExact S.c S.data).common.two_le_J s h S.X.Cstar
      ((schedBridgeExact S.c S.data).tolerance h) (schedBridgeExact S.c S.data).common.L2
      (schedBridgeExact S.c S.data).common.d1 z (schedBridgeExact S.c S.data).common.J := by
    rw [htol]; exact hg
  exact exactCoarseTrajectory_hexact_wide (schedBridgeExact S.c S.data) S.X.Cstar prior s h z
    S.coarseCal S.X.Cstar_ge hw.1 hw.2 hg' q ht d hd

end Sched

section Record
variable {c : Constants} {data : ProblemData} {H : Type*}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (hc : DirectCoarseResidualCalibration c Cstar) (hC : 32 ≤ Cstar)
variable (hlo : p.hF ≤ h) (hhi : h ≤ p.hC) (m : ℕ) (w : H)
variable (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs m w)
include hc hC hlo hhi hg

/-- **The record-based good prefix implies `WideCert`** (so `WideCert` is the weaker, record-free hypothesis, and
`exactCoarseTrajectory_hexact_wide` recovers `exactCoarseTrajectory_hexact`).  The record is used through exactly the
accessors `coarseTrajectoryGoodPrefix_prefix`, `_aux_moment`, `_aux_certificates`; the converse is false as typed (a record
contains seeds and executed tests). -/
theorem ExactCoarseTrajectoryGoodPrefix.toWideCert :
    WideCert prior p.common.two_le_J s h Cstar (p.tolerance h) p.common.L2 p.common.d1 (z w) m := by
  obtain ⟨hp, h3, heps, hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hc.1 hC hlo hhi
  have hpre := coarseTrajectoryGoodPrefix_prefix prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m hg
    hp h3 heps hepsL
  refine ⟨hg.2.2.1, hg.2.2.2.1, hpre.1, hpre.2.1, hpre.2.2.1, (klDiv_le_jeffreysDiv _ _).trans hpre.2.2.2, ?_⟩
  intro k hk a
  have hc' := coarseTrajectoryGoodPrefix_aux_certificates prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs
    w m hg heps hepsL k hk a
  exact ⟨⟨hc'.1, hc'.2.1, hc'.2.2.1⟩,
    coarseTrajectoryGoodPrefix_aux_moment prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m hg k hk a⟩

end Record

end SqrtDiffusion.Algorithm.DirectApprox
