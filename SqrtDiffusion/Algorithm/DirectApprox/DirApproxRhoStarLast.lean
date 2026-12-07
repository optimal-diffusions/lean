import SqrtDiffusion.Algorithm.DirectApprox.DirApproxRhoStarWide
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndLastSched
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction

/-! # `lem:last-coarse-acceptance` at the wide ellipse `ρ_*`: `WideCert` from the local posterior lemma

The exact-score comparison certificates of the *wide* construction (`WideCert`, auxiliary points formed with
`ρ_* = 26/25`) hold at the last coarse scale `h_f ≤ h ≤ 2 h_f` deterministically from the starting moment event, by the
same induction on the rows as `rhoGood_of_local` (`DirApproxV3BndLastInd`, narrow `ρ_J`): the displacement of the
auxiliary points of row `n` from the Euler look-ahead point is `≤ coarseTrajectoryDelta` by the family induction
already at row `n` (`RhoStar.coarsePotentialPoint_displacement_le`), which places them in the local ball
(`auxMomentCert_of_local`).  The numerical margins are those of `DirApproxV3BndLastSched` (`LastCoarse.*`), which do not
depend on `ρ`.

* `rhoStarGood_of_local`: `RhoStar.RhoGood cρ … z m` for every `m ≤ J` (`cρ` in the wide range `J/25 ≤ cρ ≤ J/20`),
  a text copy of `rhoGood_of_local` for the `RhoStar` chain.
* `wideCert_of_local`: `WideCert` (`cρ = J/25`) for every `m ≤ J`.
* `lastCoarse_wideCert`: the schedule instance.

Inputs not derived (explicit hypotheses, as for `ρ_J`): the own-centered exponential moments `(1/32, 16 d₁)` at the Euler
look-ahead point and at every `ρ_*` auxiliary point (`hmE`, `hmA`; the content of `lem:forward-posterior-moments`).
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.RhoStar
  SqrtDiffusion.Parameters

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Induction
variable {J : ℕ} (cρ : ℝ) [RhoStarOK J cρ]
variable (hJ : 2 ≤ J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι)

/-- **`RhoGood` for every row from the local posterior lemma.** -/
theorem rhoStarGood_of_local
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar)
    (heps : 0 < eps) (hepsL : eps ≤ L)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hd1 : 1 ≤ d1)
    (hτ : 3 * h ≤ fineLocalRadius (1 / 32) 16 / d1)
    (hδ : coarseTrajectoryDelta J b h L Cstar ≤ fineLocalRadius (1 / 32) 16 / Real.sqrt d1)
    (hnum : fineLocalCovConstant (1 / 32) 16 * d1 +
      (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant (1 / 32) 16 * coarseTrajectoryDelta J b h L Cstar * d1) ^ 2 ≤ 3 * L)
    (hε : 160 * (Real.exp (3 * h) ^ 2 - 1) * 16 * d1 ≤ 1 / 32)
    (hjeff : 1792 * ((Real.exp (3 * h) ^ 2 - 1) * ((5 / 2) * 16 * d1) / (1 / 32)) ^ 2 ≤ 2 / b)
    (hmE : PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) (1 / 32) (16 * d1))
    (hmA : ∀ (k : Fin J) (a : HullIndex J),
      PosteriorExpMoment prior (s + 3 * h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a))
        (1 / 32) (16 * d1)) :
    ∀ m : ℕ, m ≤ J → RhoGood cρ prior hJ s h Cstar eps L b d1 z m := by
  have hh := p.step_pos
  have hδ0 := p.delta_nonneg
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv2 : Real.exp (3 * h) ≤ 2 :=
    (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hc : (0 : ℝ) < 1 / 32 := by norm_num
  have hC16 : (1 : ℝ) ≤ 16 := by norm_num
  have hLoc : LocalMoments prior s z (1 / 32) 16 d1 := hstart
  -- the Euler look-ahead point (zero displacement)
  have hEulerEq : channelEulerPoint prior s (3 * h) z 0 = coarseTrajectoryEuler prior s h z := by
    rw [channelEulerPoint_zero_eq_eulerMap, coarseTrajectoryEuler_eq_eulerMap]
  have hEcert : AuxMomentCert prior s (Real.exp (3 * h)) L z (coarseTrajectoryEuler prior s h z) := by
    rw [← hEulerEq]
    exact auxMomentCert_of_local prior s h z 0 hc hC16 hd1 hh.le hLoc hτ (by simpa using hδ0) hδ hnum
  have hcovS : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12 * L := by
    have hτ0 : |(0 : ℝ)| ≤ fineLocalRadius (1 / 32) 16 / d1 := by
      rw [abs_zero]; exact div_nonneg (fineLocalRadius_pos hc hC16).le (by linarith)
    have := (fineLocal_real_bounds prior s 0 z 0 hc hC16 hd1 hLoc hτ0
      (by rw [norm_zero]; exact div_nonneg (fineLocalRadius_pos hc hC16).le (Real.sqrt_nonneg _))).2
    have hz : channelEulerPoint prior s 0 z 0 = z := by simp [channelEulerPoint]
    rw [hz, add_zero] at this
    have hD : 0 ≤ (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant (1 / 32) 16 * coarseTrajectoryDelta J b h L Cstar * d1) ^ 2 := sq_nonneg _
    have hL : 0 ≤ L := by
      have := p.tolerance_pos; linarith
    linarith
  have hKL : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2 / b) := by
    have hj := fineEuler_jeffreys_le prior s (3 * h) z 0 hc hC16 hd1 hstart (by linarith)
      (by simp; positivity) hε
    rw [hEulerEq] at hj
    refine (klDiv_le_jeffreysDiv _ _).trans ?_
    rw [← ENNReal.ofReal_toReal hj.1]
    exact ENNReal.ofReal_le_ofReal (hj.2.trans hjeff)
  intro m
  induction m with
  | zero =>
    intro _
    have hcE : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
        (coarseTrajectoryEuler prior s h z))) ≤ 12 * L := by
      have := AuxMomentCert.covariance_source (prior := prior) (s := s) hv1 hv2 hEcert
      rwa [Real.log_exp] at this
    exact ⟨hstart, hmE, hcovS, hcE, hEcert.2.2, hKL, fun k hk a => absurd hk (by omega)⟩
  | succ n ih =>
    intro hn
    have hg := ih (by omega)
    have hfam := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z n hg p h3 hC heps
      hepsL (by omega)
    refine ⟨hg.1, hg.2, hg.3, hg.4, hg.5, hg.6, ?_⟩
    intro k hk a
    by_cases hkn : k.val < n
    · exact hg.aux k hkn a
    · have hkeq : k.val = n := by omega
      refine ⟨?_, hmA k a⟩
      have hdisp := coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k.val
        (by rw [hkeq]; exact hfam n le_rfl) k rfl a
      set x := coarsePotentialPoint cρ hJ prior s h Cstar z (k, a) with hx
      have hxe : x = channelEulerPoint prior s (3 * h) z (channelPosteriorPairDisplacement prior s (s + 3 * h) z x) := by
        unfold channelEulerPoint channelPosteriorPairDisplacement
        simp only [add_sub_cancel_left]
        abel
      rw [hxe]
      exact auxMomentCert_of_local prior s h z _ hc hC16 hd1 hh.le hLoc hτ hdisp hδ hnum

end Induction


section Wide
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι)

/-- The converse bridge `RhoStar.RhoGood ⇒ WideCert` at `c_ρ = J/25`. -/
theorem RhoStarGood.toWideCert (cρ : ℝ) [RhoStarOK J cρ] (hcw : cρ = (J : ℝ) / 25) (m : ℕ)
    (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m) :
    WideCert prior hJ s h Cstar L b d1 z m where
  exp_start := hg.exp_start
  exp_euler := hg.exp_euler
  cov_start := hg.cov_start
  cov_euler := hg.cov_euler
  mean_euler := hg.mean_euler
  kl_euler := hg.kl_euler
  aux := fun k hk a => by
    rw [← rhoStar_coarsePotentialPoint_wide prior hJ s h Cstar z cρ hcw (k, a)]
    exact hg.aux k hk a

/-- **`WideCert` for every row from the local posterior lemma** (`ρ_* = 26/25`). -/
theorem wideCert_of_local
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar)
    (heps : 0 < eps) (hepsL : eps ≤ L)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hd1 : 1 ≤ d1)
    (hτ : 3 * h ≤ fineLocalRadius (1 / 32) 16 / d1)
    (hδ : coarseTrajectoryDelta J b h L Cstar ≤ fineLocalRadius (1 / 32) 16 / Real.sqrt d1)
    (hnum : fineLocalCovConstant (1 / 32) 16 * d1 +
      (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant (1 / 32) 16 * coarseTrajectoryDelta J b h L Cstar * d1) ^ 2 ≤ 3 * L)
    (hε : 160 * (Real.exp (3 * h) ^ 2 - 1) * 16 * d1 ≤ 1 / 32)
    (hjeff : 1792 * ((Real.exp (3 * h) ^ 2 - 1) * ((5 / 2) * 16 * d1) / (1 / 32)) ^ 2 ≤ 2 / b)
    (hmE : PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) (1 / 32) (16 * d1))
    (hmA : ∀ (k : Fin J) (a : HullIndex J),
      PosteriorExpMoment prior (s + 3 * h) (coarsePotentialPoint hJ prior s h Cstar z (k, a))
        (1 / 32) (16 * d1)) :
    ∀ m : ℕ, m ≤ J → WideCert prior hJ s h Cstar L b d1 z m := by
  have hJpos : 0 < J := by omega
  let _ : RhoStarOK J ((J : ℝ) / 25) := rhoStarOK_wide hJpos
  intro m hm
  exact RhoStarGood.toWideCert prior hJ s h Cstar eps L b d1 z ((J : ℝ) / 25) rfl m
    (rhoStarGood_of_local prior ((J : ℝ) / 25) hJ s h Cstar eps L b d1 z p h3 hC heps hepsL hstart hd1 hτ hδ
      hnum hε hjeff hmE
      (fun k a => by
        rw [rhoStar_coarsePotentialPoint_wide prior hJ s h Cstar z ((J : ℝ) / 25) rfl (k, a)]
        exact hmA k a) m hm)

end Wide

/-- **The wide exact-score comparison certificates at the last coarse scale** (`lem:last-coarse-acceptance`, exact
side, `ρ_*`).  Same hypotheses as `lastCoarse_rhoGood` (admissible data with `(c_m, C_m) = (1/32, 16)`, a step size
`h_f ≤ h ≤ min{2 h_f, h_c}`, the starting event, and the exponential moments at the Euler look-ahead point and at the
`ρ_*` auxiliary points); the conclusion is `WideCert` for every row `m ≤ J`, hence `hexact`
(`schedComp_hexact_wide`) with no execution record. -/
theorem lastCoarse_wideCert (S : DirApproxSchedData)
    (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (h2 : h ≤ 2 * S.hF)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
    (z : EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1))
    (hmE : PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) (1 / 32) (16 * S.d1))
    (hmA : ∀ (k : Fin S.J) (a : HullIndex S.J),
      PosteriorExpMoment prior (s + 3 * h)
        (coarsePotentialPoint S.sched.common.two_le_J prior s h S.X.Cstar z (k, a)) (1 / 32) (16 * S.d1)) :
    ∀ m : ℕ, m ≤ S.J → WideCert prior S.sched.common.two_le_J s h S.X.Cstar (S.tol h) S.L2 S.d1 z m := by
  have hL2 := S.L2_pos
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := S.L2_ge_big
      nlinarith
    linarith
  obtain ⟨hε, hjeff⟩ := LastCoarse.euler_margins S hlo h2
  exact wideCert_of_local prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z
    (S.scale hlo hhi) (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL hstart (LastCoarse.hd1_one S)
    (LastCoarse.tau_margin S hcm hCm hlo h2) (LastCoarse.delta_margin S hcm hCm hlo hhi h2)
    (LastCoarse.num_margin S hcm hCm hlo hhi h2) hε hjeff hmE hmA

end SqrtDiffusion.Algorithm.DirectApprox
