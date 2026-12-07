import SqrtDiffusion.ExpG.Algorithm.DirectApprox.RowInduction
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.LastCoarseExp
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarsePanelResidual
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxRhoStarLast

/-! # `RhoStar.ExpG.RhoGood ϑ` at the wide ellipse for every row, from the starting event alone

Wide (`ρ_* = 26/25`, `RhoStarOK`) analogue of `RhoJ.ExpG.rhoGood_of_local_exp` (`ExpG/Algorithm/DirectApprox/RowInduction`),
for the exponent-generic wide chain `ExpG/Predictor/RhoStar/*`: the exponential moments at the Euler look-ahead point and at
the auxiliary points are derived from the starting event `PosteriorExpMoment prior s z (1/32) (16 d₁)` by the exponent-preserving
forward lemma and Jensen scaling to the level `16 d₁`; the displacements by the wide prefix induction.  A text copy of the `ρ_J` proof. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale expMoment_at_point expMoment_at_query_point)
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.RhoStar

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Induction
variable {J : ℕ} (cρ : ℝ) [RhoStarOK J cρ] {ϑ : ℝ}
variable (hJ : 2 ≤ J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι)

/-- **`RhoGood ϑ` for every row from the local posterior lemma, with the exponential moments at the Euler
look-ahead point and at the auxiliary points derived.** -/
theorem rhoStarGood_of_local_exp
    (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar)
    (heps : 0 < eps) (hepsL : eps ≤ L)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hd1 : 1 ≤ d1)
    (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048)
    (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1))
    (hδ1 : coarseTrajectoryDelta J b h L Cstar ≤ 1)
    (hτ : 3 * h ≤ fineLocalRadius (1 / 32) 16 / d1)
    (hδ : coarseTrajectoryDelta J b h L Cstar ≤ fineLocalRadius (1 / 32) 16 / Real.sqrt d1)
    (hnum : fineLocalCovConstant (1 / 32) 16 * d1 +
      (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant (1 / 32) 16 * coarseTrajectoryDelta J b h L Cstar * d1) ^ 2 ≤ 3 * L)
    (hε : 160 * (Real.exp (3 * h) ^ 2 - 1) * 16 * d1 ≤ 1 / 32)
    (hjeff : 1792 * ((Real.exp (3 * h) ^ 2 - 1) * ((5 / 2) * 16 * d1) / (1 / 32)) ^ 2 ≤ 2 / b) :
    ∀ m : ℕ, m ≤ J → RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m := by
  have hh := p.step_pos
  have hδ0 := p.delta_nonneg
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv2 : Real.exp (3 * h) ≤ 2 :=
    (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hc : (0 : ℝ) < 1 / 32 := by norm_num
  have hC16 : (1 : ℝ) ≤ 16 := by norm_num
  have hLoc : LocalMoments prior s z (1 / 32) 16 d1 := hstart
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
  have hmE : PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) ϑ (16 * d1) := by
    have := expMoment_at_point prior s (3 * h) h z 0 hd1 hstart (by linarith) le_rfl h3e (by simp) hϑ
    rwa [hEulerEq] at this
  have hθ0 : 0 < ϑ := p.theta_pos
  have hθ1 : ϑ ≤ 1 / 32 := p.theta_hi
  have hstart' : PosteriorExpMoment prior s z ϑ (16 * d1) := hstart.mono_exponent hθ1
  intro m
  induction m with
  | zero =>
    intro _
    have hcE : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
        (coarseTrajectoryEuler prior s h z))) ≤ 12 * L := by
      have := AuxMomentCert.covariance_source (prior := prior) (s := s) hv1 hv2 hEcert
      rwa [Real.log_exp] at this
    exact ⟨hstart', hmE, hcovS, hcE, hEcert.2.2, hKL, fun k hk a => absurd hk (by omega), hθ0, hθ1⟩
  | succ n ih =>
    intro hn
    have hg := ih (by omega)
    have hfam := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z n hg p h3 hC heps
      hepsL (by omega)
    refine ⟨hg.1, hg.2, hg.3, hg.4, hg.5, hg.6, ?_, hθ0, hθ1⟩
    intro k hk a
    by_cases hkn : k.val < n
    · exact hg.aux k hkn a
    · have hkeq : k.val = n := by omega
      have hdisp := coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k.val
        (by rw [hkeq]; exact hfam n le_rfl) k rfl a
      set x := coarsePotentialPoint cρ hJ prior s h Cstar z (k, a) with hx
      have hxe : x = channelEulerPoint prior s (3 * h) z (channelPosteriorPairDisplacement prior s (s + 3 * h) z x) := by
        unfold channelEulerPoint channelPosteriorPairDisplacement
        simp only [add_sub_cancel_left]
        abel
      refine ⟨?_, ?_⟩
      · rw [hxe]
        exact auxMomentCert_of_local prior s h z _ hc hC16 hd1 hh.le hLoc hτ hdisp hδ hnum
      · have hdx : ‖x - z - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z‖ ≤ 1 := by
          have e : channelPosteriorPairDisplacement prior s (s + 3 * h) z x =
              x - z - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z := by
            unfold channelPosteriorPairDisplacement
            rw [add_sub_cancel_left]
          rw [← e]
          exact hdisp.trans hδ1
        exact expMoment_at_query_point prior s (3 * h) h z x hd1 hstart (by linarith) le_rfl h3e hdx hϑ

end Induction
end SqrtDiffusion.RhoStar.ExpG
