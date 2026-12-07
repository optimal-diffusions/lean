import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertIII

/-!
# The exact auxiliary points lie within `δ ≤ 1/4` of the Euler look-ahead point, from the certificates of the exact-score comparison

`docs/implementation/T5-v3-predcert.md`.  `rhoGood_of_certs_exp` is `rhoGood_of_local_exp` (`ExpG/Algorithm/DirectApprox/RowInduction`) with the second moment certificates `AuxMomentCert` at the Euler
look-ahead point and at every exact auxiliary point, the starting covariance bound and the forward KL bound taken as hypotheses (they are the hypotheses of `prop:predictor-certificate` (iii))
instead of being derived from the local posterior lemma.  The exponential moments at the auxiliary points are derived by the exponent-preserving forward lemma, the displacements by the prefix
induction of the exponent-generic chain.  It yields `RhoGood ϑ … z m` for every row `m ≤ J` and the displacement bound `‖Z^{aux}_{k,p} - Z^E(u₊)‖ ≤ δ` of every exact auxiliary point.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.RhoJ

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Induction
variable {J : ℕ} (cρ : ℝ) [RhoJOK J cρ] {ϑ : ℝ}
variable (hJ : 2 ≤ J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι)

/-- **`RhoGood ϑ` for every row, and the displacement of every exact auxiliary point, from the certificates of the exact-score comparison.** -/
theorem rhoGood_of_certs_exp
    (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar)
    (heps : 0 < eps) (hepsL : eps ≤ L)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hd1 : 1 ≤ d1)
    (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048)
    (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1))
    (hδ1 : coarseTrajectoryDelta J b h L Cstar ≤ 1)
    (hEcert : AuxMomentCert prior s (Real.exp (3 * h)) L z (coarseTrajectoryEuler prior s h z))
    (hcovS : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12 * L)
    (hKL : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2 / b))
    (haux : ∀ (k : Fin J) (a : HullIndex J),
      AuxMomentCert prior s (Real.exp (3 * h)) L z (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a))) :
    ∀ m : ℕ, m ≤ J →
      RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m ∧
      ∀ (k : Fin J), k.val < m → ∀ a : HullIndex J,
        ‖channelPosteriorPairDisplacement prior s (s + 3 * h) z (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a))‖ ≤
          coarseTrajectoryDelta J b h L Cstar := by
  have hh := p.step_pos
  have hδ0 := p.delta_nonneg
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv2 : Real.exp (3 * h) ≤ 2 :=
    (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hEulerEq : channelEulerPoint prior s (3 * h) z 0 = coarseTrajectoryEuler prior s h z := by
    rw [channelEulerPoint_zero_eq_eulerMap, coarseTrajectoryEuler_eq_eulerMap]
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
    exact ⟨⟨hstart', hmE, hcovS, hcE, hEcert.2.2, hKL, fun k hk a => absurd hk (by omega), hθ0, hθ1⟩,
      fun k hk a => absurd hk (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨hg, hgd⟩ := ih (by omega)
    have hfam := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z n hg p h3 hC heps
      hepsL (by omega)
    have hdispn : ∀ (k : Fin J), k.val = n → ∀ a : HullIndex J,
        ‖channelPosteriorPairDisplacement prior s (s + 3 * h) z
          (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a))‖ ≤ coarseTrajectoryDelta J b h L Cstar := by
      intro k hkeq a
      exact coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k.val
        (by rw [hkeq]; exact hfam n le_rfl) k rfl a
    refine ⟨⟨hg.1, hg.2, hg.3, hg.4, hg.5, hg.6, ?_, hθ0, hθ1⟩, ?_⟩
    · intro k hk a
      by_cases hkn : k.val < n
      · exact hg.aux k hkn a
      · have hkeq : k.val = n := by omega
        have hdisp := hdispn k hkeq a
        set x := coarsePotentialPoint cρ hJ prior s h Cstar z (k, a) with hx
        refine ⟨haux k a, ?_⟩
        have hdx : ‖x - z - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z‖ ≤ 1 := by
          have e : channelPosteriorPairDisplacement prior s (s + 3 * h) z x =
              x - z - (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z := by
            unfold channelPosteriorPairDisplacement
            rw [add_sub_cancel_left]
          rw [← e]
          exact hdisp.trans hδ1
        exact expMoment_at_query_point prior s (3 * h) h z x hd1 hstart (by linarith) le_rfl h3e hdx hϑ
    · intro k hk a
      by_cases hkn : k.val < n
      · exact hgd k hkn a
      · exact hdispn k (by omega) a

end Induction

end SqrtDiffusion.RhoJ.ExpG

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

section Bridge

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior] (s : ℝ)

/-- The canonical exact-score auxiliary point `dirKLExactAux` is the point `coarsePotentialPoint` of the exact-score comparison. -/
theorem dirKLExactAux_eq_potential (z : EuclideanSpace ℝ (Fin S.data.d)) (kk : Fin (schedParams S h).K)
    (pp : Posterior.HullIndex (schedParams S h).J) :
    dirKLExactAux S prior s h z kk pp =
      RhoJ.coarsePotentialPoint S.A.cRho (schedParams_two_le_J S h) prior s h S.X.Cstar z (kk, pp) := by
  rw [RhoJ.coarsePotentialPoint_source, coarsePotentialValues_source]
  rfl

include G hlo hhi

/-- **The exact auxiliary points lie within `1/4` of the Euler look-ahead point** under the exact-score comparison hypotheses of `prop:predictor-certificate` (iii): the starting event, the
starting covariance, the forward KL and the second moments at the Euler look-ahead point and at every exact auxiliary point, all at most `θ c L_h` resp. `θ c/𝔏₂`, `θ c = κ/8000`. -/
theorem dirKLPred_exactAux_dist (z : EuclideanSpace ℝ (Fin S.data.d))
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1))
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ S.X.κ * S.tol h / 8000)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000)
    (hKLX : Tests.approxKLForward prior s h z (Channel.posteriorMean prior s z) ≤ S.X.κ / (8000 * S.L2))
    (hauxX : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
        (dirKLExactAux S prior s h z kk pp) ≤ S.X.κ * S.tol h / 8000)
    (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J) :
    ‖dirKLExactAux S prior s h z kk pp -
      Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))‖ ≤ 1 / 4 := by

  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hL2 := S.L2_pos
  have hκ0 := S.X.κ_pos
  have hκ1 := S.X.κ_le
  have htol := S.tol_pos h
  have hBL : S.X.κ * S.tol h / 8000 ≤ S.tol h := by nlinarith
  have hθlo : RhoJ.ExpG.thetaLo ≤ dirKLPredTheta :=
    (by unfold RhoJ.ExpG.thetaLo; norm_num : RhoJ.ExpG.thetaLo ≤ 1 / 10 ^ 6).trans
      (by unfold dirKLPredTheta; norm_num)
  have hθhi : dirKLPredTheta ≤ 1 / 32 := by unfold dirKLPredTheta; norm_num
  have p := RhoJ.ExpG.CoarseTrajectoryScale.mk' (S.scale hlo hhi) hθlo hθhi
  have hd1 : 1 ≤ S.d1 := S.sched.common.one_lt_d1.le
  have hδq : coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar ≤ 1 / 4 := by
    have h2 := p.toCoarseTrajectoryScale.auxiliaryDensity_displacement_budget
    have h0 := p.delta_nonneg
    nlinarith
  have hδ1 : coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar ≤ 1 := hδq.trans (by norm_num)
  have hcert : ∀ x : EuclideanSpace ℝ (Fin S.data.d),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z) x ≤ S.X.κ * S.tol h / 8000 →
      RhoJ.AuxMomentCert prior s (Real.exp (3 * h)) (S.tol h) z x := by
    intro x hx
    have hc := Tests.testedSecondMomentMatrix_certificates prior s (Real.exp (3 * h)) z x
    have hx' : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z x)) ≤
        S.X.κ * S.tol h / 8000 := hx
    exact ⟨by linarith, (hc.1.trans hx').trans (by linarith), (hc.2.1.trans hx').trans (by linarith)⟩
  have hKL : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2 / S.L2) := by
    have hne := Posterior.klDiv_posterior_pair_ne_top prior s (s + 3 * h) z (coarseTrajectoryEuler prior s h z)
    rw [← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal ((hKLX : (klDiv _ _).toReal ≤ _).trans ?_)
    rw [div_le_div_iff₀ (by positivity) hL2]
    nlinarith
  have haux : ∀ (k : Fin S.J) (a : Posterior.HullIndex S.J),
      RhoJ.AuxMomentCert prior s (Real.exp (3 * h)) (S.tol h) z
        (RhoJ.coarsePotentialPoint S.A.cRho (schedParams_two_le_J S h) prior s h S.X.Cstar z (k, a)) := by
    intro k a
    rw [← dirKLExactAux_eq_potential prior s z k a]
    exact hcert _ (hauxX k a)
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := S.L2_ge_big
      nlinarith
    linarith
  obtain ⟨-, hd⟩ := RhoJ.ExpG.rhoGood_of_certs_exp prior S.A.cRho (schedParams_two_le_J S h) s h S.X.Cstar (1 / S.L2 ^ 2)
    (S.tol h) S.L2 S.d1 z p (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL hstart hd1
    (RhoJ.ExpG.exp_three_h_le S hhi hh) (RhoJ.ExpG.instExp_le hd1) hδ1 (hcert _ hlookX)
    (hstartX.trans (by linarith)) hKL haux S.J le_rfl
  have hdk := hd kk kk.2 pp
  rw [dirKLExactAux_eq_potential prior s z kk pp]
  have e : channelPosteriorPairDisplacement prior s (s + 3 * h) z
      (RhoJ.coarsePotentialPoint S.A.cRho (schedParams_two_le_J S h) prior s h S.X.Cstar z (kk, pp)) =
      RhoJ.coarsePotentialPoint S.A.cRho (schedParams_two_le_J S h) prior s h S.X.Cstar z (kk, pp) -
        Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)) := by
    unfold channelPosteriorPairDisplacement Tests.cachedEulerPoint
    rw [add_sub_cancel_left]
    abel
  rw [← e]
  exact hdk.trans hδq

end Bridge

end SqrtDiffusion.Algorithm.DirectApprox
