import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryDisplacement
import SqrtDiffusion.Algorithm.Execution.CoarseCertificateCanonical
import SqrtDiffusion.Algorithm.Execution.CoarseJointSoundness
import SqrtDiffusion.Tests.PosteriorCertificatePropagation

/-! # The actual accepted jointly good prefix supplies the starting Euler certificates -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem mixed_margin : 220*h*L ≤ (1/b)/2 := by
  have hb8 : 8 ≤ b := p.J_cube.trans p.J_cube_le_b
  have hb3 : 440 ≤ b^3 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) hb8 3
    norm_num at hp
    linarith
  simpa only [one_div] using Tests.exactMixedTime_direct_schedule_margin h L b p.b_pos p.product hb3
end SqrtDiffusion.Parameters.CoarseTrajectoryScale
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual nominal look-ahead point, with the cached starting mean. -/
def coarseTrajectoryEuler (s h : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h))

theorem coarseTrajectoryEuler_eq_eulerMap (s h : ℝ) (z : EuclideanSpace ℝ ι) :
    coarseTrajectoryEuler prior s h z = eulerMap prior s (3*h) z := rfl

theorem hullAuxPoint_zero (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι) (a : HullIndex J) :
    hullAuxPoint prior J s h Cstar (26/25) z (fun _ _ => 0) a =
      coarseTrajectoryEuler prior s h z := by
  simp [hullAuxPoint, coarseTrajectoryEuler, Tests.cachedEulerPoint]

theorem coarseTrajectory_prefix_certificates (s h eps L b d1 Cstar : ℝ) (z : EuclideanSpace ℝ ι)
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3*h ≤ Real.log 2)
    (heps : 0 < eps) (hepsL : eps ≤ L) (g0 g1 : Fin J → EuclideanSpace ℝ ι)
    (hr : (run (exactVarianceScore prior) (coarsePrefixProgram s h z eps L (1/b) J g0 g1)).1.isReady = true)
    (hg : observedJointCount prior z (coarsePrefixJointObservations s h eps z
      (run (exactVarianceScore prior) (coarsePrefixProgram s h z eps L (1/b) J g0 g1)).1) = 0) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12*L ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+3*h) (coarseTrajectoryEuler prior s h z))) ≤ 12*L ∧
    ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z (coarseTrajectoryEuler prior s h z)‖^2 ≤ 3*L ∧
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2/b) := by
  have hno := coarsePrefix_jointGood_noFalse prior s h z eps L (1/b) g0 g1 p.step_pos.le h3
    heps hepsL (one_div_pos.mpr p.b_pos) p.mixed_margin hg
  obtain ⟨h0,h1,hM⟩ := falseReached_soundness L (1/b) (prefixF0 prior s z) (prefixF1 prior s h z)
    (Tests.exactMixedTimeJeffreys prior s z (Real.exp (3*h))) _ hno hr
  have hvlo : 1 ≤ Real.exp (3*h) := Real.one_le_exp (by linarith [p.step_pos])
  have hvhi : Real.exp (3*h) ≤ 2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hc0 := Tests.channelCovariance_frobenius_le_four_testedSecondMoment prior s 1
    (by norm_num) (by norm_num) z z
  have hc1 := Tests.channelCovariance_frobenius_le_four_testedSecondMoment prior s (Real.exp (3*h))
    hvlo hvhi z (coarseTrajectoryEuler prior s h z)
  have hm := (Tests.testedSecondMomentMatrix_certificates prior s (Real.exp (3*h)) z
    (coarseTrajectoryEuler prior s h z)).2.1
  change Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s 1 z z)) ≤ 3*L at h0
  change Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3*h)) z
    (coarseTrajectoryEuler prior s h z))) ≤ 3*L at h1
  refine ⟨?_, ?_, hm.trans h1, ?_⟩
  · simp only [Real.log_one, add_zero] at hc0
    linarith
  · simp only [Real.log_exp] at hc1
    linarith
  · have hn := Tests.exactMixedTimeJeffreys_finite prior s z (Real.exp (3*h))
    have he : (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z))).toReal ≤ 2/b := by
      simpa only [Tests.exactMixedTimeJeffreys, Real.log_exp, coarseTrajectoryEuler, div_eq_mul_inv,
        one_mul] using hM
    have hn' : jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z)) ≠ ∞ := by
      simpa only [Real.log_exp, coarseTrajectoryEuler] using hn
    rw [← ENNReal.ofReal_toReal hn']
    exact ENNReal.ofReal_le_ofReal he
end SqrtDiffusion.Algorithm.Execution
