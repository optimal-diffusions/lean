import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPrefix

/-! # Genuine equal-time Jeffreys and starting KL from actual mean certificates

No auxiliary exponential moment or independence hypothesis enters this step. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem coarseTrajectory_displacement_eq_sub_euler (s h : ℝ) (z x : EuclideanSpace ℝ ι) :
    channelPosteriorPairDisplacement prior s (s+3*h) z x = x-coarseTrajectoryEuler prior s h z := by
  unfold channelPosteriorPairDisplacement coarseTrajectoryEuler Tests.cachedEulerPoint
  rw [show s+3*h-s=3*h by ring]
  abel

theorem coarseTrajectory_auxiliary_kl (s h L b d1 Cstar : ℝ) (z x : EuclideanSpace ℝ ι)
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3*h ≤ Real.log 2)
    (hE : ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z (coarseTrajectoryEuler prior s h z)‖^2 ≤ 3*L)
    (hAux : ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z x‖^2 ≤ 3*L)
    (hJ0 : jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2/b))
    (hdisp : ‖channelPosteriorPairDisplacement prior s (s+3*h) z x‖ ≤
      coarseTrajectoryDelta J b h L Cstar) :
    (jeffreysDiv (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s+3*h) x)).toReal ≤
        4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L ∧
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x)).toReal ≤
        2/b+6*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L ∧
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x)).toReal ≤ 4/b ∧
    klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x) ≤ ENNReal.ofReal (4/b) := by
  have hvlo : 1 ≤ Real.exp (3*h) := Real.one_le_exp (by linarith [p.step_pos])
  have hvhi : Real.exp (3*h) ≤ 2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  let Δ := x-coarseTrajectoryEuler prior s h z
  have hx : coarseTrajectoryEuler prior s h z+Δ=x := by dsimp [Δ]; abel
  have hδ : ‖Δ‖ ≤ coarseTrajectoryDelta J b h L Cstar := by
    simpa only [coarseTrajectory_displacement_eq_sub_euler, Δ] using hdisp
  have hA : ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z
      (coarseTrajectoryEuler prior s h z+Δ)‖^2 ≤ 3*L := by rwa [hx]
  have he := Tests.equalTime_jeffreys_le_of_mean_certificates prior s (Real.exp (3*h)) L
    hvlo hvhi p.tolerance_pos.le z (coarseTrajectoryEuler prior s h z) Δ hE hA
  simp only [Real.log_exp,hx] at he
  have he' : (jeffreysDiv (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s+3*h) x)).toReal ≤
      4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L :=
    he.trans (by gcongr)
  have hJ1 : jeffreysDiv (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z))
      (Channel.posterior prior (s+3*h) x) ≤
      ENNReal.ofReal (4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L) := by
    rw [← ENNReal.ofReal_toReal (Tests.jeffreys_equalTime_ne_top prior (s+3*h) _ _)]
    exact ENNReal.ofReal_le_ofReal he'
  have hj0 : 0 ≤ 2/b := by have := p.b_pos; positivity
  have hj1 : 0 ≤ 4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L := by
    have := p.delta_nonneg; positivity
  have hk := Tests.starting_kl_le_of_jeffreys_certificates prior s (Real.exp (3*h)) L (2/b)
    (4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L) hvlo hvhi p.tolerance_pos.le
    z (coarseTrajectoryEuler prior s h z) Δ hE
    (by simpa only [Real.log_exp] using hJ0) (by simpa only [Real.log_exp,hx] using hJ1) hj0 hj1
  simp only [Real.log_exp,hx] at hk
  have hk' : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x)).toReal ≤
      2/b+6*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L := by
    have hm : 2*Real.sqrt 3*‖Δ‖*Real.sqrt L ≤
      2*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L := by gcongr
    linarith
  have hk4 : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+3*h) x)).toReal ≤ 4/b := by
    have hm := p.delta_kl_margin
    calc _ ≤ 2/b+6*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L := hk'
         _ ≤ 2/b+2*(1/b) := by linarith
         _ = 4/b := by ring
  refine ⟨he',hk',hk4,?_⟩
  rw [← ENNReal.ofReal_toReal (klDiv_posterior_pair_ne_top prior s (s+3*h) z x)]
  exact ENNReal.ofReal_le_ofReal hk4
end SqrtDiffusion.Algorithm.Execution
