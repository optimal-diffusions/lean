import SqrtDiffusion.Diffusion.ForcedReverseComparison
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Derived bounded-input Lipschitz control and full sup-norm continuity -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped ENNReal NNReal Topology
variable {ι : Type*} [Fintype ι]

 theorem centeredGrowthBound_add_eq (eta D : ℝ)
    (b T W : ℝ) (x : EuclideanSpace ℝ ι) :
    centeredGrowthBound eta b D T x W + (1+W) =
      (‖x‖+(1+W))*Real.exp (reverseGrowthConstant eta b D*T) :=
  gronwallBound_mul_add _ _ _ _

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hab : a ≤ b)

 theorem forcedReversePath_bounded_inputs {M : ℝ}
    (p : EuclideanSpace ℝ ι × ForcingPath a b (EuclideanSpace ℝ ι))
    (hx : ‖p.1‖ ≤ M) (hw : ‖p.2‖ ≤ M) :
    ‖forcedReversePath prior hD hm heta hab p‖ ≤
      (3*M+1)*Real.exp (reverseGrowthConstant eta b D*(b-a)) := by
  have h := forcedReversePath_norm_le prior hD hm heta hab p
  have heq := centeredGrowthBound_add_eq eta D b (b-a) (2*‖p.2‖) p.1
  have he := Real.exp_pos (reverseGrowthConstant eta b D*(b-a))
  nlinarith

 theorem exists_forcedReversePath_lipschitzOn (M : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (forcedReversePath prior hD hm heta hab)
      (Metric.closedBall 0 M) := by
  let H := (3*M+1)*Real.exp (reverseGrowthConstant eta b D*(b-a))
  obtain ⟨K,hK⟩ := exists_reverseDrift_uniform_lipschitz prior
    (memLp_prior_of_nn_moment prior hm) eta a b H
  let L : ℝ≥0 := ⟨3*Real.exp (K*(b-a)), by positivity⟩
  refine ⟨L, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro p hp q hq
  have hp' : ‖p‖ ≤ M := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp
  have hq' : ‖q‖ ≤ M := by simpa only [Metric.mem_closedBall,dist_zero_right] using hq
  have hxp := (norm_fst_le p).trans hp'
  have hwp := (norm_snd_le p).trans hp'
  have hxq := (norm_fst_le q).trans hq'
  have hwq := (norm_snd_le q).trans hq'
  have hcomp := (forcedReversePath_isSolution prior hD hm heta hab p).norm_sub_le prior
    (memLp_prior_of_nn_moment prior hm) (forcedReversePath_isSolution prior hD hm heta hab q)
    (forcedReversePath_bounded_inputs prior hD hm heta hab p hxp hwp)
    (forcedReversePath_bounded_inputs prior hD hm heta hab q hxq hwq) K hK
  refine hcomp.trans ?_
  have hdx : ‖p.1-q.1‖ ≤ ‖p-q‖ := norm_fst_le (p-q)
  have hdw : ‖p.2-q.2‖ ≤ ‖p-q‖ := norm_snd_le (p-q)
  change (‖p.1-q.1‖+2*‖p.2-q.2‖)*Real.exp (K*(b-a)) ≤
    (3*Real.exp (K*(b-a)))*‖p-q‖
  nlinarith [Real.exp_pos ((K:ℝ)*(b-a))]

 theorem continuous_forcedReversePath :
    Continuous (forcedReversePath prior hD hm heta hab) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨L,hL⟩ := exists_forcedReversePath_lipschitzOn prior hD hm heta hab (‖p‖+1)
  have hp : p ∈ Metric.ball 0 (‖p‖+1) := by simp only [Metric.mem_ball,dist_zero_right]; linarith
  exact (hL.continuousOn p (Metric.ball_subset_closedBall hp)).continuousAt
    (Metric.closedBall_mem_nhds_of_mem hp)

 theorem measurable_forcedReversePath :
    Measurable (forcedReversePath prior hD hm heta hab) :=
  (continuous_forcedReversePath prior hD hm heta hab).measurable

 theorem continuous_forcedReversePath_eval (t : Icc a b) :
    Continuous (fun p => forcedReversePath prior hD hm heta hab p t) := by
  exact (continuous_eval_const t).comp (continuous_forcedReversePath prior hD hm heta hab)

 theorem measurable_forcedReversePath_eval (t : Icc a b) :
    Measurable (fun p => forcedReversePath prior hD hm heta hab p t) :=
  (continuous_forcedReversePath_eval prior hD hm heta hab t).measurable

end SqrtDiffusion.Diffusion
