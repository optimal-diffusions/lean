import SqrtDiffusion.November.PersistenceFlowVolume
import SqrtDiffusion.November.PersistenceLowChargeMass
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Uniform quadratic Taylor control of the physical posterior mean on a
compact cylinder, with expansion centered at an arbitrary point of its ball. -/
theorem persistence_cylinder_taylor (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (a b R : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ t∈Icc a b, ∀ x∈Metric.closedBall (0:E) R,
      ∀ y∈Metric.closedBall (0:E) R,
      ‖posteriorMean π₀ t y-posteriorMean π₀ t x-posteriorCovariance π₀ t x (y-x)‖≤K*‖y-x‖^2 := by
  let B := Metric.closedBall (0:E) R
  let S := Icc a b ×ˢ B
  let C := fun q : ℝ×E => posteriorCovariance π₀ q.1 q.2
  have cv : Convex ℝ S := (convex_Icc a b).prod (convex_closedBall _ _)
  have cp : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K,lip⟩ := (occupation_contDiff_covariance π₀ hπ).contDiffOn.exists_lipschitzOnWith (by simp) cv cp
  refine ⟨K,K.coe_nonneg,?_⟩
  intro t ht x hx y hy
  let S' := B ∩ Metric.closedBall x ‖y-x‖
  have d (w : E) (_ : w∈S') := (hasFDerivAt_posteriorMean π₀ hπ t w).hasFDerivWithinAt (s:=S')
  have bd (w : E) (hw : w∈S') : ‖posteriorCovariance π₀ t w-posteriorCovariance π₀ t x‖≤(K:ℝ)*‖y-x‖ := by
    have wb := lip.dist_le_mul (x:=(t,w)) (y:=(t,x)) ⟨ht,hw.1⟩ ⟨ht,hx⟩
    have wr : dist w x ≤ ‖y-x‖ := hw.2
    simpa only [Prod.dist_eq,dist_self, max_eq_right dist_nonneg,dist_eq_norm] using
      wb.trans (mul_le_mul_of_nonneg_left (show dist (t,w) (t,x)≤‖y-x‖ by simpa using wr) K.2)
  have insx : x∈S' := ⟨hx,Metric.mem_closedBall_self (norm_nonneg _)⟩
  have insy : y∈S' := ⟨hy,by simp [Metric.mem_closedBall,dist_eq_norm]⟩
  have h := ((convex_closedBall (0:E) R).inter (convex_closedBall x ‖y-x‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    d bd insx insy
  simpa only [pow_two,mul_assoc] using h

theorem persistence_flow_initial (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (z : E) : startFlow π₀ hD hm s H hH z 0=z := by
  dsimp only [startFlow]
  rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith⟩)]
  exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (z,0)

/-- A compact cylinder contains every nearby actual trajectory for every time. -/
theorem persistence_flow_cylinder (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (z : E) :
    ∃ R : ℝ, ∀ y∈Metric.closedBall z 1, ∀ t∈Icc 0 H,
      startFlow π₀ hD hm s H hH y t∈Metric.closedBall (0:E) R := by
  obtain ⟨R,bd⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a:=0) (b:=H))).bddAbove_image
    (continuous_startFlow_pair π₀ hD hm s H hH).norm.continuousOn
  exact ⟨R, fun y hy t ht => by simpa only [Metric.mem_closedBall,dist_zero_right] using bd ⟨(y,t),⟨hy,ht⟩,rfl⟩⟩

end SqrtDiffusion.November
