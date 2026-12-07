import SqrtDiffusion.Diffusion.ReverseSolutionPath
import Mathlib.Tactic.Module

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable {D η a b : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b)

/-- The signed standard-noise increment read on the original, increasing
clock. Its backward-time increment in the spatial equation is √(2η) times this quantity. -/
def increment (p : E × VectorPath a b ι) (s t : Icc a b) : E :=
  let z := forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab p)
  (-(p.2 t - p.2 s) - sqrt (2*η) • ∫ u in s.val..t.val, posteriorMean π₀ u (z u)-z u)

theorem physical_forward_increment (p : E × VectorPath a b ι) (s t : Icc a b) :
    let z := reverseSolutionPath π₀ hD hm hη hab p
    z t - z s = sqrt (2*η) • (p.2 t-p.2 s) +
      ∫ u in s.val..t.val, reverseDrift π₀ η u (forcingExtension hab z u) := by
  intro z
  have ds := reverseSolutionPath_equation π₀ hD hm hη hab p s
  have dt := reverseSolutionPath_equation π₀ hD hm hη hab p t
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (reverseSolutionPath_integrable π₀ hD hm hη hab p a s)
    (reverseSolutionPath_integrable π₀ hD hm hη hab p s t)
  change z t-z s=_
  dsimp only [z];rw [dt,ds,←hadd];module

/-- Backward drift on the identical physical path and interval. Equalities
hold for every continuous input, including those away from Brownian support. -/
theorem physical_backward_increment (p : E × VectorPath a b ι) (s t : Icc a b) :
    let z := reverseSolutionPath π₀ hD hm hη hab p
    let x := forcingExtension hab z
    z s-z t = sqrt (2*η) • increment π₀ hD hm hη hab p s t +
      ∫ u in s.val..t.val, (-η) • x u - (1-η) • posteriorMean π₀ u (x u) := by
  intro z x
  let m := fun u => posteriorMean π₀ u (x u)
  have cm : Continuous m := (continuous_posteriorMean_joint π₀ (memLp_prior_of_nn_moment π₀ hm)).comp
    (continuous_id.prodMk x.continuous)
  have im := cm.intervalIntegrable (μ:=volume) (s:ℝ) t
  have ix := x.continuous.intervalIntegrable (μ:=volume) (s:ℝ) t
  have hf := physical_forward_increment π₀ hD hm hη hab p s t
  change z t-z s = _ + ∫ u in s.val..t.val, (1+η) • m u - η • x u at hf
  rw [intervalIntegral.integral_sub (f:=fun r => (1+η) • m r) (g:=fun r => η • x r) (im.smul (1+η)) (ix.smul η),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul] at hf
  rw [show z s-z t = -(z t-z s) by abel,hf]
  change _=sqrt (2*η) • (-(p.2 t-p.2 s) - sqrt (2*η) • ∫ u in s.val..t.val, m u-x u) +
    ∫ u in s.val..t.val, (-η) • x u - (1-η) • m u
  rw [intervalIntegral.integral_sub im ix,intervalIntegral.integral_sub (f:=fun r => (-η) • x r) (g:=fun r => (1-η) • m r) (ix.smul (-η)) (im.smul (1-η)),
    intervalIntegral.integral_smul,intervalIntegral.integral_smul]
  simp only [smul_sub,smul_neg,smul_smul,mul_self_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) hη)]
  module

theorem increment_add (p : E × VectorPath a b ι) (s t u : Icc a b) :
    increment π₀ hD hm hη hab p s t + increment π₀ hD hm hη hab p t u =
      increment π₀ hD hm hη hab p s u := by
  let x := forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab p)
  have cs : Continuous (fun r => posteriorMean π₀ r (x r) - x r) := ((continuous_posteriorMean_joint π₀ (memLp_prior_of_nn_moment π₀ hm)).comp
    (continuous_id.prodMk x.continuous)).sub x.continuous
  have add := intervalIntegral.integral_add_adjacent_intervals
    (cs.intervalIntegrable (μ:=volume) (s:ℝ) t) (cs.intervalIntegrable (μ:=volume) (t:ℝ) u)
  change -(p.2 t-p.2 s)-sqrt (2*η) • (∫ r in s.val..t.val, posteriorMean π₀ r (x r)-x r) + (-(p.2 u-p.2 t)-sqrt (2*η) • (∫ r in t.val..u.val, posteriorMean π₀ r (x r)-x r)) = -(p.2 u-p.2 s)-sqrt (2*η) • (∫ r in s.val..u.val, posteriorMean π₀ r (x r)-x r)
  rw [←add,smul_add];abel

end SqrtDiffusion.November.CorrectedDriver
