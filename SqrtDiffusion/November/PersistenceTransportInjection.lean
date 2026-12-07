import SqrtDiffusion.November.PersistenceReplicaWindow
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Monotonicity of the posterior mean in the observation, obtained by
integrating its positive covariance derivative along a line segment. -/
theorem persistence_mean_monotone (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (s : ℝ) (x y : E) :
    0≤⟪y-x,posteriorMean π₀ s y-posteriorMean π₀ s x⟫_ℝ := by
  let d := y-x
  let Z := fun t : ℝ => x+t • d
  let F := fun t : ℝ => (innerSL ℝ d) (posteriorMean π₀ s (Z t))
  have dz t : HasDerivAt Z d t := by
    simpa [Z] using ((hasDerivAt_id t).smul_const d).const_add x
  have df t : HasDerivAt F ((innerSL ℝ d) (posteriorCovariance π₀ s (Z t) d)) t :=
    (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt _ ((hasFDerivAt_posteriorMean π₀ hπ s (Z t)).comp_hasDerivAt _ (dz t))
  have inc : Monotone F := monotone_of_deriv_nonneg (fun t => (df t).differentiableAt) (fun t => by
    rw [(df t).deriv,innerSL_apply_apply,real_inner_comm]
    exact posteriorCovariance_nonneg _ _ _ _)
  have le := inc (show (0:ℝ)≤1 by norm_num)
  simpa [F,Z,d,inner_sub_right,inner_sub_left,sub_nonneg] using le

/-- The two-start estimate needed by the signed change of variables. The
perturbation is required to be Lipschitz only in the expanded start distance. -/
theorem persistence_signed_injOn (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (s : ℝ) (Y : E) {u ε : ℝ} (hu : 0≤u) (he : ε<1)
    (S : Set E) (b : E→E)
    (lip : ∀ x∈S,∀ y∈S,‖b y-b x‖≤ε*‖(y-x)+u • (posteriorMean π₀ s y-posteriorMean π₀ s x)‖) :
    S.InjOn (fun z => (z-Y)-u • (Y-posteriorMean π₀ s z)-b z) := by
  intro x hx y hy eq
  let d := y-x
  let m := posteriorMean π₀ s y-posteriorMean π₀ s x
  have mon : 0≤⟪d,m⟫_ℝ := persistence_mean_monotone π₀ hπ s x y
  have ed : d+u • m=b y-b x := by
    change (x-Y)-u • (Y-posteriorMean π₀ s x)-b x=(y-Y)-u • (Y-posteriorMean π₀ s y)-b y at eq
    calc
      _ = b y-b x+(((y-Y)-u • (Y-posteriorMean π₀ s y)-b y)-((x-Y)-u • (Y-posteriorMean π₀ s x)-b x)) := by
        dsimp [d,m];simp only [smul_sub];abel
      _ = _ := by rw [eq,sub_self,add_zero]
  have bd := lip x hx y hy
  change ‖b y-b x‖≤ε*‖d+u • m‖ at bd
  rw [←ed] at bd
  have zero : ‖d+u • m‖=0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! h
    nlinarith only [bd,mul_pos (sub_pos.mpr he) h]
  have oz := norm_eq_zero.mp zero
  have dot := congrArg (fun w => ⟪d,w⟫_ℝ) oz
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right,real_inner_self_eq_norm_sq] at dot
  have : d=0 := norm_eq_zero.mp (by nlinarith only [dot,mul_nonneg hu mon,norm_nonneg d,sq_nonneg ‖d‖])
  exact (sub_eq_zero.mp this).symm
end SqrtDiffusion.November
