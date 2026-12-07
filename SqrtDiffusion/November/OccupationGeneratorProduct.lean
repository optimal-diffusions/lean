import SqrtDiffusion.November.OccupationPotentialSmooth
import SqrtDiffusion.November.ForwardClippedProduct
import SqrtDiffusion.Diffusion.ReverseDriftRegularity

open MeasureTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion
open scoped ContDiff
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The spacetime generator in the canonical Euclidean basis. The first derivative
is evaluated at (1,drift), and the Hessian trace uses zero time components. -/
def occupationGenerator (π₀ : Measure E) [IsProbabilityMeasure π₀] (η ε s : ℝ) (p : ℝ × E) : ℝ :=
  let V := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
  let e := fun i : ι ↦ ((0 : ℝ),(EuclideanSpace.basisFun ι ℝ) i)
  fderiv ℝ V p (1,reverseDrift π₀ η p.1 p.2)+η*∑ i, fderiv ℝ (fderiv ℝ V) p (e i) (e i)

theorem continuous_occupationGenerator (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η ε s : ℝ) : Continuous (occupationGenerator π₀ η ε s) := by
  let V := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
  have hV : ContDiff ℝ ∞ V := occupation_contDiff_potential π₀ h₂ ε s
  have h1 := hV.fderiv_right (m := ∞) (by simp)
  have h2 := h1.continuous_fderiv (by simp)
  exact (h1.continuous.clm_apply (continuous_const.prodMk (continuous_reverseDrift_joint π₀ h₂ η))).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (h2.clm_apply continuous_const).clm_apply continuous_const))

/-- Translate the concrete finite-variation weight from elapsed to manuscript time. -/
theorem occupationWeight_elapsed (F : ℝ → ℝ) (a t rate q : ℝ) :
    occupationWeight (fun v ↦ F (a+v)) rate q (t-a) =
      exp (min (rate*(∫ u in a..t, F u)) (2*q)) := by
  simp only [occupationWeight,intervalIntegral.integral_comp_add_left, add_zero,add_sub_cancel]

/-- On every continuous path, define the compensated process using the actual
spacetime generator. No pathwise Itô or finite-variation premise is used here. -/
theorem occupation_generator_product (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η ε s a rate q : ℝ) (hr : 0≤rate) (Z : C(ℝ,E)) (x y : ℝ) :
    let state := fun u ↦ (a+u,Z (a+u))
    let F := fun u ↦ sqrt (covarianceEnergy π₀ (state u).1 (state u).2)
    let W := occupationWeight F rate q
    let w := occupationSpeed F rate q
    let V := fun u ↦ occupationPotential π₀ ε s (state u).1 (state u).2
    let D := fun u ↦ occupationGenerator π₀ η ε s (state u)
    let M := fun u ↦ V u-(∫ v in 0..u, D v)
    W y*V y-W x*V x = (∫ u in x..y, W u*D u+w u*V u)+
      (W y*M y-W x*M x-(∫ u in x..y, w u*M u)) := by
  intro state F W w V D M
  have c : Continuous state := (continuous_const.add continuous_id).prodMk (Z.continuous.comp (continuous_const.add continuous_id))
  have cf : Continuous F := (occupation_continuous_F π₀ h₂).comp c
  have cv : Continuous V := (occupation_contDiff_potential π₀ h₂ ε s).continuous.comp c
  have cd : Continuous D := (continuous_occupationGenerator π₀ h₂ η ε s).comp c
  let L := fun u ↦ ∫ v in 0..u, D v
  have cL : Continuous L := (intervalIntegral.differentiable_integral_of_continuous cd).continuous
  have hd u : HasDerivAt L (D u) u := intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable _ _)
    cd.aestronglyMeasurable.stronglyMeasurableAtFilter cd.continuousAt
  exact forward_clipped_product F cf (fun _ ↦ sqrt_nonneg _) rate q hr x y V L D M cL.continuousOn
    (fun u _ ↦ (hd u).hasDerivWithinAt) (cd.intervalIntegrable _ _) (cv.sub cL).continuousOn
    (fun u _ ↦ by dsimp only [M,L]; ring)

end SqrtDiffusion.November
