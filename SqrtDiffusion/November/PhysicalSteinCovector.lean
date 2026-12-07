import SqrtDiffusion.November.FrozenOccupationStein
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Real
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem measurable_posteriorSteinVector (prior : Measure E) [IsProbabilityMeasure prior] :
    Measurable (fun p : ℝ × E ↦ posteriorSteinVector prior p.1 p.2) :=
  measurable_posterior_integral prior ((measurable_posteriorTimeScore prior).smul
    (measurable_posteriorFluctuation prior))

/-- The first inequality in eq. occupation-stein for the actual Stein vector.
This is Cauchy–Schwarz in the conditional posterior L² space. -/
theorem posterior_stein_directional_sq (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (z w : E) :
    ⟪w,posteriorSteinVector prior u z⟫_ℝ^2 ≤
      ⟪posteriorCovariance prior u z w,w⟫_ℝ * posteriorFisherInformation prior u z := by
  let ν := posterior prior u z
  let f := fun x ↦ ⟪w,posteriorFluctuation prior u z x⟫_ℝ
  let g := posteriorTimeScore prior u z
  have hf : MemLp f 2 ν := (memLp_posteriorFluctuation prior u z 2).const_inner w
  have hg : MemLp g 2 ν := memLp_posteriorTimeScore prior u z
  have rep {a c : E → ℝ} (ia : MemLp a 2 ν) (ic : MemLp c 2 ν) :
      ⟪ia.toLp a,ic.toLp c⟫_ℝ = ∫ x, a x * c x ∂ν := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ia.coeFn_toLp,ic.coeFn_toLp] with x ha hc
    rw [ha,hc,Real.inner_apply]
  have cs := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [rep hf hg,rep hf hf,rep hg hg] at cs
  rw [←posteriorSteinCoordinate_eq_inner,posteriorCovariance_inner_eq_integral prior u z h₂]
  simpa only [posteriorSteinCoordinate,posteriorFisherInformation,pow_two,f,g,ν,posteriorFluctuation] using cs

end SqrtDiffusion.November
