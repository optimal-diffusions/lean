import SqrtDiffusion.Diffusion.BrownianSpatialLaw

/-! Equality transport of continuous Brownian paths preserves the actual law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {s t : ℝ}

def endpointCast (he : s=t) (w : VectorPath 0 s ι) : VectorPath 0 t ι:=he ▸ w

theorem endpointCast_apply (he : s=t) (w : VectorPath 0 s ι) (u : Icc (0:ℝ) t) :
    endpointCast he w u=w ⟨u,by simpa only [he] using u.property⟩ := by
  subst t
  rfl

theorem measurable_endpointCast (he : s=t) : Measurable (endpointCast (ι:=ι) he) := by
  subst t
  exact measurable_id

theorem endpointCast_law (he : s=t) (hs : 0≤s) (ht : 0≤t) :
    (vectorPathLaw hs ι).map (endpointCast he)=vectorPathLaw ht ι := by
  subst t
  exact Measure.map_id

end SqrtDiffusion.CurrentMatching.DDPM
