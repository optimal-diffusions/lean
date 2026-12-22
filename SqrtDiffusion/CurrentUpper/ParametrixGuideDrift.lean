import SqrtDiffusion.CurrentUpper.ParametrixGuide

/-! The actual arbitrary weak solution of the bounded-force equation is also a
weak solution in the existing interval-AC-guide interface. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Algorithm SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation.OneCoin

/-- The canonical zero-extended guide derivative agrees with the original force
minus damping at almost every actual time. -/
theorem parametrixGuide_canonical_derivative {d : ℕ} {eta H C : ℝ}
    (heta : 0≤eta) (hC : 0≤C) (x : E d) (F : ℝ → E d) (hm : Measurable F)
    (hb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) :
    ∀ᵐ t : ℝ,t∈Icc (0:ℝ) H →
      intervalACDerivative H (parametrixGuide eta H x F) t=F t-eta • parametrixGuide eta H x F t := by
  filter_upwards [parametrixGuide_ae_derivative heta hC x F hm hb] with t ht htI
  unfold intervalACDerivative
  rw [indicator_of_mem htI]
  apply PiLp.ext
  intro i
  change deriv (fun u => parametrixGuide eta H x F u i) t=(F t-eta • parametrixGuide eta H x F t) i
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (ht htI)).deriv

/-- No solution identification or differentiability of the bounded force is
assumed: changing the deterministic drift on a time-null set gives the exact
existing guide weak-solution predicate with the same original driver. -/
theorem parametrix_weak_as_guide {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {eta H C : ℝ} (hH : 0≤H) (heta : 0≤eta) (hC : 0≤C)
    (x : E d) (F : ℝ → E d) (hm : Measurable F)
    (hb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) (g : ℝ → E d → E d)
    {fil : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 H (Fin d)}
    (hsol : IsWeakAdditiveSolution hH eta x (fun t z => F t-eta • z+g t z) fil Q B X) :
    IsWeakAdditiveSolution hH eta (parametrixGuide eta H x F 0)
      (intervalACReferenceDrift H eta (parametrixGuide eta H x F) g) fil Q B X := by
  let gamma := parametrixGuide eta H x F
  have hd := parametrixGuide_canonical_derivative heta hC x F hm hb
  have he : ∀ᵐ t : ℝ,t∈Icc (0:ℝ) H → ∀ z,
      F t-eta • z+g t z=intervalACReferenceDrift H eta gamma g t z := by
    filter_upwards [hd] with t ht htI z
    unfold intervalACReferenceDrift
    rw [ht htI]
    module
  refine ⟨hsol.brownian,hsol.measurable,hsol.adapted,?_,?_⟩
  · filter_upwards [hsol.drift_integrable] with omega hi
    apply hi.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    filter_upwards [he] with t ht htI
    rw [uIoc_of_le hH] at htI
    exact ht ⟨htI.1.le,htI.2⟩ _
  · filter_upwards [hsol.equation] with omega hx
    intro t
    rw [hx t,parametrixGuide_zero]
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with u hu huI
    rw [uIoc_of_le t.property.1] at huI
    exact hu ⟨huI.1.le,huI.2.trans t.property.2⟩ _

end SqrtDiffusion.CurrentUpper
