import SqrtDiffusion.CurrentMatching.ExactPosteriorPower

/-! Every coordinate of the actual finite posterior power retains the
original joint almost-sure support promise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.ExactPosteriorPair
variable {H U : Type*} [MeasurableSpace H] [MeasurableSpace U] [Nonempty U] [StandardBorelSpace U]

theorem power_ae_all (ρ : Measure H) [SFinite ρ] (κ : Kernel H U) [IsMarkovKernel κ]
    (J : ℕ) (P : H × U → Prop) (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ p ∂ρ.compProd κ, P p) :
    ∀ᵐ p ∂ρ.compProd (powerKernel κ J), ∀ i, P (p.1,p.2 i) := by
  rw [ae_all_iff]
  intro i
  let f : H × (Fin J → U) → H × U := Prod.map id (fun u : Fin J → U => u i)
  have hf : Measurable f := measurable_id.prodMap (measurable_pi_apply i)
  have hm : (ρ.compProd (powerKernel κ J)).map f = ρ.compProd κ := by
    rw [← Measure.compProd_map (measurable_pi_apply i),powerKernel_eval]
  rw [← hm] at h
  exact (ae_map_iff hf.aemeasurable hP).mp h

end SqrtDiffusion.CurrentMatching.ExactPosteriorPair
