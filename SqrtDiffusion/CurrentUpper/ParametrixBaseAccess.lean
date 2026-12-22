import SqrtDiffusion.CurrentUpper.ParametrixBaseEndpoint
import SqrtDiffusion.CurrentUpper.ParametrixGuideIntegral
import SqrtDiffusion.CurrentUpper.ParametrixIntervalAccess

/-! Gaussian access from the ORIGINAL unperturbed weak base process: all
closed-panel marginals and their genuine means, with interval-only program
congruence. No outside-time means are requested. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin

section Base
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {eta H C : ℝ} (hH : 0≤H) (heta : 0<eta) (hC : 0≤C)
variable (x : E d) (F : ℝ → E d) (hFm : Measurable (fun u : Icc (0:ℝ) H => F u))
variable (hFb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C)
variable {fil : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B X : Ω → VectorPath 0 H (Fin d)}
variable (hsol : IsWeakAdditiveSolution hH eta x (fun t z => F t-eta • z) fil Q B X)
include heta hC hFm hFb hsol

/-- Every actual closed-panel base marginal is the corresponding Gaussian
reference law, including time zero and the terminal endpoint. -/
theorem parametrix_base_marginal_law (u : Icc (0:ℝ) H) :
    Q.map (fun omega => X omega u)=referenceLaw d eta eta (parametrixSourceGuide eta H x F) 0 u x := by
  have hm : Measurable (fun v : Icc (0:ℝ) (u:ℝ) => F v) :=
    hFm.comp (continuous_weakPrefixTime u.property).measurable
  have hb : ∀ v∈Icc (0:ℝ) (u:ℝ),‖F v‖≤C := fun v hv => hFb v ⟨hv.1,hv.2.trans u.property.2⟩
  have hsmall:=weakSolution_prefix hH u.property x (fun t z => F t-eta • z) hsol
  have hLaw:=parametrix_base_endpoint_law u.property.1 heta hC x F hm hb hsmall
  have hGamma:=parametrixSourceGuide_prefix hH u.property heta.le hC x F hFm hFb
  have h0small : parametrixSourceGuide eta (u:ℝ) x F 0=x := by
    simp only [parametrixSourceGuide,SqrtDiffusion.Algorithm.intervalACExtension_zero,parametrixGuide_zero]
  have h0large : parametrixSourceGuide eta H x F 0=x := by
    simp only [parametrixSourceGuide,SqrtDiffusion.Algorithm.intervalACExtension_zero,parametrixGuide_zero]
  calc
    _=referenceLaw d eta eta (parametrixSourceGuide eta (u:ℝ) x F) 0 u x := hLaw
    _=_ := by
      unfold referenceLaw
      congr 1
      funext g
      unfold referenceDraw referenceMean
      rw [hGamma,h0small,h0large]

/-- The guide is the genuine first moment of the original base process at
EVERY source time, rather than a value read from an outside-time extension. -/
theorem parametrix_base_mean (u : Icc (0:ℝ) H) :
    Integrable (fun omega => X omega u) Q ∧
      (∫ omega,X omega u ∂Q)=parametrixSourceGuide eta H x F u := by
  have hm : Measurable (fun omega => X omega u) := (ContinuousMap.measurable_eval u).comp hsol.measurable
  have hLaw:=parametrix_base_marginal_law hH heta hC x F hFm hFb hsol u
  have hi : Integrable id (Q.map (fun omega => X omega u)) := by
    rw [hLaw]
    exact integrable_reference_identity d eta eta _ 0 u x
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).1 hi,?_⟩
  have he:=integral_map hm.aemeasurable (aestronglyMeasurable_id : AEStronglyMeasurable (id : E d → E d) (Q.map (fun omega => X omega u)))
  change (∫ y,id y ∂Q.map (fun omega => X omega u))=(∫ omega,X omega u ∂Q) at he
  rw [← he,hLaw]
  have h0 : parametrixSourceGuide eta H x F 0=x := by
    simp only [parametrixSourceGuide,SqrtDiffusion.Algorithm.intervalACExtension_zero,parametrixGuide_zero]
  simpa only [h0,id_eq] using initial_reference_mean d eta eta (parametrixSourceGuide eta H x F) u

end Base

/-- Only actual source times have requested mean values. Outside the source
interval the extension is arbitrary and never read by the program. -/
def parametrixBaseMean {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (Q : Measure Ω) (X : Ω → VectorPath 0 H (Fin d)) (t : ℝ) : E d :=
  if ht : t∈Icc (0:ℝ) H then ∫ omega,X omega ⟨t,ht⟩ ∂Q else 0

/-- Exact source access statement: the same n-call program reads only the
original unperturbed weak base process's means on [0,H]. -/
theorem parametrixProgram_from_weak_base_means {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {eta H C : ℝ} (hH : 0≤H) (heta : 0<eta) (hC : 0≤C)
    (x : E d) (F : ℝ → E d) (hFm : Measurable (fun u : Icc (0:ℝ) H => F u))
    (hFb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C)
    {fil : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 H (Fin d)}
    (hsol : IsWeakAdditiveSolution hH eta x (fun t z => F t-eta • z) fil Q B X)
    (n : ℕ) (q : Seed d n) :
    parametrixProgram d n eta eta H (parametrixSourceGuide eta H x F) q=
      parametrixProgram d n eta eta H (parametrixBaseMean Q X) q := by
  apply parametrixProgram_congr_interval d n eta eta H hH
  intro t ht
  rw [parametrixBaseMean,dite_eq_left ht]
  exact (parametrix_base_mean hH heta hC x F hFm hFb hsol ⟨t,ht⟩).2.symm

end SqrtDiffusion.CurrentUpper
