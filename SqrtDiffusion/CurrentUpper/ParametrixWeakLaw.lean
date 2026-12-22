import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import SqrtDiffusion.CurrentUpper.ParametrixPhysical
import SqrtDiffusion.CurrentUpper.ParametrixSourceData

/-! The sharp physical sampler approximates the endpoint of every original
bounded-force weak solution. Only original relative Borel data are assumed. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open scoped ENNReal

/-- The actual physical output, packaged with its proved probability property. -/
def parametrixOutputProbability (d n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha H : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) : ProbabilityMeasure (E d) :=
  ⟨outputLaw d n f eta alpha H gamma,isProbabilityMeasure_outputLaw d n f hf eta alpha H gamma hg⟩

/-- The original weak endpoint; no default is assigned to an exceptional path. -/
def parametrixWeakEndpoint {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {eta H : ℝ} {hH : 0≤H} {x : E d} {drift : ℝ → E d → E d}
    {fil : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 H (Fin d)}
    (hsol : IsWeakAdditiveSolution hH eta x drift fil Q B X) : ProbabilityMeasure (E d) := by
  let : IsProbabilityMeasure Q := hsol.brownian.probability
  exact ⟨Q.map (fun omega => X omega ⟨H,hH,le_rfl⟩),
    (Measure.isProbabilityMeasure_map_iff ((ContinuousMap.measurable_eval _).comp hsol.measurable).aemeasurable).mpr inferInstance⟩

/-- The guide used by the source program agrees with the reference mean on the
whole actual panel, and is extended continuously for the existing implementation. -/
def parametrixSourceGuide {d : ℕ} (eta H : ℝ) (x : E d) (F : ℝ → E d) : ℝ → E d :=
  intervalACExtension H (parametrixGuide eta H x (parametrixForceExtension H F))

theorem continuous_parametrixSourceGuide {d : ℕ} {eta H C : ℝ}
    (hH : 0≤H) (heta : 0≤eta) (hC : 0≤C) (x : E d) (F : ℝ → E d)
    (hm : Measurable (fun u : Icc (0:ℝ) H => F u))
    (hb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) : Continuous (parametrixSourceGuide eta H x F) := by
  have hm0 := measurable_parametrixForceExtension F hm
  have hb0 : ∀ u∈Icc (0:ℝ) H,‖parametrixForceExtension H F u‖≤C := by
    intro u hu; rw [parametrixForceExtension_eq F hu]; exact hb u hu
  exact continuous_intervalACExtension H hH _ (parametrixGuide_absolutelyContinuous heta hC x _ hm0 hb0)

/-- The source TV conclusion for any original filtered weak solution. No target
law identity, density, derivative of F, or Girsanov comparison is an assumption. -/
theorem parametrix_arbitrary_weak_tv {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {eta H C R : ℝ} (hH : 0<H) (heta : 0<eta) (hC : 0≤C) (hR : 0≤R)
    (x : E d) (F : ℝ → E d) (hFm : Measurable (fun u : Icc (0:ℝ) H => F u))
    (hFb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) (g : ℝ → E d → E d)
    (hgm : Measurable (fun p : Icc (0:ℝ) H × E d => g p.1 p.2))
    (hgb : ∀ (u : Icc (0:ℝ) H) z,‖g u z‖≤R)
    {fil : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 H (Fin d)}
    (hsol : IsWeakAdditiveSolution hH.le eta x (fun t z => F t-eta • z+g t z) fil Q B X)
    (n : ℕ) (hn : 1≤n) (hbudget : R^2*H/eta*((n:ℝ)+1)≤1/128) :
    let gamma := parametrixSourceGuide eta H x F
    let hg : Measurable gamma := (continuous_parametrixSourceGuide hH.le heta.le hC x F hFm hFb).measurable
    let gExt := intervalDriftExtension (h := H) g
    let hgExt : Measurable (Function.uncurry gExt) := measurable_intervalDriftExtension g hgm
    totalVariationDistance (parametrixWeakEndpoint hsol : Measure (E d))
      (parametrixOutputProbability d n gExt hgExt eta eta H gamma hg : Measure (E d))≤(1/2:ℝ)^(n+1) := by
  intro gamma hg gExt hgExt
  let F0 := parametrixForceExtension H F
  let base := parametrixGuide eta H x F0
  have hF0m := measurable_parametrixForceExtension F hFm
  have hF0b : ∀ u∈Icc (0:ℝ) H,‖F0 u‖≤C := by
    intro u hu
    change ‖parametrixForceExtension H F u‖≤C
    rw [parametrixForceExtension_eq F hu]
    exact hFb u hu
  have hAC := parametrixGuide_absolutelyContinuous heta.le hC x F0 hF0m hF0b
  have hsol0 := parametrix_weak_force_extension hH.le x F g hsol
  have hsolG := parametrix_weak_as_guide hH.le heta.le hC x F0 hF0m hF0b g hsol0
  have hlaw := endpointLaw_eq_intervalACTarget heta.le hH.le eta R heta hR base hAC g hgm hgb hsolG
  have hbound := parametrix_physical_target_tv heta heta.le hH hR gamma gExt hg hgExt
    (parametrix_drift_extension_bound hR g hgb) n hn hbudget
  let : IsProbabilityMeasure Q := hsol.brownian.probability
  let : IsProbabilityMeasure (Q.map (fun omega => X omega ⟨H,hH.le,le_rfl⟩)) :=
    (Measure.isProbabilityMeasure_map_iff ((ContinuousMap.measurable_eval _).comp hsol.measurable).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (outputLaw d n gExt eta eta H gamma) :=
    isProbabilityMeasure_outputLaw d n gExt hgExt eta eta H gamma hg
  dsimp only at hlaw hbound
  change totalVariationDistance (Q.map (fun omega => X omega ⟨H,hH.le,le_rfl⟩))
    (outputLaw d n gExt eta eta H gamma)≤_
  dsimp only [gamma,parametrixSourceGuide,base,F0,gExt] at hbound hlaw ⊢
  simpa only [← hlaw] using hbound

end SqrtDiffusion.CurrentUpper
