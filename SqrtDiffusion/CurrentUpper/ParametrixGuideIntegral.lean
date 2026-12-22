import SqrtDiffusion.CurrentUpper.ParametrixWeakLaw
import SqrtDiffusion.CurrentUpper.WeakPrefix

/-! On the source interval, the guide is exactly the damped force integral;
its values are independent of the outside-time extension and later horizon. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin

/-- Exact integrating-factor formula at every closed-panel time. -/
theorem parametrixSourceGuide_integral {d : ℕ} {eta H C : ℝ}
    (hH : 0≤H) (heta : 0≤eta) (hC : 0≤C) (x : E d) (F : ℝ → E d)
    (hFm : Measurable (fun u : Icc (0:ℝ) H => F u)) (hFb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H) :
    parametrixSourceGuide eta H x F t=Real.exp (-eta*t) • (x+∫ r in (0:ℝ)..t,Real.exp (eta*r) • F r) := by
  have hm0:=measurable_parametrixForceExtension F hFm
  have hb0 : ∀ u∈Icc (0:ℝ) H,‖parametrixForceExtension H F u‖≤C := by
    intro u hu
    rw [parametrixForceExtension_eq F hu]
    exact hFb u hu
  have hAC:=parametrixGuide_absolutelyContinuous heta hC x _ hm0 hb0
  unfold parametrixSourceGuide
  rw [intervalACExtension_eqOn H hH _ hAC ht]
  unfold parametrixGuide
  apply congrArg (fun v : E d => Real.exp (-eta*t) • (x+v))
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  have hrH : r∈Icc (0:ℝ) H:=⟨hr.1,hr.2.trans ht.2⟩
  dsimp only
  rw [parametrixWeightedForce,indicator_of_mem hrH,parametrixForceExtension_eq F hrH]

/-- The same original force gives identical guide values on every prefix. -/
theorem parametrixSourceGuide_prefix {d : ℕ} {eta H u C : ℝ}
    (hH : 0≤H) (hu : u∈Icc (0:ℝ) H) (heta : 0≤eta) (hC : 0≤C) (x : E d) (F : ℝ → E d)
    (hFm : Measurable (fun v : Icc (0:ℝ) H => F v)) (hFb : ∀ v∈Icc (0:ℝ) H,‖F v‖≤C) :
    parametrixSourceGuide eta u x F u=parametrixSourceGuide eta H x F u := by
  have hm : Measurable (fun v : Icc (0:ℝ) u => F v) := hFm.comp (continuous_weakPrefixTime hu).measurable
  have hb : ∀ v∈Icc (0:ℝ) u,‖F v‖≤C := fun v hv => hFb v ⟨hv.1,hv.2.trans hu.2⟩
  rw [parametrixSourceGuide_integral hu.1 heta hC x F hm hb ⟨hu.1,le_rfl⟩,
    parametrixSourceGuide_integral hH heta hC x F hFm hFb hu]

end SqrtDiffusion.CurrentUpper
