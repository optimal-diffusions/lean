import SqrtDiffusion.CurrentUpper.ParametrixGuideDrift

/-! Relative Borel source data are extended measurably without changing any
actual closed-panel drift value or the original weak solution. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Algorithm SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation.OneCoin SqrtDiffusion.Diffusion.ProgressiveAverage

/-- The source force is only read on its original time interval. -/
def parametrixForceExtension {d : ℕ} (H : ℝ) (F : ℝ → E d) (u : ℝ) : E d :=
  intervalDriftExtension (h := H) (fun t (_ : E d) => F t) u 0

theorem parametrixForceExtension_eq {d : ℕ} {H : ℝ} (F : ℝ → E d)
    {u : ℝ} (hu : u∈Icc (0:ℝ) H) : parametrixForceExtension H F u=F u :=
  intervalDriftExtension_of_mem (fun t (_ : E d) => F t) ⟨u,hu⟩ 0

theorem measurable_parametrixForceExtension {d : ℕ} {H : ℝ} (F : ℝ → E d)
    (hm : Measurable (fun u : Icc (0:ℝ) H => F u)) : Measurable (parametrixForceExtension H F) := by
  exact (measurable_intervalDriftExtension (fun t (_ : E d) => F t) (hm.comp measurable_fst)).comp
    (measurable_id.prodMk measurable_const)

/-- The genuine global bound is inherited by zero extension, with no control
required for the original source field outside the panel. -/
theorem parametrix_drift_extension_bound {d : ℕ} {H R : ℝ} (hR : 0≤R)
    (g : ℝ → E d → E d) (hb : ∀ (u : Icc (0:ℝ) H) z,‖g u z‖≤R) :
    ∀ u z,‖intervalDriftExtension (h := H) g u z‖≤R := by
  intro u z
  by_cases hu : u∈Icc (0:ℝ) H
  · rw [intervalDriftExtension_of_mem g ⟨u,hu⟩]
    exact hb ⟨u,hu⟩ z
  · simp only [intervalDriftExtension,intervalZero,hu,dite_false,norm_zero]
    exact hR

/-- Force extension changes no original weak-solution data. -/
theorem parametrix_weak_force_extension {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {eta H : ℝ} (hH : 0≤H) (x : E d) (F : ℝ → E d) (g : ℝ → E d → E d)
    {fil : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 H (Fin d)}
    (hsol : IsWeakAdditiveSolution hH eta x (fun t z => F t-eta • z+g t z) fil Q B X) :
    IsWeakAdditiveSolution hH eta x
      (fun t z => parametrixForceExtension H F t-eta • z+g t z) fil Q B X := by
  refine ⟨hsol.brownian,hsol.measurable,hsol.adapted,?_,?_⟩
  · filter_upwards [hsol.drift_integrable] with omega hi
    apply hi.congr
    intro u hu
    rw [uIoc_of_le hH] at hu
    dsimp only
    rw [parametrixForceExtension_eq F ⟨hu.1.le,hu.2⟩]
  · filter_upwards [hsol.equation] with omega hx
    intro t
    rw [hx t]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    dsimp only
    rw [parametrixForceExtension_eq F ⟨hu.1,hu.2.trans t.property.2⟩]

end SqrtDiffusion.CurrentUpper
