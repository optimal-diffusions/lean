import SqrtDiffusion.CurrentUpper.CorrectorCurveMean
import SqrtDiffusion.Algorithm.IntervalACGuide

/-! Every globally AE representative of the canonical AC derivative has
the same original closed-panel primitive. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin

theorem ac_primitive_of_velocity_eq {d : ℕ} {h : ℝ} (hh : 0≤h)
    (curve v : ℝ → E d) (hAC : AbsolutelyContinuousOnInterval curve 0 h)
    (he : v=ᵐ[volume] intervalACDerivative h curve) :
    ∀ t∈Icc (0:ℝ) h,curve t=curve 0+∫ u in (0:ℝ)..t,v u := by
  intro t ht
  have H:=(intervalACExtension_eqOn h hh curve hAC ht).symm
  change curve t=curve 0+∫ u in (0:ℝ)..t,intervalACDerivative h curve u at H
  rw [H]
  congr 1
  exact intervalIntegral.integral_congr_ae (he.symm.mono (fun _ hu _ => hu))

end SqrtDiffusion.CurrentUpper
