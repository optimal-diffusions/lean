import SqrtDiffusion.Corrector.NovemberClippedHellinger
import SqrtDiffusion.Diffusion.CanonicalSpatialExit

/-! Spatial localization can be removed without building or taking a limit
of the reverted laws themselves. It suffices to have each stopped law,
its capped Hellinger estimate, and no-hit restriction agreement. -/

open MeasureTheory Set Filter SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped Topology
noncomputable section
namespace SqrtDiffusion.Corrector.November

theorem stopped_hellinger_of_spatial_exhaustion
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (T : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (T n)]
    (energy : Ω → ℝ) (hMeas : Measurable energy) (h0 : ∀ w, 0 ≤ energy w)
    (exit : ℕ → Set Ω) (hEx : ∀ n, MeasurableSet (exit n))
    (hEx0 : Tendsto (fun n => P.real (exit n)) atTop (𝓝 0))
    (hAgree : ∀ n, Q.restrict ({w | energy w < 1} ∩ (exit n)ᶜ) =
      (T n).restrict ({w | energy w < 1} ∩ (exit n)ᶜ))
    (hStop : ∀ n, squaredHellinger P (T n) ≤ (∫ w, min 1 (energy w) ∂P)/2) :
    squaredHellinger P Q ≤ (9/2)*(∫ w, min 1 (energy w) ∂P) := by
  let safe := {w | energy w < 1}
  let cap := fun w => min 1 (energy w)
  let m := ∫ w, cap w ∂P
  have hs : MeasurableSet safe := measurableSet_lt hMeas measurable_const
  have hm : P.real safeᶜ ≤ m := by
    have hcap : Integrable cap P := by
      refine (integrable_const (1:ℝ)).mono'
        (measurable_const.min hMeas).aestronglyMeasurable (.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (le_min zero_le_one (h0 w))]
      exact min_le_left _ _
    have hi : Integrable (safeᶜ.indicator (fun _ => (1:ℝ))) P :=
      (integrable_const 1).indicator hs.compl
    rw [← show (∫ w, safeᶜ.indicator (fun _ => (1:ℝ)) w ∂P) = P.real safeᶜ by
      rw [integral_indicator hs.compl]
      simp]
    apply integral_mono hi hcap
    intro w
    by_cases hw : w ∈ safeᶜ
    · have he : 1 ≤ energy w := le_of_not_gt hw
      rw [indicator_of_mem hw]
      exact (min_eq_left he).ge
    · rw [indicator_of_notMem hw]
      exact le_min zero_le_one (h0 w)
  have hd (n : ℕ) : squaredHellinger P Q ≤ (9/2)*m+3*P.real (exit n) := by
    have hb := SqrtDiffusion.squaredHellinger_le_three_of_restrict_eq
      P Q P (T n) (safe ∩ (exit n)ᶜ) (hs.inter (hEx n).compl) rfl (hAgree n)
    have hmass : P.real (safe ∩ (exit n)ᶜ)ᶜ ≤ m+P.real (exit n) := by
      rw [compl_inter, compl_compl]
      exact (measureReal_union_le _ _).trans (add_le_add hm le_rfl)
    linarith [hStop n]
  have hlim : Tendsto (fun n => (9/2)*m+3*P.real (exit n)) atTop (𝓝 ((9/2)*m)) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x := (9/2)*m)).add (hEx0.const_mul (3:ℝ))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hd

end SqrtDiffusion.Corrector.November
