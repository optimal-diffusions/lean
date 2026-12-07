import SqrtDiffusion.Posterior.RealTimeExpMomentRecentering
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Jensen scaling of the exponential moment bound

`E exp(θΘ) ≤ e^K` implies `E exp((θ/ν)Θ) ≤ e^{K/ν}` for every `ν ≥ 1` (concavity of `t ↦ t^{1/ν}`).
Exponent and level are divided by the same factor.  This is what absorbs a level `K = c·d₁` larger than
the level `16 d₁` of the chain into the exponent. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

theorem PosteriorExpMoment.jensen_scale {u : ℝ} {x : EuclideanSpace ℝ ι} {θ K ν : ℝ}
    (h : PosteriorExpMoment prior u x θ K) (hθ : 0 ≤ θ) (hν : 1 ≤ ν) :
    PosteriorExpMoment prior u x (θ / ν) (K / ν) := by
  have hν0 : 0 < ν := by linarith
  set Θ := channelExpMomentStatistic prior u x with hΘ
  have hΘ0 : ∀ y, 0 ≤ Θ y := channelExpMomentStatistic_nonneg u x
  have hmeas : Measurable Θ := measurable_channelExpMomentStatistic u x
  have hp : 1 / ν ≤ 1 := by rw [div_le_one hν0]; exact hν
  have hrw : ∀ y, Real.exp (θ / ν * Θ y) = (Real.exp (θ * Θ y)) ^ (1 / ν) := by
    intro y
    rw [← Real.exp_mul]; congr 1; ring
  have hle : ∀ y, Real.exp (θ / ν * Θ y) ≤ Real.exp (θ * Θ y) := by
    intro y
    apply Real.exp_le_exp.mpr
    have : θ / ν ≤ θ := div_le_self hθ hν
    exact mul_le_mul_of_nonneg_right this (hΘ0 y)
  have hint : Integrable (fun y => Real.exp (θ / ν * Θ y)) (Channel.posterior prior u x) :=
    h.1.mono' ((hmeas.const_mul _).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hle y)
  refine ⟨hint, ?_⟩
  have hconc : ConcaveOn ℝ (Set.Ici (0:ℝ)) (fun t : ℝ => t ^ (1 / ν)) :=
    Real.concaveOn_rpow (by positivity) hp
  have hcont : ContinuousOn (fun t : ℝ => t ^ (1 / ν)) (Set.Ici 0) :=
    ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr (by positivity))
  have hint' : Integrable (fun y => (Real.exp (θ * Θ y)) ^ (1 / ν)) (Channel.posterior prior u x) := by
    simpa only [hrw] using hint
  have hj := hconc.le_map_integral (μ := Channel.posterior prior u x)
    (f := fun y => Real.exp (θ * Θ y)) hcont
    isClosed_Ici (Filter.Eventually.of_forall fun y => Set.mem_Ici.mpr (Real.exp_nonneg _))
    h.1 hint'
  have h2 : (∫ y, Real.exp (θ * Θ y) ∂Channel.posterior prior u x) ^ (1 / ν) ≤
      (Real.exp K) ^ (1 / ν) :=
    Real.rpow_le_rpow (integral_nonneg fun _ => Real.exp_nonneg _) h.2 (by positivity)
  rw [← Real.exp_mul] at h2
  have e1 : (∫ y, Real.exp (θ / ν * Θ y) ∂Channel.posterior prior u x) =
      ∫ y, (Real.exp (θ * Θ y)) ^ (1 / ν) ∂Channel.posterior prior u x := by
    congr 1; funext y; exact hrw y
  rw [e1]
  have e2 : Real.exp (K * (1 / ν)) = Real.exp (K / ν) := by congr 1; ring
  calc _ ≤ _ := hj
    _ ≤ _ := h2
    _ = _ := e2

end SqrtDiffusion.Posterior
