import SqrtDiffusion.Posterior.DirectComputedHull.Guards
import SqrtDiffusion.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.Posterior.DirectComputedHull.Startup
import SqrtDiffusion.Posterior.DirectComputedHull.Fine

/-!
# Packaged computed-neighborhood bounds at the direct coarse parameter scale (T5 item 3, part 12)

`lem:computed-neighborhood`, direct coarse construction, with the guards `hc`, `heps` discharged from the
constants-only structure `CoarseTrajectoryScale` and the cache margin `h² E_c² ≤ b^{-3}`:

* the filled ellipse `E_ρ(I_q)` lies in the derived open domain, the continuation `ζ̂` is holomorphic there;
* `ζ` is `AnalyticOnBernsteinEllipse` with bound `2 √(128 C(2) Q (12 L))`;
* `|C_u(Z_u)|_F ≤ 632 · 12 L` and `∫ ‖Ĥ_u - 1‖² ≤ 64 C(2) Q` on the ellipse;
* real times: `eq:exp-moment` at the computed candidate (given the displacement bound of the hull part).

Inputs that stay explicit: the computed tests `hT` (`PositiveTrajectoryTested` at the computed auxiliary
points with `(12 L, 16 d1, Q, δ)`, `δ ≤ coarseTrajectoryDelta`), the cache error `‖m̂ - m_s(z)‖ ≤ E_c` with the
margin `h² E_c² ≤ b^{-3}`, and `32 ≤ C_*`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion

namespace Parameters.CoarseTrajectoryScale

variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem computed_three_h_le_log_two : 3 * h ≤ Real.log 2 := by
  have hb := p.b_pos
  have hbig := p.computed_big
  have hh := p.step_pos
  have h2 := p.step_square_plain
  have hb4 : 1 / b ^ 5 ≤ 1 / 10000 := by
    have : (10000 : ℝ) ≤ b ^ 5 := by
      have : b ≤ b ^ 5 := le_self_pow₀ p.large.le (by norm_num)
      linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hsq : h ^ 2 ≤ 1 / 10000 := h2.trans hb4
  have : h ≤ 1 / 100 := by nlinarith
  have := Real.log_two_gt_d9
  linarith

end Parameters.CoarseTrajectoryScale

namespace Posterior

variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

open Predictor Parameters

/-- **Computed neighborhood of the direct coarse candidate at the parameter scale.** -/
theorem directComputed_neighborhood_of_scale {J : ℕ} {b d1 h L Cstar : ℝ}
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (hJ : J ≠ 0) {ρ : ℝ} (hC : 32 ≤ Cstar)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (q : Fin J) {s : ℝ}
    {z mhat : EuclideanSpace ℝ ι} {d : Fin J → Fin J → EuclideanSpace ℝ ι} {δ Ec : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) :
    (IsOpen (directComputedOpen prior J s h Cstar ρ z mhat d q) ∧
      panelEllipse (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ) ρ ⊆
        directComputedOpen prior J s h Cstar ρ z mhat d q ∧
      DifferentiableOn ℂ (directComputedFieldHat prior J s h Cstar ρ z mhat d q)
        (directComputedOpen prior J s h Cstar ρ z mhat d q)) ∧
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b * (12 * L)))
      (directComputedField prior J s h Cstar ρ z mhat d q) ∧
    (∀ u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
        (directCoarseEndpoint J s h q.succ) ρ,
      complexFrobeniusNorm (directComputedCovarianceField prior J s h Cstar ρ z mhat d q u) ≤
        632 * (12 * L)) := by
  have hh := p.step_pos
  have h3 := p.computed_three_h_le_log_two
  have hc := p.computed_tilt_guard hδ0 hδ hEc
  have heps := p.computed_epsilon_sq_guard hδ0 hδ hEc
  refine ⟨directComputed_holomorphic_neighborhood prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ'
      hT hmhat hc, ?_, fun u hu => ?_⟩
  · exact analyticOnBernsteinEllipse_directComputedField prior hJ q hh h3 hρ hρ' hC hT hmhat hc heps
  · exact directComputedCovarianceField_norm_le prior hJ q hh h3 hρ hρ' hC hT hmhat hc hu

/-- `L²` bound of the likelihood `Ĥ_u` on the ellipse at the parameter scale. -/
theorem directComputed_likelihood_l2_of_scale {J : ℕ} {b d1 h L Cstar : ℝ}
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (hJ : J ≠ 0) {ρ : ℝ} (hC : 32 ≤ Cstar)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (q : Fin J) {s : ℝ}
    {z mhat : EuclideanSpace ℝ ι} {d : Fin J → Fin J → EuclideanSpace ℝ ι} {δ Ec : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) :
    MemLp (fun y => retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
        (directComputedAuxPoint J h Cstar ρ z mhat d) (hullWeightsAt J s h Cstar ρ q u)
        (Predictor.hullEulerOffset s h u) y - 1) 2 (Channel.posterior prior s z) ∧
      (∫ y, ‖retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
          (directComputedAuxPoint J h Cstar ρ z mhat d) (hullWeightsAt J s h Cstar ρ q u)
          (Predictor.hullEulerOffset s h u) y - 1‖ ^ 2 ∂Channel.posterior prior s z) ≤
        64 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b :=
  directComputedLikelihood_l2 prior hJ q p.step_pos p.computed_three_h_le_log_two hρ hρ' hC hT hmhat
    (p.computed_tilt_guard hδ0 hδ hEc) (p.computed_epsilon_sq_guard hδ0 hδ hEc) hu

/-- Real-time exponential moment at the computed candidate at the parameter scale. -/
theorem directComputed_real_exp_moment_of_scale {J : ℕ} {b d1 h L Cstar : ℝ}
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (hJ : J ≠ 0) {ρ : ℝ} (hC : 32 ≤ Cstar)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (q : Fin J) {s t : ℝ} (ht : t ∈ directCoarsePanel J s h q)
    {z mhat : EuclideanSpace ℝ ι} {d : Fin J → Fin J → EuclideanSpace ℝ ι} {δ Ec δh : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) (hdisp : ‖hullRealDisplacement J s h d q t‖ ≤ δh) :
    PosteriorExpMoment prior t
      (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) (1 / 2880)
      (3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
        retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) + (Ec + δh) ^ 2) :=
  directComputed_real_exp_moment hJ p.step_pos p.computed_three_h_le_log_two hC hρ hρ' q ht hT hmhat
    (p.computed_tilt_guard hδ0 hδ hEc) hdisp

end Posterior

end SqrtDiffusion
