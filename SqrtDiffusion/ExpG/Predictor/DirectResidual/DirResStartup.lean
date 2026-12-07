import SqrtDiffusion.Predictor.DirectResidual.DirResStartup
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseStartupResidual
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Bounds
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Covariance
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Guards
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Package
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Startup
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-!
# The startup residual of the computed coarse candidate (T5 item 8, part 3)

On the coarse startup interval `[s, s + τ₀]`, `τ₀ = h 2^{-J}`, the computed candidate is the Euler curve with the
computed cache, `Z^E_{m̂}(u) = z + (e^{u-s} - 1) m̂`, and `𝒰 f = 0`.  Its residual (proof of `lem:coarse-residual`)

`R(s+τ) = e^τ (m̂ - m_s(z)) + (e^τ m_s(z) - m_{s+τ}(Z^E_{m̂}(s+τ)))`

is bounded by the cache term and the local mean bound with the displacement `Δ = (e^τ - 1)(m̂ - m_s(z))` from the
exact-score Euler trajectory (`norm_channelComplexTiltMean_sub_scaled_le`, the same lemma that gives the exact-cache
startup residual `canonicalCoarsePicard_startup_residual`).

* `dirRes_posteriorMean_euler_computed_sub_scaled`: the mean bound at the computed Euler point;
* `dirRes_startup_residual`: the residual of the Euler curve on `[s, s + τ₀]`;
* `dirRes_startup_hstart`: the hypothesis `hstart` of `residual_validation_sound_directCoarseMesh` for the computed
  candidate, with `ε` any bound for the right-hand side of `dirRes_startup_residual`.

Inputs: `PosteriorExpMoment prior s z (ϑ) D` (exponential moment at the starting point), the radius conditions
`τ₀ ≤ r/D`, `(e^{τ₀} - 1) E_c ≤ r/√D` (`r = eulerTiltCommonRadius (ϑ)`, the manuscript's `τ₀ d₁ ≪ 1`,
`τ₀ E_h √d₁ ≪ 1`), and the cache error `E_c`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.DirRes
variable {ϑ : ℝ}
open Posterior Predictor Algorithm.Execution

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Mean bound at the computed Euler point** (the local mean bound with the displacement `Δ` of the cache error).
With `D ≥ 1`, `0 ≤ τ ≤ r/D`, `‖Δ‖ ≤ r/√D` and the exponential moment at the starting point,
`‖m_{s+τ}(Z^E_{m̂}(s+τ)) - e^τ m_s(z)‖ ≤ A τ D √D + (1152/ϑ) ‖Δ‖ D`, `Δ = (e^τ - 1)(m̂ - m_s(z))`. -/
theorem dirRes_posteriorMean_euler_computed_sub_scaled (s : ℝ) (z mhat : EuclideanSpace ℝ ι)
    {D τ : ℝ} (hϑ : 0 < ϑ) (hD : 1 ≤ D) (ht0 : 0 ≤ τ) (ht : τ ≤ eulerTiltCommonRadius (ϑ) / D)
    (hΔ : ‖(Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z)‖ ≤
      eulerTiltCommonRadius (ϑ) / Real.sqrt D)
    (hmom : PosteriorExpMoment prior s z (ϑ) D) :
    ‖Channel.posteriorMean prior (s + τ) (directEulerCurve s z mhat (s + τ)) -
        Real.exp τ • Channel.posteriorMean prior s z‖ ≤
      coarseStartupMeanConstant ϑ * τ * D * Real.sqrt D +
        (1152/ϑ) * ‖(Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z)‖ * D := by
  have hb := norm_channelComplexTiltMean_sub_scaled_le prior s z hD hϑ
    (p := channelComplexRealParameter τ ((Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z)))
    (by simpa [channelComplexRealParameter, Complex.norm_real, abs_of_nonneg ht0] using ht)
    (by simpa only [channelComplexRealParameter, LinearIsometry.norm_map] using hΔ) hmom.1 hmom.2
  rw [channelComplexTiltMean_real, ← directEulerCurve_eq_channelEulerPoint] at hb
  simp only [channelComplexRealParameter, LinearIsometry.norm_map, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht0] at hb
  rw [← Complex.ofReal_exp, Complex.coe_smul, ← map_smul, ← map_sub, LinearIsometry.norm_map] at hb
  refine hb.trans (le_of_eq ?_)
  unfold coarseStartupMeanConstant
  ring

/-- **Residual of the computed Euler curve on the startup interval.**  For `u ∈ [s, s + τ₀]`,
`‖e^{u-s} m̂ - m_u(Z^E_{m̂}(u))‖ ≤ e^{τ₀} E_c + A τ₀ D √D + (1152/ϑ) (e^{τ₀} - 1) E_c D`
(`‖m̂ - m_s(z)‖ ≤ E_c`, `τ₀ ≤ r/D`, `(e^{τ₀} - 1) E_c ≤ r/√D`). -/
theorem dirRes_startup_residual (s : ℝ) (z mhat : EuclideanSpace ℝ ι) {D τ₀ Ec : ℝ} (hϑ : 0 < ϑ) (hD : 1 ≤ D)
    (ht : τ₀ ≤ eulerTiltCommonRadius (ϑ) / D)
    (hΔ : (Real.exp τ₀ - 1) * Ec ≤ eulerTiltCommonRadius (ϑ) / Real.sqrt D)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hmom : PosteriorExpMoment prior s z (ϑ) D) {u : ℝ} (hu : u ∈ Icc s (s + τ₀)) :
    ‖Real.exp (u - s) • mhat - Channel.posteriorMean prior u (directEulerCurve s z mhat u)‖ ≤
      Real.exp τ₀ * Ec + coarseStartupMeanConstant ϑ * τ₀ * D * Real.sqrt D +
        (1152/ϑ) * ((Real.exp τ₀ - 1) * Ec) * D := by
  have hτ0 : 0 ≤ u - s := by linarith [hu.1]
  have hτ1 : u - s ≤ τ₀ := by linarith [hu.2]
  have hE0 : 0 ≤ Ec := (norm_nonneg _).trans hmhat
  have hexp1 : Real.exp (u - s) - 1 ≤ Real.exp τ₀ - 1 := by
    linarith [Real.exp_le_exp.mpr hτ1]
  have hexp0 : 0 ≤ Real.exp (u - s) - 1 := by linarith [Real.one_le_exp hτ0]
  have hΔn : ‖(Real.exp (u - s) - 1) • (mhat - Channel.posteriorMean prior s z)‖ ≤
      (Real.exp τ₀ - 1) * Ec := by
    rw [norm_smul, Real.norm_of_nonneg hexp0]
    exact mul_le_mul hexp1 hmhat (norm_nonneg _) (by linarith [Real.one_le_exp (hτ0.trans hτ1)])
  have hb := dirRes_posteriorMean_euler_computed_sub_scaled prior s z mhat hϑ hD hτ0
    (hτ1.trans ht) (hΔn.trans hΔ) hmom
  rw [show s + (u - s) = u by ring] at hb
  have hc : ‖Real.exp (u - s) • mhat - Real.exp (u - s) • Channel.posteriorMean prior s z‖ ≤
      Real.exp τ₀ * Ec := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr hτ1) hmhat (norm_nonneg _) (Real.exp_pos _).le
  have hD0 : 0 ≤ D := by linarith
  have hC := coarseStartupMeanConstant_pos hϑ
  calc ‖Real.exp (u - s) • mhat - Channel.posteriorMean prior u (directEulerCurve s z mhat u)‖
      = ‖(Real.exp (u - s) • mhat - Real.exp (u - s) • Channel.posteriorMean prior s z) -
          (Channel.posteriorMean prior u (directEulerCurve s z mhat u) -
            Real.exp (u - s) • Channel.posteriorMean prior s z)‖ := by congr 1; abel
    _ ≤ ‖Real.exp (u - s) • mhat - Real.exp (u - s) • Channel.posteriorMean prior s z‖ +
        ‖Channel.posteriorMean prior u (directEulerCurve s z mhat u) -
          Real.exp (u - s) • Channel.posteriorMean prior s z‖ := norm_sub_le _ _
    _ ≤ Real.exp τ₀ * Ec + (coarseStartupMeanConstant ϑ * (u - s) * D * Real.sqrt D +
        (1152/ϑ) * ((Real.exp τ₀ - 1) * Ec) * D) := by
      refine add_le_add hc (hb.trans ?_)
      gcongr
    _ ≤ _ := by
      have : coarseStartupMeanConstant ϑ * (u - s) * D * Real.sqrt D ≤
          coarseStartupMeanConstant ϑ * τ₀ * D * Real.sqrt D := by gcongr
      linarith

variable {N : ℕ} (hN : 0 < N) (s h : ℝ) (mhat : EuclideanSpace ℝ ι)
  (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (previous : ℝ → EuclideanSpace ℝ ι)

/-- **`hstart` of `residual_validation_sound_directCoarseMesh` for the computed candidate**: on the startup
interval every one-sided derivative `d` of the complexified computed candidate satisfies
`‖d - m_t(Z^P(t))‖ ≤ ε`, whenever `ε` bounds the right-hand side of `dirRes_startup_residual` (with
`τ₀ = h 2^{-J}`). -/
theorem dirRes_startup_hstart (z : EuclideanSpace ℝ ι) (hh : 0 < h) {D Ec ε : ℝ} (hϑ : 0 < ϑ) (hD : 1 ≤ D)
    (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (ϑ) / D)
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤
      eulerTiltCommonRadius (ϑ) / Real.sqrt D)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hmom : PosteriorExpMoment prior s z (ϑ) D)
    (hε : Real.exp (directCoarseStartup (N + 1) h) * Ec +
      coarseStartupMeanConstant ϑ * directCoarseStartup (N + 1) h * D * Real.sqrt D +
        (1152/ϑ) * ((Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec) * D ≤ ε) :
    ∀ t ∈ directCoarseStartupInterval (N + 1) s h, ∀ d : EuclideanSpace ℂ ι,
      HasDerivWithinAt (dirResZp hN s h mhat F previous z) d (directCoarseStartupInterval (N + 1) s h) t →
      ‖d - retainedTrajCMfield prior t (dirResZp hN s h mhat F previous z t)‖ ≤ ε := by
  intro t ht' d hd
  have hτ0 := directCoarseStartup_pos (N + 1) hh
  have hab : s < s + directCoarseStartup (N + 1) h := by linarith
  have hZ : HasDerivWithinAt (dirResZp hN s h mhat F previous z)
      (realEuclideanComplexification (Real.exp (t - s) • mhat))
      (directCoarseStartupInterval (N + 1) s h) t := by
    have h1 := (realEuclideanComplexification.toContinuousLinearMap.hasFDerivAt
      (x := directEulerCurve s z mhat t)).comp_hasDerivAt t (hasDerivAt_directEulerCurve s z mhat t)
    refine h1.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · exact dirResZp_on_startup hN s h mhat F previous hh z hy
    · exact dirResZp_on_startup hN s h mhat F previous hh z ht'
  have hdd : d = realEuclideanComplexification (Real.exp (t - s) • mhat) :=
    (uniqueDiffOn_Icc hab t ht').eq_deriv _ hd hZ
  have hm : retainedTrajCMfield prior t (dirResZp hN s h mhat F previous z t) =
      realEuclideanComplexification (Channel.posteriorMean prior t (directEulerCurve s z mhat t)) := by
    unfold retainedTrajCMfield
    rw [dirResZp_on_startup hN s h mhat F previous hh z ht', retainedTrajCRe_complexification]
  rw [hdd, hm, ← map_sub, LinearIsometry.norm_map]
  exact (dirRes_startup_residual prior s z mhat hϑ hD ht hΔ hmhat hmom ht').trans hε

end SqrtDiffusion.RhoJ.ExpG

