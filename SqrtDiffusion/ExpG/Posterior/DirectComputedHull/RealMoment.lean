import SqrtDiffusion.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Bounds
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Covariance
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-!
# Real-time exponential moment along the direct computed candidate (T5 item 3, part 8)

Part (b) of `lem:computed-neighborhood` at real times, for the direct coarse panels.  The weighted exponential
moment with the EXACT starting residual `r_s` (`directComputedDensity_exact_exp_moment`, second Young
comparison of `eq:computed-residual-comparison`) is transported to the positive real-time posterior
`ν_{t, Z^P(t)}` (`real_tilt_exp_moment_of_weighted`) and recentered with the generic
`posteriorExpMoment_of_common_centre` (identities `Y_u - m_u = v_u U - ζ_u`,
`r_u = r_s + Δ - ζ_u`, with `Δ = Z^P(t) - Z^E(t)` the displacement of the computed iterate from the
exact-score Euler trajectory, which contains the term `(v_t - 1)(m̂ - m_s)`).

The displacement bound of the hull part `‖∑ K_{j,r}(t) c_{j,r}‖ ≤ δ_h` and the cache error `E_c` are
explicit hypotheses (they come from nodal stability and from `coarse_prescribed_estimate_accuracy`).
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Posterior
variable {ϑ : ℝ}
variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

open Predictor

/-- **Real-time exponential moment `eq:exp-moment` at the computed candidate** (coarse panels,
`lem:computed-neighborhood`(b), real times).  Under the computed tests (`PositiveTrajectoryTested` at the
computed auxiliary points), the cache error `E_c`, the scalar tilt guard of
`directComputed_point_tilt_small` and a bound `δ_h` on the hull displacement
`∑_{j,r} K_{j,r}(t) c_{j,r}`, the posterior at `(t, Z^P(t))`,
`Z^P(t) = z + (e^{t-s}-1) m̂ + ∑ K_{j,r}(t) c_{j,r}`, satisfies `eq:exp-moment` with exponent `(ϑ/90)` and
budget `3K + (E_c + δ_h)²`, `K = E_c²/480 + log 4 + B̂`, `B̂ = B + E_c²/240`. -/
theorem directComputed_real_exp_moment {J : ℕ} (hJ : J ≠ 0) {s h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {Cstar ρ : ℝ} (hC : 32 ≤ Cstar) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20)
    (q : Fin J) {t : ℝ} (ht : t ∈ directCoarsePanel J s h q)
    {z mhat : EuclideanSpace ℝ ι} {d : Fin J → Fin J → EuclideanSpace ℝ ι} {L D Q δ Ec δh : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15))
    (hdisp : ‖hullRealDisplacement J s h d q t‖ ≤ δh) :
    PosteriorExpMoment prior t
      (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) ((ϑ/90))
      (3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget ϑ L D Q δ Ec) +
        (Ec + δh) ^ 2) := by
  have hϑp := hT.theta_pos
  have hϑ1 := hT.theta_le
  have hell : (t : ℂ) ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q)) hρ ht
  obtain ⟨-, hς, -, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hell
  have hC0 : 0 < Cstar := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hcpt := directComputed_point_tilt_small prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hc hell
  have hB := one_le_retainedTrajCCBudget (Ec := Ec) hT
  have hlog : 0 ≤ Real.log (16 / (((4*ϑ/15)) * min 1 L)) := by
    have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [min_le_left 1 L])
  have hcn : ‖Predictor.hullEulerOffset s h (t : ℂ)‖ ≤ (ϑ/15) := by
    nlinarith [norm_nonneg (Predictor.hullEulerOffset s h (t : ℂ))]
  have hEc : 0 ≤ Ec := (norm_nonneg _).trans hmhat
  obtain ⟨hi, hb⟩ := directComputedDensity_exact_exp_moment hJ s hh h3 hC hρ hρ' q hell z mhat d hT
    hmhat hcpt (θ := (2*ϑ/15)) (by positivity) (by linarith)
  -- the density is the actual tilt density at the real parameter
  have hp := directComputed_param_real prior J s h z mhat d q t
  have hdens : directComputedDensity prior J s h z mhat d q (t : ℂ) =
      channelComplexTiltDensity prior s z (channelComplexRealParameter (t - s)
        (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t -
          Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t)) := by
    unfold directComputedDensity
    rw [hp]
  have hpt : channelEulerPoint prior s (t - s) z
      (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t -
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t) =
      Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t := by
    unfold channelEulerPoint Predictor.directEulerCurve
    abel
  obtain ⟨hI, hB'⟩ := real_tilt_exp_moment_of_weighted (prior := prior) s (t - s) z _ _
    hdens hi hb
  rw [hpt, show s + (t - s) = t by ring] at hI hB'
  -- recentering
  have hsc := directComputed_scale_le_two q hh h3 hρ hρ' hell
  have hv : Real.exp (t - s) ≤ 2 := by
    rwa [← Complex.ofReal_sub, Complex.norm_exp_ofReal] at hsc
  have hst : s ≤ t := by
    obtain ⟨w', hw', -, hl', -, -, -, -, -, -, -⟩ := hullTotalWeight_on_ellipse s hh h3 hρ hρ' q hell
    have := ht.1
    unfold directCoarsePanel at ht
    rw [hl'] at this
    linarith
  have hδ : ‖channelPosteriorPairDisplacement prior s t z
      (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t)‖ ≤ Ec + δh := by
    rw [directComputed_pairDisplacement_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ hdisp)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [Real.one_le_exp (by linarith : (0:ℝ) ≤ t - s)])]
    calc (Real.exp (t - s) - 1) * ‖mhat - Channel.posteriorMean prior s z‖
        ≤ 1 * Ec := mul_le_mul (by linarith) hmhat (norm_nonneg _) (by norm_num)
      _ = Ec := one_mul _
  have hK : 0 ≤ ((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget ϑ L D Q δ Ec := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hmom : (∫ y, Real.exp (((2*ϑ/15)) * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior t
        (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t)) ≤
      Real.exp (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget ϑ L D Q δ Ec) := by
    refine hB'.trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 4)]
    ring
  have := posteriorExpMoment_of_common_centre prior s t z
    (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t)
    (c₀ := (2*ϑ/15)) (K := ((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget ϑ L D Q δ Ec)
    (δ := Ec + δh) (by positivity) (by linarith) hK hst hv hδ hI hmom
  rw [show (2 * ϑ / 15 / 12 : ℝ) = ϑ / 90 by ring] at this
  exact this

/-- **Real-time covariance bound along the computed candidate** (coarse panels, `eq:trajectory-bounds`
at real times): `|C_t(Z^P(t))|_F ≤ 632 L` for `t ∈ I_q`. -/
theorem directComputed_real_covariance_le {J : ℕ} (hJ : J ≠ 0) {s h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {Cstar ρ : ℝ} (hC : 32 ≤ Cstar) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20)
    (q : Fin J) {t : ℝ} (ht : t ∈ directCoarsePanel J s h q)
    {z mhat : EuclideanSpace ℝ ι} {d : Fin J → Fin J → EuclideanSpace ℝ ι} {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15)) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
      (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t))) ≤ 632 * L := by
  have hell : (t : ℂ) ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q)) hρ ht
  obtain ⟨-, hς, -, -⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hell
  have hC0 : 0 < Cstar := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hb := directComputedCovarianceField_norm_le prior hJ q hh h3 hρ hρ' hC hT hmhat hc hell
  have hre : (fun p r => ((channelCovarianceMatrix prior t
      (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) p r : ℝ) : ℂ)) =
      directComputedCovarianceField prior J s h Cstar ρ z mhat d q (t : ℂ) := by
    funext p r
    exact (directComputedCovarianceField_real prior hJ hh hC0 hρ0 hς p r).symm
  rw [sqrt_frobeniusSq_eq_complexFrobeniusNorm, hre]
  exact hb

end SqrtDiffusion.RhoJ.ExpG

