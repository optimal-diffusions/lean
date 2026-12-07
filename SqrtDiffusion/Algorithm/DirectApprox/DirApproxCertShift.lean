import SqrtDiffusion.Tests.NonMixedShiftGeometry
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.Tests.ApproxMoment.EqualTime

/-!
# Direct route, certificate transfer: from computed tested points to their exact-score counterparts

Manuscript: `predictor_approximate_scores.tex`, proof of `lem:propagation`, "Transfer of posterior
certificates" (`lem:shift`(a),(b) at a displacement `x̄ − x`), used so that `prop:approximate-exact-counterpart`
applies to the exact-score construction with enlarged constants.

The theorem `PositiveTrajectoryTested.shift` is **generic** and deterministic: if the exact posteriors at
computed points `x_i` satisfy `PositiveTrajectoryTested` (for instance by
`dirCert_positiveTested_of_accepted`), the shift hypotheses hold at each `x_i` towards its exact-score
counterpart `y_i` (`‖y_i − x_i‖ ≤ r`), and the mean offsets are bounded, then the exact posteriors at
`y_i` satisfy `PositiveTrajectoryTested` with enlarged constants.  Nothing about `y_i` is assumed except
its distance to `x_i`.

The reverse KL is not needed: only the one-sided signed KL shift
`KL(ν_{s,z} ‖ ν_{u,y}) ≤ KL(ν_{s,z} ‖ ν_{u,x}) + ⟪y−x, m_u(x) − e^{u−s}m_s(z)⟫ + 3L_g|y−x|²`
of `lem:shift`(b) is used (the manuscript's reverse KL would need the variance premise).
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **`lem:shift`(a),(b) at the actual points** (as `approxAsm_shift_control`, without the retained route):
exponential moment `(c/6, (17+c)K)`, covariance `≤ 3 L_g`, mean Lipschitz bound, and the signed KL shift
for every starting point. -/
theorem dirCert_shift_control (u c K R Lg : ℝ) (x x' : EuclideanSpace ℝ ι)
    (h : Tests.SpatialShiftConditions prior u c K R Lg x (x' - x)) :
    PosteriorExpMoment prior u x' (c / 6) ((17 + c) * K) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x')) ≤ 3 * Lg ∧
    ‖Channel.posteriorMean prior u x' - Channel.posteriorMean prior u x‖ ≤ 3 * Lg * ‖x' - x‖ ∧
    ∀ s w, (klDiv (Channel.posterior prior s w) (Channel.posterior prior u x')).toReal ≤
      (klDiv (Channel.posterior prior s w) (Channel.posterior prior u x)).toReal +
        ⟪x' - x, Channel.posteriorMean prior u x - Real.exp (u - s) • Channel.posteriorMean prior s w⟫ +
        3 * Lg * ‖x' - x‖ ^ 2 := by
  have hc := Tests.spatialShift_actual_control prior u c K R Lg x (x' - x) h
  have hk := (channel_spatial_shift_control prior u c K R Lg h.hc h.hK h.hR h.hKR h.hL x (x' - x)
    h.hΔ h.hΔquad h.hradius h.hexp h.hmoment h.hcov).2.2
  rw [add_sub_cancel] at hc
  refine ⟨⟨hc.1, hc.2.1⟩, hc.2.2.1, hc.2.2.2, fun s w => ?_⟩
  have := hk s w
  rwa [add_sub_cancel] at this

/-- Weakening both constants of the exponential moment bound. -/
theorem dirCert_expMoment_weaken {u : ℝ} {x : EuclideanSpace ℝ ι} {θ θ' D D' : ℝ}
    (h : PosteriorExpMoment prior u x θ D) (hθ : θ' ≤ θ) (hD : D ≤ D') :
    PosteriorExpMoment prior u x θ' D' := by
  have h' := h.mono hθ
  exact ⟨h'.1, h'.2.trans (Real.exp_le_exp.mpr hD)⟩

/-- **Transfer of `PositiveTrajectoryTested` from computed points to exact-score counterparts.**

Given the tested family `x` at the computed points (constants `L, D, Q, δ`), exact-score counterparts `y`
with `‖y_i − x_i‖ ≤ r`, the shift hypotheses at each `x_i` towards `y_i` (exponent `c` with `1/32 ≤ c/6`,
bound `K`, covariance `L_g`), and the mean offsets `‖m_{u_i}(x_i) − e^{u_i−s} m_s(z)‖ ≤ M`, the exact
posteriors at `y` satisfy `PositiveTrajectoryTested` with constants `L' ≥ max(L, 3L_g)`,
`D' ≥ max(D, (17+c)K)`, `δ' ≥ δ + r` and `Q' ≥ Q + |κ|(rM + 3L_g r²)`. -/
theorem PositiveTrajectoryTested.shift {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ}
    {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    (y : κ → EuclideanSpace ℝ ι) (c K R Lg r M : ℝ)
    (hshift : ∀ i, Tests.SpatialShiftConditions prior (u i) c K R Lg (x i) (y i - x i))
    (hr : ∀ i, ‖y i - x i‖ ≤ r) (hr0 : 0 ≤ r) (hM : 0 ≤ M) (hLg0 : 0 ≤ Lg)
    (hmean : ∀ i, ‖Channel.posteriorMean prior (u i) (x i) -
      Real.exp (u i - s) • Channel.posteriorMean prior s z‖ ≤ M)
    (hc6 : 1 / 32 ≤ c / 6) (L' D' Q' δ' : ℝ)
    (hL : L ≤ L') (hL3 : 3 * Lg ≤ L') (hD : D ≤ D') (hDK : (17 + c) * K ≤ D')
    (hδ : δ + r ≤ δ') (hQ : Q + (Fintype.card κ : ℝ) * (r * M + 3 * Lg * r ^ 2) ≤ Q')
    (hQ' : Q' ≤ trajKLThreshold) :
    PositiveTrajectoryTested prior s z u y L' D' Q' δ' := by
  have hctrl := fun i => dirCert_shift_control prior (u i) c K R Lg (x i) (y i) (hshift i)
  -- finiteness of every KL
  have hfin_y : ∀ i, klDiv (Channel.posterior prior s z) (Channel.posterior prior (u i) (y i)) ≠ ⊤ :=
    fun i => klDiv_posterior_pair_ne_top prior s (u i) z (y i)
  have hfin_x : ∀ i, klDiv (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i)) ≠ ⊤ :=
    fun i => klDiv_posterior_pair_ne_top prior s (u i) z (x i)
  -- one-term bound
  have hterm : ∀ i, (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (y i))).toReal ≤
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i))).toReal +
        (r * M + 3 * Lg * r ^ 2) := by
    intro i
    have hk := (hctrl i).2.2.2 s z
    have hLg1 : 1 ≤ Lg := (hshift i).hL
    have hin := (le_abs_self _).trans (abs_real_inner_le_norm (y i - x i)
      (Channel.posteriorMean prior (u i) (x i) -
        Real.exp (u i - s) • Channel.posteriorMean prior s z))
    have hprod : ‖y i - x i‖ * ‖Channel.posteriorMean prior (u i) (x i) -
        Real.exp (u i - s) • Channel.posteriorMean prior s z‖ ≤ r * M :=
      mul_le_mul (hr i) (hmean i) (norm_nonneg _) hr0
    have hsq : ‖y i - x i‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hr i) 2
    have hsq' := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 3 * Lg)
    linarith only [hk, hin, hprod, hsq']
  -- the sum of the base KLs
  have hsumx : (∑ i, (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal) ≤ Q := by
    have h1 := hT.kl
    have h2 : (∑ i, klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (u i) (x i))) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => hfin_x i)
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal hT.Q_nonneg, ENNReal.toReal_sum (fun i _ => hfin_x i)] at h3
    exact h3
  refine
    { scale_pos := hT.scale_pos.trans_le hL
      one_le_D := hT.one_le_D.trans hD
      Q_nonneg := hT.Q_nonneg.trans (by
        have : 0 ≤ (Fintype.card κ : ℝ) * (r * M + 3 * Lg * r ^ 2) := by positivity
        linarith)
      Q_small := hQ'
      delta_nonneg := hT.delta_nonneg.trans (by linarith)
      time_ge := hT.time_ge
      cov_start := hT.cov_start.trans hL
      cov_tested := fun i => (hctrl i).2.1.trans hL3
      exp_start := dirCert_expMoment_weaken prior hT.exp_start le_rfl hD
      exp_tested := fun i => dirCert_expMoment_weaken prior (hctrl i).1 hc6 hDK
      scale := hT.scale
      disp := fun i => ?_
      kl := ?_ }
  · have hd : channelPosteriorPairDisplacement prior s (u i) z (y i) =
        channelPosteriorPairDisplacement prior s (u i) z (x i) + (y i - x i) := by
      unfold channelPosteriorPairDisplacement
      abel
    rw [hd]
    exact ((norm_add_le _ _).trans (add_le_add (hT.disp i) (hr i))).trans hδ
  · calc _ = ∑ i, ENNReal.ofReal (klDiv (Channel.posterior prior s z)
            (Channel.posterior prior (u i) (y i))).toReal :=
          Finset.sum_congr rfl (fun i _ => (ENNReal.ofReal_toReal (hfin_y i)).symm)
      _ ≤ ∑ i, ENNReal.ofReal ((klDiv (Channel.posterior prior s z)
            (Channel.posterior prior (u i) (x i))).toReal + (r * M + 3 * Lg * r ^ 2)) :=
          Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal (hterm i))
      _ = ENNReal.ofReal (∑ i, ((klDiv (Channel.posterior prior s z)
            (Channel.posterior prior (u i) (x i))).toReal + (r * M + 3 * Lg * r ^ 2))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          have := ENNReal.toReal_nonneg (a := klDiv (Channel.posterior prior s z)
            (Channel.posterior prior (u i) (x i)))
          positivity
      _ ≤ ENNReal.ofReal Q' := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linarith only [hsumx, hQ]


/-- **Constructor of the shift hypotheses at a computed point** from its exponential moment bound
(exponent `c`, bound `K`) and an accepted covariance bound `|C_u(x)|_F ≤ L_acc` (`L_g = max 1 L_acc`);
as `approxAsm_spatialShift_of_accepted`. -/
theorem dirCert_spatialShift_of_accepted (u c K R Lacc : ℝ) (x Δ : EuclideanSpace ℝ ι)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hΔ : ‖Δ‖ * R ≤ min (Real.log 2) (eulerTiltCommonRadius c)) (hΔquad : ‖Δ‖ ^ 2 / c ≤ 1)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hexp : PosteriorExpMoment prior u x c K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ Lacc) :
    Tests.SpatialShiftConditions prior u c K R (max 1 Lacc) x Δ where
  hc := hc
  hK := hK
  hR := hR
  hKR := hKR
  hL := le_max_left _ _
  hΔ := hΔ
  hΔquad := hΔquad
  hradius := hradius
  hexp := hexp.1
  hmoment := hexp.2
  hcov := hcov.trans (le_max_right _ _)

/-- **Mean offset from the second-moment certificate and the cache error**: if `|A_{u,x}|_F ≤ B` and
`|ĉ − m_s(z)| ≤ E_c`, then `|m_u(x) − v m_s(z)| ≤ 2(√B + E_c)` for `1 ≤ v ≤ 2` (the quantity `M` of
`PositiveTrajectoryTested.shift`). -/
theorem dirCert_mean_offset_le (s v : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2)
    (z cache x : EuclideanSpace ℝ ι) (B Ec : ℝ)
    (hA : Tests.approxMomTarget prior s v cache x ≤ B)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) :
    ‖Channel.posteriorMean prior (s + Real.log v) x - v • Channel.posteriorMean prior s z‖ ≤
      2 * (Real.sqrt B + Ec) := by
  have hv : 0 < v := by linarith
  have heq : Channel.posteriorMean prior (s + Real.log v) x - v • Channel.posteriorMean prior s z =
      v • (Tests.approxMomOffset prior s v cache x + (cache - Channel.posteriorMean prior s z)) := by
    unfold Tests.approxMomOffset Tests.testedBaseMean
    simp only [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
    abel
  have hζ := Tests.approxMom_offset_le_sqrt_target prior s v cache x B hA
  have hn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  rw [heq, norm_smul, Real.norm_of_nonneg hv.le]
  have h1 : ‖Tests.approxMomOffset prior s v cache x + (cache - Channel.posteriorMean prior s z)‖ ≤
      Real.sqrt B + Ec := (norm_add_le _ _).trans (add_le_add hζ hcache)
  have h2 : 0 ≤ Real.sqrt B + Ec := le_trans (norm_nonneg _) h1
  calc v * _ ≤ 2 * (Real.sqrt B + Ec) := mul_le_mul hvhi h1 (norm_nonneg _) (by norm_num)

end SqrtDiffusion.Algorithm.DirectApprox
