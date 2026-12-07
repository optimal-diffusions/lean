import SqrtDiffusion.Tests.NonMixedShiftGeometry

/-! # Actual equal-time Jeffreys geometry for two computed shifts

Both comparisons concern the same normalized signal and actual original-data
posteriors. The small reference Jeffreys budget supplies mean control through
T1; no KL triangle inequality or shifted-divergence premise is used.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- All actual divergences are finite before real conversion. -/
theorem equalTimeTwoShift_jeffreys_finite (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x y Δx Δy : E) :
    jeffreysDiv (Channel.posterior prior u (x + Δx)) (Channel.posterior prior u (y + Δy)) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y) ≠ ∞ :=
  ⟨jeffreys_equalTime_ne_top prior u _ _, jeffreys_equalTime_ne_top prior u x y⟩

/-- Literal equal-time identity expanded at both computed points. -/
theorem equalTimeTwoShift_jeffreys_identity (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x y Δx Δy : E) :
    (jeffreysDiv (Channel.posterior prior u (x + Δx)) (Channel.posterior prior u (y + Δy))).toReal -
      (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y)).toReal =
    ⟪Δx - Δy, Channel.posteriorMean prior u x - Channel.posteriorMean prior u y⟫ +
      ⟪x + Δx - (y + Δy), (Channel.posteriorMean prior u (x + Δx) - Channel.posteriorMean prior u x) -
        (Channel.posteriorMean prior u (y + Δy) - Channel.posteriorMean prior u y)⟫ := by
  rw [toReal_jeffreys_equalTime, toReal_jeffreys_equalTime]
  simp only [inner_sub_left, inner_add_left, inner_sub_right]
  ring

/-- Genuine fixed-signal directional-variance comparison gives the dimension-free source bound. -/
theorem equalTimeMean_sub_sq_le_reference_jeffreys (prior : Measure E) [IsProbabilityMeasure prior]
    (u Lgeom ε : ℝ) (x y : E) (_hL : 0 ≤ Lgeom) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 2)
    (hx : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ Lgeom)
    (hy : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u y)) ≤ Lgeom)
    (hJ : jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y) ≤ ENNReal.ofReal ε) :
    ‖Channel.posteriorMean prior u x - Channel.posteriorMean prior u y‖ ^ 2 ≤ 8 * Lgeom * ε := by
  have hJ' : jeffreysDiv (Channel.posterior prior (u + Real.log 1) x)
      (Channel.posterior prior (u + Real.log 1) y) ≤ ENNReal.ofReal ε := by simpa using hJ
  have hm := testedBaseMean_sub_sq_le_jeffreys prior u 1 1 (by norm_num) (by norm_num) x y ε hε hsmall hJ'
  simp only [testedBaseMean, testedBaseCovariance, inv_one, one_pow, one_smul, Real.log_one, add_zero] at hm
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hx hy) (show 0 ≤ 4 * ε by positivity)
  have hresult := hm.trans hmul
  convert hresult using 1; ring

/-- Exact change bound, valid also for zero displacement and zero Jeffreys budget. -/
theorem equalTimeTwoShift_jeffreys_change_le (prior : Measure E) [IsProbabilityMeasure prior]
    (u cX KX RX cY KY RY Lgeom r Daux ε : ℝ) (x y Δx Δy : E)
    (hX : SpatialShiftConditions prior u cX KX RX Lgeom x Δx)
    (hY : SpatialShiftConditions prior u cY KY RY Lgeom y Δy)
    (hr : 0 ≤ r) (hD : 0 ≤ Daux) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 2)
    (hΔx : ‖Δx‖ ≤ r) (hΔy : ‖Δy‖ ≤ r) (hxy : ‖x - y‖ ≤ Daux)
    (hJ : jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y) ≤ ENNReal.ofReal ε) :
    |(jeffreysDiv (Channel.posterior prior u (x + Δx)) (Channel.posterior prior u (y + Δy))).toReal -
      (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y)).toReal| ≤
      2 * r * Real.sqrt (8 * Lgeom * ε) + 6 * Lgeom * r * (Daux + 2 * r) := by
  have hL : 0 ≤ Lgeom := by linarith [hX.hL]
  have hm := equalTimeMean_sub_sq_le_reference_jeffreys prior u Lgeom ε x y hL hε hsmall hX.hcov hY.hcov hJ
  have hmroot : ‖Channel.posteriorMean prior u x - Channel.posteriorMean prior u y‖ ≤ Real.sqrt (8 * Lgeom * ε) := by
    have hs := Real.sq_sqrt (show 0 ≤ 8 * Lgeom * ε by positivity)
    nlinarith only [hm, hs, norm_nonneg (Channel.posteriorMean prior u x - Channel.posteriorMean prior u y), Real.sqrt_nonneg (8 * Lgeom * ε)]
  have hshiftX := (spatialShift_actual_control prior u cX KX RX Lgeom x Δx hX).2.2.2
  have hshiftY := (spatialShift_actual_control prior u cY KY RY Lgeom y Δy hY).2.2.2
  have hdisplacement : ‖Δx - Δy‖ ≤ 2 * r := by
    exact (norm_sub_le _ _).trans (by linarith)
  have hpoints : ‖x + Δx - (y + Δy)‖ ≤ Daux + 2 * r := by
    have he : x + Δx - (y + Δy) = (x - y) + (Δx - Δy) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hxy hdisplacement)
  have hmeans : ‖(Channel.posteriorMean prior u (x + Δx) - Channel.posteriorMean prior u x) -
      (Channel.posteriorMean prior u (y + Δy) - Channel.posteriorMean prior u y)‖ ≤ 6 * Lgeom * r := by
    apply (norm_sub_le _ _).trans
    have hx' := hshiftX.trans (mul_le_mul_of_nonneg_left hΔx (by positivity : 0 ≤ 3 * Lgeom))
    have hy' := hshiftY.trans (mul_le_mul_of_nonneg_left hΔy (by positivity : 0 ≤ 3 * Lgeom))
    nlinarith only [hx', hy']
  rw [equalTimeTwoShift_jeffreys_identity]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)).trans
  have hfirst := mul_le_mul hdisplacement hmroot (norm_nonneg _) (by positivity : 0 ≤ 2 * r)
  have hsecond := mul_le_mul hpoints hmeans (norm_nonneg _) (by positivity : 0 ≤ Daux + 2 * r)
  have hsum := add_le_add hfirst hsecond
  convert hsum using 1; ring

/-- The changed actual divergence follows from original reference/shift hypotheses. -/
theorem equalTimeTwoShift_jeffreys_le_two (prior : Measure E) [IsProbabilityMeasure prior]
    (u cX KX RX cY KY RY Lgeom r Daux ε : ℝ) (x y Δx Δy : E)
    (hX : SpatialShiftConditions prior u cX KX RX Lgeom x Δx)
    (hY : SpatialShiftConditions prior u cY KY RY Lgeom y Δy)
    (hr : 0 ≤ r) (hD : 0 ≤ Daux) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 2)
    (hΔx : ‖Δx‖ ≤ r) (hΔy : ‖Δy‖ ≤ r) (hxy : ‖x - y‖ ≤ Daux)
    (hJ : jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u y) ≤ ENNReal.ofReal ε)
    (hmargin : 2 * r * Real.sqrt (8 * Lgeom * ε) + 6 * Lgeom * r * (Daux + 2 * r) ≤ ε) :
    (jeffreysDiv (Channel.posterior prior u (x + Δx)) (Channel.posterior prior u (y + Δy))).toReal ≤ 2 * ε := by
  have hchange := (equalTimeTwoShift_jeffreys_change_le prior u cX KX RX cY KY RY Lgeom r Daux ε
    x y Δx Δy hX hY hr hD hε hsmall hΔx hΔy hxy hJ).trans hmargin
  have href := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
  rw [ENNReal.toReal_ofReal hε] at href
  have hupper := (abs_le.mp hchange).2
  linarith only [hupper, href]

end SqrtDiffusion.Tests
