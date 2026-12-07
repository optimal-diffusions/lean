import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseRealMoment
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullBounds
import SqrtDiffusion.Posterior.ChannelComplexTiltCovariance

/-! # The Euler iterate as a uniformly weighted hull: startup moment and covariance

On the startup interval the panel weights `varsigma_{j,r,+-}(u)` of the direct-integration hull are not
available, since the interval lies outside every panel ellipse.  For the zero coefficient array all `2J^2`
auxiliary points coincide with the Euler look-ahead point, so the actual real tilt at `(t - s, 0)` is also
the hull with the uniform weights `varsigma(u)/(2J^2)` and the Euler offset `c_u`.  The one-time hull
control `positiveTrajectory_hull_control` then gives the common-centre exponential moment and the
`158 L` covariance bound at every real Euler time, with the real-time normalization of the actual
posterior.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)

/-- Uniform weights `y/(2J²)` on the `2J²` auxiliary points (all of which coincide with the Euler
look-ahead point for the zero coefficient array). -/
def startupHullWeights (y : ℝ) : HullIndex J → ℂ := fun _ => ((y / (2 * ((J * J : ℕ) : ℝ)) : ℝ) : ℂ)

theorem sum_startupHullWeights (hJ : J ≠ 0) (y : ℝ) :
    ∑ k : HullIndex J, startupHullWeights J y k = (y : ℂ) := by
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ
  simp only [startupHullWeights, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

theorem hullAuxPoint_zero_array_const (ρ : ℝ) (k : HullIndex J) :
    hullAuxPoint prior J s h Cstar ρ z (fun _ _ => 0) k =
      z + (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z := by
  simp [hullAuxPoint]

theorem hullDisplacement_zero_array (q : Fin J) (u : ℂ) :
    hullDisplacement J s h q (fun _ _ : Fin J => (0 : EuclideanSpace ℝ ι)) u = 0 := by
  simp [hullDisplacement]

/-- **Uniform-weight exponent representation of the Euler iterate.**  For the zero coefficient array,
the exponent of the actual tilt at `(t - s, 0)` is the uniformly weighted tested exponent at the Euler
look-ahead point plus the Euler offset term.  This holds at every real `t > s`, in particular on the
startup interval, where the panel weights `ς_{j,r,±}` are not available. -/
theorem startup_exponent_representation {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar : ℝ} (hC : 0 < Cstar) {t y : ℝ}
    (hς : Predictor.hullTotalWeight s h (t : ℂ) = (y : ℂ)) (hy : y ≠ 0)
    (z : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z (channelComplexRealParameter (t - s) 0) x =
      ∑ k : HullIndex J, startupHullWeights J y k *
          ((trajTestedExponent prior s z (hullTestedTime s h)
            (hullAuxPoint prior J s h Cstar (26/25) z (fun _ _ => 0)) k x : ℝ) : ℂ) +
        Predictor.hullEulerOffset s h (t : ℂ) *
          ((⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z x⟫ : ℝ) : ℂ) := by
  have : NeZero J := ⟨hJ⟩
  let q : Fin J := ⟨0, Nat.pos_of_ne_zero hJ⟩
  have hς' : Predictor.hullTotalWeight s h (t : ℂ) ≠ 0 := by rw [hς]; exact_mod_cast hy
  have key := hull_exponent_representation prior hJ s hh hC (by norm_num : (0:ℝ) < 26/25) q (t : ℂ) hς' z
    (fun _ _ => 0) x
  have hp : ((t : ℂ) - (s : ℂ), hullDisplacement J s h q (fun _ _ : Fin J => (0 : EuclideanSpace ℝ ι)) (t : ℂ)) =
      channelComplexRealParameter (t - s) 0 := by
    rw [hullDisplacement_zero_array]
    simp [channelComplexRealParameter]
  rw [hp] at key
  rw [key]
  have hf : ∀ k : HullIndex J, trajTestedExponent prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (26/25) z (fun _ _ => 0)) k x =
      channelTestedExponent prior s z (s + 3 * h)
        (z + (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z) x := by
    intro k
    simp only [trajTestedExponent, hullTestedTime, hullAuxPoint_zero_array_const]
  simp only [hf]
  congr 1
  have hsum : ∑ k : HullIndex J, hullWeightsAt J s h Cstar (26/25) q (t : ℂ) k = (y : ℂ) := by
    unfold hullWeightsAt
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [sum_directHullWeight hJ s h Cstar (26/25) q (t : ℂ), hς]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum, sum_startupHullWeights J hJ y]


/-- The uniformly weighted hull likelihood is the actual real Euler tilt density. -/
theorem startup_hullLikelihood_eq {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar : ℝ} (hC : 0 < Cstar) {t y : ℝ}
    (hς : Predictor.hullTotalWeight s h (t : ℂ) = (y : ℂ)) (hy : y ≠ 0)
    (z : EuclideanSpace ℝ ι) :
    hullLikelihood prior s z (hullTestedTime s h)
        (hullAuxPoint prior J s h Cstar (26/25) z (fun _ _ => 0))
        (startupHullWeights J y) (Predictor.hullEulerOffset s h (t : ℂ)) =
      channelComplexTiltDensity prior s z (channelComplexRealParameter (t - s) 0) :=
  hullLikelihood_eq_channelComplexTiltDensity prior s z _ _ _ _ _
    (fun x => startup_exponent_representation prior hJ s hh hC hς hy z x)

variable {κ : Type*} [Fintype κ]
variable {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}

/-- The common-centre exponential moment at the starting point's statistic holds under the actual real
Euler-type posterior whose likelihood is the hull likelihood. -/
theorem hullLikelihood_real_common_centre_moment
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80) {τ : ℝ} {Δ : EuclideanSpace ℝ ι}
    (hH : hullLikelihood prior s z u x σ c =
      channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ)) :
    Integrable (fun y => Real.exp ((1/160) * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ∧
    (∫ y, Real.exp ((1/160) * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ≤
      4 * Real.exp (positiveTrajectoryBudget L D Q δ) := by
  have hden : 0 < (1/80:ℝ) * min 1 L := mul_pos (by norm_num) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : (1/80:ℝ) * min 1 L ≤ 1/80 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L) (by norm_num : (0:ℝ) ≤ 1/80)
  have hlog : 0 ≤ Real.log (16 / ((1/80) * min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have hB := hT.one_le_budget
  have hθ : (1/160:ℝ) + ‖c‖ ≤ 1/80 := by
    nlinarith [norm_nonneg c]
  obtain ⟨hi, hb⟩ := (positiveTrajectory_hull_control hT hσ hc).2.2.1 (1/160) hθ
  rw [hH] at hi hb
  let w := fun y => (channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) y).re
  have hwm : Measurable w := Complex.measurable_re.comp
    (measurable_channelComplexTiltDensity prior s z _)
  have hw0 (y : EuclideanSpace ℝ ι) : 0 ≤ w y := by
    dsimp [w]
    rw [channelComplexTiltDensity_real,Complex.ofReal_re]
    exact div_nonneg (Real.exp_nonneg _) (channelEuler_partition_pos prior s τ z Δ).le
  have hnorm (y : EuclideanSpace ℝ ι) :
      ‖channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) y‖ = w y := by
    dsimp [w]
    rw [channelComplexTiltDensity_real,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (channelEuler_partition_pos prior s τ z Δ).le)
  have hiw : Integrable (fun y => w y • Real.exp ((1/160) * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior s z) := by
    simpa only [hnorm, smul_eq_mul] using hi
  have hlaw := posterior_channelComplexTiltDensity_real prior s τ z Δ
  change Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) =
    positiveWeightMeasure (Channel.posterior prior s z) w at hlaw
  rw [hlaw]
  refine ⟨integrable_positiveWeightMeasure_of_weighted w _ hwm (Filter.Eventually.of_forall hw0) hiw, ?_⟩
  rw [integral_positiveWeightMeasure_eq_weighted w _ hwm (Filter.Eventually.of_forall hw0)]
  simpa only [hnorm, smul_eq_mul] using hb


/-- **Covariance at a real Euler-type point from the hull control.**  If the hull likelihood is the actual
real tilt density at `(τ, 0)` (the Euler point `s+τ`), the posterior covariance there is at most
`e^{2τ}` times the hull covariance bound `158 L`. -/
theorem hullLikelihood_real_euler_covariance_le
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80) {τ : ℝ}
    (hH : hullLikelihood prior s z u x σ c =
      channelComplexTiltDensity prior s z (channelComplexRealParameter τ 0))
    {K : ℝ} (hK : 1 ≤ K) (hτ : |τ| ≤ eulerTiltCommonRadius (1/32) / K)
    (hexp : PosteriorExpMoment prior s z (1/32) K) (hv : Real.exp τ ≤ 2) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + τ)
      (channelEulerPoint prior s τ z 0))) ≤ 4 * (158 * L) := by
  set p : EulerTiltParameter ι := channelComplexRealParameter τ 0 with hp
  have hτ' : ‖p.1‖ ≤ eulerTiltCommonRadius (1/32) / K := by
    simpa [hp, channelComplexRealParameter, Complex.norm_real] using hτ
  have hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius (1/32) / Real.sqrt K := by
    have : p.2 = 0 := by simp [hp, channelComplexRealParameter]
    rw [this, norm_zero]
    have := eulerTiltCommonRadius_pos (by norm_num : (0:ℝ) < 1/32)
    positivity
  have hexp' : Integrable (fun x => Real.exp ((1/32) * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z) := hexp.1
  have hmom' : (∫ x, Real.exp ((1/32) * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K := hexp.2
  have heq : channelComplexTiltCovariance prior s z p = fun i j => ∫ x,
      channelComplexTiltDensity prior s z p x *
        (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x i : ℂ) -
          Complex.exp p.1 * complexWeightedMean (Channel.posterior prior s z)
            (channelComplexTiltDensity prior s z p) (Channel.posteriorFluctuation prior s z) i) *
        (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x j : ℂ) -
          Complex.exp p.1 * complexWeightedMean (Channel.posterior prior s z)
            (channelComplexTiltDensity prior s z p) (Channel.posteriorFluctuation prior s z) j)
        ∂Channel.posterior prior s z := by
    funext i j
    rw [(channelComplexTiltCovariance_eq_integral prior s z hK (by norm_num : (0:ℝ) < 1/32) hτ' hΔ hexp'
        hmom' i j).2,
      channelComplexTiltCenteredMean_coordinate prior s z hK (by norm_num : (0:ℝ) < 1/32) hτ' hΔ hexp' i,
      channelComplexTiltCenteredMean_coordinate prior s z hK (by norm_num : (0:ℝ) < 1/32) hτ' hΔ hexp' j]
  have hscaled : complexFrobeniusNorm (channelComplexTiltCovariance prior s z p) =
      ‖(Complex.exp p.1) ^ 2‖ * complexFrobeniusNorm (complexCenteredSecondMoment
        (Channel.posterior prior s z) (channelComplexTiltDensity prior s z p)
        (Channel.posteriorFluctuation prior s z)) := by
    rw [heq]
    simp_rw [integral_scaled_complex_centered_secondMoment]
    rw [complexFrobeniusNorm_const_mul]
  have hcov := (positiveTrajectory_hull_control hT hσ hc).2.2.2.1.1
  rw [hH] at hcov
  have hexp2 : ‖(Complex.exp p.1) ^ 2‖ ≤ 4 := by
    have h1 : ‖Complex.exp p.1‖ = Real.exp τ := by
      simp [hp, channelComplexRealParameter, Complex.norm_exp]
    rw [norm_pow, h1]
    nlinarith [Real.exp_pos τ]
  have hreal : channelComplexTiltCovariance prior s z p = fun i j =>
      ((channelCovarianceMatrix prior (s + τ) (channelEulerPoint prior s τ z 0) i j : ℝ) : ℂ) := by
    funext i j
    exact channelComplexTiltCovariance_real prior s τ z 0 i j
  rw [sqrt_frobeniusSq_eq_complexFrobeniusNorm, ← hreal, hscaled]
  exact mul_le_mul hexp2 hcov (by unfold complexFrobeniusNorm; exact Real.sqrt_nonneg _) (by norm_num)

end SqrtDiffusion.Posterior
