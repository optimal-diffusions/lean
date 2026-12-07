import SqrtDiffusion.Tests.MixedTimeGeometry
import SqrtDiffusion.Posterior.ChannelPosteriorKL
import SqrtDiffusion.Probability.Jeffreys

/-! # Actual finite mixed-time Jeffreys identity along the cached Euler path

The subscript 1 below denotes scale v=1, the source's nominal point j=0.
Both posterior KL terms are finite before taking the real Jeffreys value.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def cachedSignal (s : ℝ) (cache x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Real.exp s • x - cache

def cachedMixedTimeExponent (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (v - 1) * ⟪cachedResidual z cache, cachedSignal s cache x⟫ -
    (v ^ 2 - 1) / 2 * ‖cachedSignal s cache x‖ ^ 2

theorem cachedSignal_eq_centered_add_offset (s : ℝ) (z cache x : EuclideanSpace ℝ ι) (v : ℝ) :
    cachedSignal s cache x = baseSignalFluctuation prior s z cache v x +
      mixedTimeMeanOffset prior s z cache v := by
  unfold cachedSignal baseSignalFluctuation mixedTimeMeanOffset
  module

theorem memLp_cachedSignal (s t : ℝ) (z cache : EuclideanSpace ℝ ι) (n : ℕ) :
    MemLp (cachedSignal s cache) n (Channel.posterior prior t z) :=
  ((Channel.memLp_posterior_nat prior t z n).const_smul (Real.exp s)).sub (memLp_const _)

theorem integral_cachedSignal (s : ℝ) (z cache : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    (∫ x, cachedSignal s cache x
      ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) =
        mixedTimeMeanOffset prior s z cache v := by
  simp_rw [cachedSignal_eq_centered_add_offset prior s z cache _ v]
  rw [integral_add ((memLp_baseSignalFluctuation prior s z cache v 2).integrable (by norm_num))
    (integrable_const _), integral_baseSignalFluctuation prior s z cache hv]
  simp

/-- The actual centered fixed-signal second moment is exactly the matrix trace. -/
theorem integral_baseSignal_norm_sq_eq_trace (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) :
    (∫ x, ‖baseSignalFluctuation prior s z cache v x‖ ^ 2
      ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) =
        Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v) := by
  have he (x : EuclideanSpace ℝ ι) : ‖baseSignalFluctuation prior s z cache v x‖ ^ 2 =
      ∑ i, baseSignalFluctuation prior s z cache v x i * baseSignalFluctuation prior s z cache v x i := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
  simp_rw [he]
  rw [integral_finsetSum]
  · rfl
  · intro i _
    have hU : MemLp (baseSignalFluctuation prior s z cache v) 2
        (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) :=
      memLp_baseSignalFluctuation prior s z cache v 2
    have hc := (hU.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)).integrable_mul
      (hU.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i))
    change Integrable (fun x => ⟪EuclideanSpace.basisFun ι ℝ i, baseSignalFluctuation prior s z cache v x⟫ *
      ⟪EuclideanSpace.basisFun ι ℝ i, baseSignalFluctuation prior s z cache v x⟫) _ at hc
    simpa only [EuclideanSpace.basisFun_inner] using hc

/-- The uncentered cached signal retains its exact mean-square contribution. -/
theorem integral_cachedSignal_norm_sq (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    (∫ x, ‖cachedSignal s cache x‖ ^ 2
      ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) =
      Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v) +
        ‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 := by
  have hU : MemLp (baseSignalFluctuation prior s z cache v) 2
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) :=
    memLp_baseSignalFluctuation prior s z cache v 2
  have hi := hU.integrable (by norm_num)
  have hcross := (hi.inner_const (𝕜 := ℝ) (mixedTimeMeanOffset prior s z cache v)).const_mul (2 : ℝ)
  simp_rw [cachedSignal_eq_centered_add_offset prior s z cache _ v, norm_add_sq_real]
  rw [integral_add (f := fun x => ‖baseSignalFluctuation prior s z cache v x‖ ^ 2 +
      2 * ⟪baseSignalFluctuation prior s z cache v x, mixedTimeMeanOffset prior s z cache v⟫)
      (g := fun _ => ‖mixedTimeMeanOffset prior s z cache v‖ ^ 2)
      (hU.integrable_norm_pow'.add hcross) (integrable_const _),
    integral_add hU.integrable_norm_pow' hcross, integral_const_mul,
    integral_baseSignal_norm_sq_eq_trace]
  have he (x : EuclideanSpace ℝ ι) :
      ⟪baseSignalFluctuation prior s z cache v x, mixedTimeMeanOffset prior s z cache v⟫ =
      ⟪mixedTimeMeanOffset prior s z cache v, baseSignalFluctuation prior s z cache v x⟫ :=
    real_inner_comm _ _
  simp_rw [he]
  rw [integral_inner hi, integral_baseSignalFluctuation prior s z cache hv]
  simp

/-- All polynomial likelihood terms are integrable under every actual posterior. -/
theorem integrable_cachedMixedTimeExponent (s t v : ℝ) (z cache w : EuclideanSpace ℝ ι) :
    Integrable (cachedMixedTimeExponent s z cache v) (Channel.posterior prior t w) := by
  have hV : MemLp (cachedSignal s cache) 2 (Channel.posterior prior t w) :=
    memLp_cachedSignal prior s t w cache 2
  exact ((hV.integrable (by norm_num)).const_inner (cachedResidual z cache) |>.const_mul (v - 1)).sub
    (hV.integrable_norm_pow'.const_mul ((v ^ 2 - 1) / 2))

omit [IsProbabilityMeasure prior] in
/-- The cached exponent is the actual quadratic-weight log ratio. -/
theorem cachedMixedTimeExponent_eq_quadratic (s : ℝ) (z cache x : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    cachedMixedTimeExponent s z cache v x =
      -‖cachedEulerPoint z cache v - Real.exp (s + Real.log v) • x‖ ^ 2 / 2 +
        ‖z - Real.exp s • x‖ ^ 2 / 2 := by
  have h0 : z - Real.exp s • x = cachedResidual z cache - cachedSignal s cache x := by
    unfold cachedResidual cachedSignal
    module
  have hv' : cachedEulerPoint z cache v - Real.exp (s + Real.log v) • x =
      cachedResidual z cache - v • cachedSignal s cache x := by
    unfold cachedEulerPoint cachedResidual cachedSignal
    rw [Real.exp_add, Real.exp_log hv]
    module
  rw [h0, hv', norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hv]
  simp only [cachedMixedTimeExponent, inner_smul_right]
  ring

/-- Both actual posterior-pair KL terms are finite. -/
theorem jeffreys_mixedTime_ne_top (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) ≠ ∞ :=
  (jeffreysDiv_ne_top_iff _ _).mpr
    ⟨Posterior.klDiv_posterior_pair_ne_top prior s (s + Real.log v) z (cachedEulerPoint z cache v),
      Posterior.klDiv_posterior_pair_ne_top prior (s + Real.log v) s (cachedEulerPoint z cache v) z⟩

theorem integral_cachedMixedTimeExponent_at_scale (s v : ℝ) (z cache : EuclideanSpace ℝ ι)
    {w : ℝ} (hw : 0 < w) :
    (∫ x, cachedMixedTimeExponent s z cache v x
      ∂Channel.posterior prior (s + Real.log w) (cachedEulerPoint z cache w)) =
      (v - 1) * ⟪cachedResidual z cache, mixedTimeMeanOffset prior s z cache w⟫ -
        (v ^ 2 - 1) / 2 * (Matrix.trace (mixedTimeCovarianceMatrix prior s z cache w) +
          ‖mixedTimeMeanOffset prior s z cache w‖ ^ 2) := by
  have hV : MemLp (cachedSignal s cache) 2
      (Channel.posterior prior (s + Real.log w) (cachedEulerPoint z cache w)) :=
    memLp_cachedSignal prior s (s + Real.log w) (cachedEulerPoint z cache w) cache 2
  unfold cachedMixedTimeExponent
  rw [integral_sub ((hV.integrable (by norm_num)).const_inner (𝕜 := ℝ)
    (cachedResidual z cache) |>.const_mul (v - 1))
    (hV.integrable_norm_pow'.const_mul ((v ^ 2 - 1) / 2)), integral_const_mul,
    integral_const_mul, integral_inner (hV.integrable (by norm_num)),
    integral_cachedSignal prior s z cache hw, integral_cachedSignal_norm_sq prior s z cache hw]

/-- The source mixed-time Jeffreys formula with actual finite divergence and posterior moments. -/
theorem toReal_jeffreys_mixedTime (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    (jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))).toReal =
      (v - 1) * ⟪cachedResidual z cache,
        mixedTimeMeanOffset prior s z cache v - mixedTimeMeanOffset prior s z cache 1⟫ -
      (v ^ 2 - 1) / 2 *
        (Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v) -
          Matrix.trace (mixedTimeCovarianceMatrix prior s z cache 1) +
          ‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 -
          ‖mixedTimeMeanOffset prior s z cache 1‖ ^ 2) := by
  let u := s + Real.log v
  let x := cachedEulerPoint z cache v
  let Δ := Posterior.channelPosteriorPairDisplacement prior s u z x
  let K := ⟪z - Channel.posteriorMean prior s z, Δ⟫ + ‖Δ‖ ^ 2 / 2
  have heqPoint : Posterior.channelEulerPoint prior s (u - s) z Δ = x := by
    dsimp [Δ, Posterior.channelPosteriorPairDisplacement, Posterior.channelEulerPoint]
    module
  have he (y : EuclideanSpace ℝ ι) : Posterior.channelEulerTiltExponent prior s (u - s) z Δ y =
      cachedMixedTimeExponent s z cache v y + K := by
    have h := Posterior.channelEuler_quadratic_difference prior s (u - s) z Δ y
    rw [heqPoint, show s + (u - s) = u by ring] at h
    have hc := cachedMixedTimeExponent_eq_quadratic s z cache y hv
    dsimp [u, x] at h
    dsimp [K]
    linarith
  let A := Real.log (∫ y, Real.exp (Posterior.channelEulerTiltExponent prior s (u - s) z Δ y)
    ∂Channel.posterior prior s z)
  have hllr : llr (Channel.posterior prior s z) (Channel.posterior prior u x) =ᵐ[
      Channel.posterior prior s z] fun y => -(cachedMixedTimeExponent s z cache v y + K) + A := by
    have h := Posterior.llr_posterior_pair prior s u z x
    change llr _ _ =ᵐ[_] (fun y => -Posterior.channelEulerTiltExponent prior s (u - s) z Δ y + A) at h
    simpa only [he] using h
  have hllrQ := (Posterior.posterior_pair_absolutelyContinuous prior u s x z).ae_eq hllr
  have hInt (t : ℝ) (w : EuclideanSpace ℝ ι) :
      (∫ y, -(cachedMixedTimeExponent s z cache v y + K) + A ∂Channel.posterior prior t w) =
        -(∫ y, cachedMixedTimeExponent s z cache v y ∂Channel.posterior prior t w) - K + A := by
    rw [integral_add (f := fun y => -(cachedMixedTimeExponent s z cache v y + K))
      (g := fun _ => A) ((integrable_cachedMixedTimeExponent prior s t v z cache w).add
      (integrable_const K) |>.neg) (integrable_const A), integral_neg,
      integral_add (f := cachedMixedTimeExponent s z cache v) (g := fun _ => K)
      (integrable_cachedMixedTimeExponent prior s t v z cache w) (integrable_const K)]
    simp
    ring
  have hJ := jeffreys_mixedTime_ne_top prior s z cache v
  rw [toReal_jeffreysDiv_eq_integral_llr_sub _ _ hJ, integral_congr_ae hllr,
    integral_congr_ae hllrQ, hInt, hInt]
  have hbase := integral_cachedMixedTimeExponent_at_scale prior s v z cache (w := 1) (by norm_num)
  simp only [Real.log_one, add_zero, cachedEulerPoint, sub_self, zero_smul] at hbase
  rw [hbase]
  change -( _ ) - K + A - (-(∫ y, cachedMixedTimeExponent s z cache v y
    ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) - K + A) = _
  rw [integral_cachedMixedTimeExponent_at_scale prior s v z cache hv]
  rw [inner_sub_right]
  ring

end SqrtDiffusion.Tests
