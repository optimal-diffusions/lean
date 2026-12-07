import SqrtDiffusion.Tests.MixedTimeShift
import SqrtDiffusion.Tests.MixedTimeSourceAccuracy

/-! # Mixed-time completeness at the actual computed Euler point

Every spatial estimate follows from the original full exponential statistic,
covariance and explicit doubled-displacement radius/tail guards.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]

/-- Only original analytic inputs and scalar guards; no shifted conclusion. -/
structure MixedTimeShiftConditions (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (u : ℝ) (x Δ : EuclideanSpace ℝ ι) (c K R L : ℝ) : Prop where
  c_pos : 0 < c
  K_one : 1 ≤ K
  R_nonneg : 0 ≤ R
  K_radius : K ≤ R^2
  L_one : 1 ≤ L
  displacement_radius : 2*‖Δ‖*R ≤ min (Real.log 2) (Posterior.eulerTiltCommonRadius c)
  displacement_sq : 4*‖Δ‖^2/c ≤ 1
  radius_tail : K+1+Real.log (4/c) ≤ c*R^2/2
  displacement_small : 12*L*‖Δ‖^2 ≤ Real.log 2
  exponential_integrable : Integrable (fun y => Real.exp (c * Posterior.channelComplexTiltStatistic prior u x y))
    (Channel.posterior prior u x)
  exponential_bound : (∫ y, Real.exp (c * Posterior.channelComplexTiltStatistic prior u x y)
    ∂Channel.posterior prior u x) ≤ Real.exp K
  covariance_bound : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ L

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem MixedTimeShiftConditions.radial {u c K R L : ℝ} {x Δ : EuclideanSpace ℝ ι}
    (H : MixedTimeShiftConditions prior u x Δ c K R L) :
    Integrable (fun y => Real.exp (c*‖Channel.posteriorFluctuation prior u x y‖^2)) (Channel.posterior prior u x) ∧
      (∫ y, Real.exp (c*‖Channel.posteriorFluctuation prior u x y‖^2) ∂Channel.posterior prior u x) ≤ Real.exp K :=
  Posterior.channel_shift_radial_exponential_control prior u c K H.c_pos x H.exponential_integrable H.exponential_bound

theorem MixedTimeShiftConditions.tail {u c K R L : ℝ} {x Δ : EuclideanSpace ℝ ι}
    (H : MixedTimeShiftConditions prior u x Δ c K R L) :
    (4/c)*Real.exp (4*‖Δ‖^2/c+K-c*R^2/2) ≤ 1 := by
  have hn : ‖(2:ℝ) • Δ‖ = 2*‖Δ‖ := by rw [norm_smul]; norm_num
  have h := Posterior.segmentTilt_tail_le_one_of_parameters c K R H.c_pos ((2:ℝ) • Δ)
    (by convert H.displacement_sq using 1; rw [hn]; ring) H.radius_tail
  convert h using 1; rw [hn]; congr 2; ring

theorem MixedTimeShiftConditions.mean_shift {u c K R L : ℝ} {x Δ : EuclideanSpace ℝ ι}
    (H : MixedTimeShiftConditions prior u x Δ c K R L) :
    ‖Channel.posteriorMean prior u (x+Δ) - Channel.posteriorMean prior u x‖ ≤ 3*L*‖Δ‖ := by
  have hn : ‖(2:ℝ) • Δ‖ = 2*‖Δ‖ := by rw [norm_smul]; norm_num
  have h := Posterior.channel_spatial_shift_control prior u c K R L H.c_pos H.K_one H.R_nonneg
    H.K_radius H.L_one x ((2:ℝ) • Δ) (by simpa only [hn] using H.displacement_radius)
    (by convert H.displacement_sq using 1; rw [hn]; ring) H.radius_tail
    H.exponential_integrable H.exponential_bound H.covariance_bound
  have hm := h.2.1 0 (by constructor <;> norm_num) (1/2) (by constructor <;> norm_num)
  have he : (1/2:ℝ) • ((2:ℝ) • Δ) = Δ := by rw [smul_smul]; norm_num
  simp only [he, zero_smul, add_zero, sub_zero, abs_of_nonneg (by norm_num : (0:ℝ)≤1/2), hn] at hm
  convert hm using 1; ring

theorem normalized_reference_mean_sub_sq_le (s v L epsilon : ℝ) (z x : EuclideanSpace ℝ ι)
    (hv : 1 ≤ v) (hvhi : v ≤ 2) (hL : 0 ≤ L) (heps : 0 ≤ epsilon) (hepshi : epsilon ≤ 1/2)
    (hcov0 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hcov1 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) x)) ≤ L)
    (hJ : jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) x) ≤ ENNReal.ofReal epsilon) :
    ‖Channel.posteriorMean prior (s+Real.log v) x - v • Channel.posteriorMean prior s z‖^2 ≤ 20*L*epsilon := by
  have h := normalizedMean_sub_sq_le_jeffreys prior s v (by linarith) z x epsilon heps hepshi
    (by rw [jeffreysDiv_comm]; exact hJ)
  have hs : v^2 ≤ 4 := by nlinarith
  have hb : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) x)) +
      v^2*Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ 5*L := by
    have hm := mul_le_mul_of_nonneg_left hcov0 (sq_nonneg v)
    have hm' := mul_le_mul_of_nonneg_right hs hL
    linarith
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hb (show 0≤4*epsilon by positivity)])

theorem abs_jeffreys_posterior_shift_sub_le (s v c K R L epsilon : ℝ) (z x Δ : EuclideanSpace ℝ ι)
    (hv : 1 ≤ v) (hvhi : v ≤ 2) (heps : 0 ≤ epsilon) (hepshi : epsilon ≤ 1/2)
    (H : MixedTimeShiftConditions prior (s+Real.log v) x Δ c K R L)
    (hcov0 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hJ : jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) x) ≤ ENNReal.ofReal epsilon) :
    |(jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) (x+Δ))).toReal -
      (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) x)).toReal| ≤
      3*L*‖Δ‖^2 + ‖Δ‖*Real.sqrt (20*L*epsilon) + Real.sqrt (24*L*‖Δ‖^2) *
        Real.sqrt (variance (llr (Channel.posterior prior (s+Real.log v) x) (Channel.posterior prior s z))
          (Channel.posterior prior (s+Real.log v) x)) := by
  let u := s+Real.log v
  have hL : 0 ≤ L := by linarith [H.L_one]
  have hmean := normalized_reference_mean_sub_sq_le prior s v L epsilon z x hv hvhi hL heps hepshi hcov0 H.covariance_bound hJ
  have hmeanNorm : ‖Channel.posteriorMean prior u x - v • Channel.posteriorMean prior s z‖ ≤ Real.sqrt (20*L*epsilon) := by
    have h := Real.sqrt_le_sqrt hmean
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h
  have htriangle : ‖Channel.posteriorMean prior u (x+Δ) - v • Channel.posteriorMean prior s z‖ ≤
      3*L*‖Δ‖ + Real.sqrt (20*L*epsilon) := by
    have he : Channel.posteriorMean prior u (x+Δ) - v • Channel.posteriorMean prior s z =
        (Channel.posteriorMean prior u (x+Δ) - Channel.posteriorMean prior u x) +
          (Channel.posteriorMean prior u x - v • Channel.posteriorMean prior s z) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (H.mean_shift prior) hmeanNorm)
  have hi := (abs_real_inner_le_norm Δ _).trans (mul_le_mul_of_nonneg_left htriangle (norm_nonneg Δ))
  have hcs := abs_integral_llr_posterior_shift_sub_le prior s u c H.c_pos z x Δ (H.radial prior).1
  have hchi := Posterior.posteriorSpatialChiSq_toReal_le prior u c K R L H.c_pos H.R_nonneg H.L_one x Δ
    (H.displacement_radius.trans (min_le_left _ _)) (H.tail prior) (H.radial prior).1 (H.radial prior).2
    H.covariance_bound H.displacement_small
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hchi) (Real.sqrt_nonneg _))
  rw [toReal_jeffreys_posterior_shift_identity prior s u z x Δ]
  have hexp : Real.exp (u-s) = v := by dsimp [u]; rw [add_sub_cancel_left, Real.exp_log (by linarith : 0<v)]
  rw [hexp]
  have htri := abs_add_le ⟪Δ, Channel.posteriorMean prior u (x+Δ) - v • Channel.posteriorMean prior s z⟫
    ((∫ y, llr (Channel.posterior prior u x) (Channel.posterior prior s z) y ∂Channel.posterior prior u (x+Δ)) -
      ∫ y, llr (Channel.posterior prior u x) (Channel.posterior prior s z) y ∂Channel.posterior prior u x)
  have hab := add_le_add hi hcs'
  convert htri.trans hab using 1
  · congr 1; ring
  · ring

theorem abs_jeffreys_posterior_shift_sub_le_source (s v c K R L epsilon : ℝ) (z x Δ : EuclideanSpace ℝ ι)
    (hv : 1 ≤ v) (hvhi : v ≤ 2) (heps : 0 ≤ epsilon) (hepshi : epsilon ≤ 1/2)
    (H : MixedTimeShiftConditions prior (s+Real.log v) x Δ c K R L)
    (hcov0 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hJ : jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) x) ≤ ENNReal.ofReal epsilon)
    (hvar : variance (llr (Channel.posterior prior (s+Real.log v) x) (Channel.posterior prior s z))
      (Channel.posterior prior (s+Real.log v) x) ≤ 1) :
    |(jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) (x+Δ))).toReal -
      (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) x)).toReal| ≤
      3*L*‖Δ‖^2 + 9*‖Δ‖*Real.sqrt L := by
  have h := abs_jeffreys_posterior_shift_sub_le prior s v c K R L epsilon z x Δ hv hvhi heps hepshi H hcov0 hJ
  have hL : 0 ≤ L := by linarith [H.L_one]
  have hsL := Real.sq_sqrt hL
  have hs1 : Real.sqrt (20*L*epsilon) ≤ 4*Real.sqrt L := by
    have hs := Real.sq_sqrt (show 0≤20*L*epsilon by positivity)
    nlinarith [Real.sqrt_nonneg (20*L*epsilon), Real.sqrt_nonneg L,
      mul_le_mul_of_nonneg_left hepshi (show 0≤20*L by positivity)]
  have hs2 : Real.sqrt (24*L*‖Δ‖^2) ≤ 5*‖Δ‖*Real.sqrt L := by
    apply (Real.sqrt_le_left (by positivity : 0≤5*‖Δ‖*Real.sqrt L)).2
    rw [mul_pow, mul_pow, hsL]
    nlinarith [mul_nonneg hL (sq_nonneg ‖Δ‖)]
  have hsv : Real.sqrt (variance (llr (Channel.posterior prior (s+Real.log v) x) (Channel.posterior prior s z))
      (Channel.posterior prior (s+Real.log v) x)) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hvar
  have hm1 := mul_le_mul_of_nonneg_left hs1 (norm_nonneg Δ)
  have hm2 := mul_le_mul hs2 hsv (Real.sqrt_nonneg _) (by positivity : 0≤5*‖Δ‖*Real.sqrt L)
  exact h.trans (by nlinarith only [hm1, hm2])

theorem computedEuler_shift_norm_le (s h E : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hh : 0≤h) (hupper : 3*h≤Real.log 2) (hE : 0≤E)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E) :
    ‖(Real.exp (3*h)-1) • (cache-Channel.posteriorMean prior s z)‖ ≤ 6*h*E := by
  obtain ⟨hv, _, hdiff, _, _⟩ := exp_three_mul_scale_bounds h hh hupper
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0≤Real.exp (3*h)-1)]
  exact (mul_le_mul_of_nonneg_left hcache (by linarith)).trans (mul_le_mul_of_nonneg_right hdiff hE)

theorem jeffreys_computedEuler_le (s h c K R L epsilon E : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hh : 0≤h) (hupper : 3*h≤Real.log 2) (hE : 0≤E)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (heps : 0≤epsilon) (hepshi : epsilon≤1/2)
    (H : MixedTimeShiftConditions prior (s+Real.log (Real.exp (3*h)))
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)))
      ((Real.exp (3*h)-1) • (cache-Channel.posteriorMean prior s z)) c K R L)
    (hcov0 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hJ : jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+Real.log (Real.exp (3*h)))
        (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)))) ≤ ENNReal.ofReal epsilon)
    (hvar : variance (llr (Channel.posterior prior (s+Real.log (Real.exp (3*h)))
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)))) (Channel.posterior prior s z))
      (Channel.posterior prior (s+Real.log (Real.exp (3*h)))
        (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)))) ≤ 1) :
    (jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+Real.log (Real.exp (3*h))) (cachedEulerPoint z cache (Real.exp (3*h))))).toReal ≤
        epsilon + 108*L*(h*E)^2 + 54*h*E*Real.sqrt L := by
  obtain ⟨hv, hvhi, _, _, _⟩ := exp_three_mul_scale_bounds h hh hupper
  have hshift := abs_jeffreys_posterior_shift_sub_le_source prior s (Real.exp (3*h)) c K R L epsilon z
    (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)))
    ((Real.exp (3*h)-1) • (cache-Channel.posteriorMean prior s z)) hv hvhi heps hepshi H hcov0 hJ hvar
  have he : cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)) +
      (Real.exp (3*h)-1) • (cache-Channel.posteriorMean prior s z) =
      cachedEulerPoint z cache (Real.exp (3*h)) := by unfold cachedEulerPoint; module
  rw [he] at hshift
  have href := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
  rw [ENNReal.toReal_ofReal heps] at href
  have hn := computedEuler_shift_norm_le prior s h E z cache hh hupper hE hcache
  have hL : 0≤L := by linarith [H.L_one]
  have hquad := mul_self_le_mul_self (norm_nonneg _) hn
  have hmquad := mul_le_mul_of_nonneg_left hquad (show 0≤3*L by positivity)
  have hmlin := mul_le_mul_of_nonneg_right hn (show 0≤9*Real.sqrt L by positivity)
  have hdiff := (le_abs_self _).trans hshift
  nlinarith only [href, hdiff, hmquad, hmlin]

theorem jeffreys_computedEuler_completeness (s h c K R L E theta cTest L2 : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hh : 0≤h) (hupper : 3*h≤Real.log 2) (hE : 0≤E)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (htheta : 0≤theta) (hcTest : 0≤cTest) (hL2 : 0<L2) (hsmall : theta*cTest/L2≤1/2)
    (H : MixedTimeShiftConditions prior (s+Real.log (Real.exp (3*h)))
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)))
      ((Real.exp (3*h)-1) • (cache-Channel.posteriorMean prior s z)) c K R L)
    (hcov0 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hJ : jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+Real.log (Real.exp (3*h)))
        (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)))) ≤ ENNReal.ofReal (theta*cTest/L2))
    (hvar : variance (llr (Channel.posterior prior (s+Real.log (Real.exp (3*h)))
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)))) (Channel.posterior prior s z))
      (Channel.posterior prior (s+Real.log (Real.exp (3*h)))
        (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)))) ≤ 1)
    (hmargin : 108*L*(h*E)^2 + 54*h*E*Real.sqrt L ≤ theta*cTest/L2) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+Real.log (Real.exp (3*h))) (cachedEulerPoint z cache (Real.exp (3*h)))) ≤
      ENNReal.ofReal (2*theta*cTest/L2) := by
  have hbound := jeffreys_computedEuler_le prior s h c K R L (theta*cTest/L2) E z cache hh hupper hE hcache
    (by positivity) hsmall H hcov0 hJ hvar
  have hfinite : jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+Real.log (Real.exp (3*h))) (cachedEulerPoint z cache (Real.exp (3*h)))) ≠ ∞ :=
    (jeffreysDiv_ne_top_iff _ _).mpr ⟨Posterior.klDiv_posterior_pair_ne_top prior _ _ _ _,
      Posterior.klDiv_posterior_pair_ne_top prior _ _ _ _⟩
  rw [← ENNReal.ofReal_toReal hfinite]
  apply ENNReal.ofReal_le_ofReal
  rw [show 2*theta*cTest/L2 = 2*(theta*cTest/L2) by ring]
  linarith only [hbound, hmargin]

end SqrtDiffusion.Tests
