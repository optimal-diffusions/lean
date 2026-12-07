import SqrtDiffusion.Posterior.ChannelComplexTiltRecentering
import SqrtDiffusion.Posterior.ChannelComplexTiltObservables
import SqrtDiffusion.Posterior.HullInterpolation

/-!
# Local posterior neighbourhood of a starting point (manuscript `lem:local-posterior`)

Faithful packaging, for the actual Gaussian channel posterior `ν_{s,z} = Channel.posterior prior s z`,
of the manuscript's local continuation statement used by the fine step:

* The local moment bound `eq:local-moments` at `(s,z)` is `LocalMoments prior s z c C d₁`, i.e. the
  actual exponential moment bound `PosteriorExpMoment prior s z c (C * d₁)` with the explicit absolute
  constants `c > 0`, `C ≥ 1` (the manuscript's `c`, `C`) and `d₁ ≥ 1`.
* The absolute small constant is `c₁ = fineLocalRadius c C = r(c) / (2C)`, `r(c) = eulerTiltCommonRadius c`.
* The complex neighbourhood is `|τ| ≤ c₁ / d₁`, `|Δ| ≤ c₁ / √d₁` (`fineLocalDomain`).  It contains complex
  `τ` with negative real part, so the small extension to times before `s` is included.

Nothing is assumed beyond `LocalMoments`; all constants are those of the T3 theorems
`channelComplexTilt_source_bounds` and `channelComplexTilt_source_recentered_exponential_bound`
and of the new real-time recentering bound `fineLocal_real_time_moment`.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The manuscript's small absolute constant `c₁` of `lem:local-posterior`, for the constants
`c`, `C` of `eq:local-moments`. -/
def fineLocalRadius (c C : ℝ) : ℝ := channelComplexTiltSourceRadius c C

omit [Fintype ι] [IsProbabilityMeasure prior] in
theorem fineLocalRadius_eq (c C : ℝ) :
    fineLocalRadius c C = eulerTiltCommonRadius c / (2 * C) := rfl

theorem fineLocalRadius_pos {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) : 0 < fineLocalRadius c C :=
  channelComplexTiltSourceRadius_pos hc hC

theorem fineLocalRadius_le_half {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    fineLocalRadius c C ≤ 1 / 2 := by
  unfold fineLocalRadius channelComplexTiltSourceRadius
  have h1 := eulerTiltCommonRadius_le_one c
  have hr := eulerTiltCommonRadius_pos hc
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The complex neighbourhood `|τ| ≤ c₁/d₁`, `|Δ| ≤ c₁/√d₁` of `lem:local-posterior`(a). -/
def fineLocalDomain (c₁ d₁ : ℝ) : Set (EulerTiltParameter ι) :=
  {p | ‖p.1‖ ≤ c₁ / d₁ ∧ ‖p.2‖ ≤ c₁ / Real.sqrt d₁}

omit [IsProbabilityMeasure prior] in
theorem mem_fineLocalDomain_iff {c₁ d₁ : ℝ} {p : EulerTiltParameter ι} :
    p ∈ fineLocalDomain (ι := ι) c₁ d₁ ↔ ‖p.1‖ ≤ c₁ / d₁ ∧ ‖p.2‖ ≤ c₁ / Real.sqrt d₁ := Iff.rfl

/-- The local neighbourhood lies in the closed half-radius domain of T3 with `K = C d₁`. -/
theorem fineLocalDomain_subset_closed {c C d₁ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) :
    fineLocalDomain (ι := ι) (fineLocalRadius c C) d₁ ⊆ channelComplexTiltClosedDomain (C * d₁) c :=
  fun _ hp => channelComplexTilt_source_mem_closed hc hC hd₁ hp.1 hp.2

/-- The neighbourhood lies in the open working domain, where all continuations are holomorphic. -/
theorem fineLocalDomain_subset_working {c C d₁ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) :
    fineLocalDomain (ι := ι) (fineLocalRadius c C) d₁ ⊆ eulerTiltWorkingDomain (C * d₁) c :=
  fun _ hp => channelComplexTiltClosedDomain_subset_working (by nlinarith) hc
    (fineLocalDomain_subset_closed hc hC hd₁ hp)

/-- The local moment bound `eq:local-moments` at `(s,z)`:
`E_s exp{c(|Y_s - m_s|² + |r_s·(Y_s - m_s)|)} ≤ e^{C d₁}`, genuinely integrable. -/
def LocalMoments (s : ℝ) (z : EuclideanSpace ℝ ι) (c C d₁ : ℝ) : Prop :=
  PosteriorExpMoment prior s z c (C * d₁)

theorem localMoments_iff (s : ℝ) (z : EuclideanSpace ℝ ι) (c C d₁ : ℝ) :
    LocalMoments prior s z c C d₁ ↔
      Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
        (Channel.posterior prior s z) ∧
      (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
        ∂Channel.posterior prior s z) ≤ Real.exp (C * d₁) := Iff.rfl

/-! ### (a) Analytic continuation -/

/-- Normalization of the continued posterior density on the whole local neighbourhood. -/
theorem fineLocal_control (s : ℝ) (z : EuclideanSpace ℝ ι) {c C d₁ : ℝ} (hc : 0 < c) (hC : 1 ≤ C)
    (hd₁ : 1 ≤ d₁) (hm : LocalMoments prior s z c C d₁) {p : EulerTiltParameter ι}
    (hp : p ∈ fineLocalDomain (fineLocalRadius c C) d₁) :
    Integrable (fun x => Complex.exp (channelComplexTiltExponent prior s z p x))
      (Channel.posterior prior s z) ∧
    1 / 2 ≤ ‖channelComplexTiltPartition prior s z p‖ ∧
    channelComplexTiltPartition prior s z p ≠ 0 ∧
    Integrable (channelComplexTiltDensity prior s z p) (Channel.posterior prior s z) ∧
    (∫ x, channelComplexTiltDensity prior s z p x ∂Channel.posterior prior s z) = 1 := by
  have hw := fineLocalDomain_subset_working (ι := ι) hc hC hd₁ hp
  exact channelComplexTilt_control prior s z (by nlinarith) hc hw.1.le hw.2.le hm.1 hm.2

/-- Joint complex Fréchet differentiability of the continued mean, every covariance entry and the
density at every `x`, at every point of the open working domain (which contains the local
neighbourhood).  The real posterior is recovered by `fineLocal_real_restriction`. -/
theorem fineLocal_hasFDerivAt (s : ℝ) (z : EuclideanSpace ℝ ι) {c C d₁ : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hm : LocalMoments prior s z c C d₁) {p : EulerTiltParameter ι}
    (hp : p ∈ eulerTiltWorkingDomain (C * d₁) c) :
    HasFDerivAt (channelComplexTiltMean prior s z)
      (fderiv ℂ (channelComplexTiltMean prior s z) p) p ∧
    (∀ i j, HasFDerivAt (fun q => channelComplexTiltCovariance prior s z q i j)
      (fderiv ℂ (fun q => channelComplexTiltCovariance prior s z q i j) p) p) ∧
    (∀ x, HasFDerivAt (fun q => channelComplexTiltDensity prior s z q x)
      (fderiv ℂ (fun q => channelComplexTiltDensity prior s z q x) p) p) := by
  have hK : 1 ≤ C * d₁ := by nlinarith
  exact ⟨hasFDerivAt_channelComplexTiltMean prior s z hK hc hm.1 hm.2 hp,
    fun i j => hasFDerivAt_channelComplexTiltCovariance prior s z hK hc hm.1 hm.2 hp i j,
    fun x => hasFDerivAt_channelComplexTiltDensity prior s z x hK hc hm.1 hm.2 hp⟩

/-- Holomorphy on the open neighbourhood `W = eulerTiltWorkingDomain (C d₁) c ⊇ fineLocalDomain`. -/
theorem fineLocal_differentiableOn (s : ℝ) (z : EuclideanSpace ℝ ι) {c C d₁ : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hm : LocalMoments prior s z c C d₁) :
    IsOpen (eulerTiltWorkingDomain (ι := ι) (C * d₁) c) ∧
    fineLocalDomain (ι := ι) (fineLocalRadius c C) d₁ ⊆ eulerTiltWorkingDomain (C * d₁) c ∧
    DifferentiableOn ℂ (channelComplexTiltMean prior s z) (eulerTiltWorkingDomain (C * d₁) c) ∧
    (∀ i j, DifferentiableOn ℂ (fun q => channelComplexTiltCovariance prior s z q i j)
      (eulerTiltWorkingDomain (C * d₁) c)) ∧
    (∀ x, DifferentiableOn ℂ (fun q => channelComplexTiltDensity prior s z q x)
      (eulerTiltWorkingDomain (C * d₁) c)) := by
  refine ⟨isOpen_eulerTiltWorkingDomain _ _, fineLocalDomain_subset_working hc hC hd₁, ?_, ?_, ?_⟩
  · intro p hp
    exact (fineLocal_hasFDerivAt prior s z hc hC hd₁ hm hp).1.differentiableAt.differentiableWithinAt
  · intro i j p hp
    exact ((fineLocal_hasFDerivAt prior s z hc hC hd₁ hm hp).2.1 i j).differentiableAt.differentiableWithinAt
  · intro x p hp
    exact ((fineLocal_hasFDerivAt prior s z hc hC hd₁ hm hp).2.2 x).differentiableAt.differentiableWithinAt

/-- Scalar analyticity along every holomorphic parameter path `θ ↦ (τ(θ), Δ(θ))` that stays in the
working domain (for instance, in the local neighbourhood): mean, covariance entries, density. -/
theorem fineLocal_analyticOnNhd_path (s : ℝ) (z : EuclideanSpace ℝ ι) {c C d₁ : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hm : LocalMoments prior s z c C d₁)
    {g : ℂ → EulerTiltParameter ι} {a : Set ℂ} (ha : IsOpen a) (hg : DifferentiableOn ℂ g a)
    (hmap : Set.MapsTo g a (eulerTiltWorkingDomain (C * d₁) c)) :
    AnalyticOnNhd ℂ (fun θ => channelComplexTiltMean prior s z (g θ)) a ∧
    (∀ i j, AnalyticOnNhd ℂ (fun θ => channelComplexTiltCovariance prior s z (g θ) i j) a) ∧
    (∀ x, AnalyticOnNhd ℂ (fun θ => channelComplexTiltDensity prior s z (g θ) x) a) := by
  have hK : 1 ≤ C * d₁ := by nlinarith
  exact ⟨analyticOnNhd_channelComplexTiltMean_path prior s z hK hc hm.1 hm.2 ha hg hmap,
    fun i j => analyticOnNhd_channelComplexTiltCovariance_path prior s z hK hc hm.1 hm.2 ha hg hmap i j,
    fun x => analyticOnNhd_channelComplexTiltDensity_path prior s z hK hc hm.1 hm.2 ha hg hmap x⟩

/-- Weak formulation of the analytic continuation of the posterior: for every bounded measurable
observable `f` the continued expectation `E_{ν_{u,x}} f` is holomorphic on the working domain. -/
theorem fineLocal_expectation_differentiableOn (s : ℝ) (z : EuclideanSpace ℝ ι) {c C d₁ : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hm : LocalMoments prior s z c C d₁)
    (f : EuclideanSpace ℝ ι → ℂ) (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, ‖f x‖ ≤ B) :
    DifferentiableOn ℂ (channelComplexTiltExpectation prior s z f)
      (eulerTiltWorkingDomain (C * d₁) c) := by
  have hK : 1 ≤ C * d₁ := by nlinarith
  intro p hp
  exact (hasFDerivAt_channelComplexTiltExpectation prior s z f hf hB hfb hK hc hm.1 hm.2
    hp).differentiableAt.differentiableWithinAt

/-- At real parameters the continuation is the actual posterior at the Euler point
`x = z + (e^τ - 1) m_s + Δ` (no moment hypothesis is needed): the law, its mean and its covariance. -/
theorem fineLocal_real_restriction (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) =
      positiveWeightMeasure (Channel.posterior prior s z)
        (fun x => (channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x).re) ∧
    channelComplexTiltMean prior s z (channelComplexRealParameter τ Δ) =
      realEuclideanComplexification
        (Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ)) ∧
    (∀ i j, channelComplexTiltCovariance prior s z (channelComplexRealParameter τ Δ) i j =
      Complex.ofReal (channelCovarianceMatrix prior (s + τ) (channelEulerPoint prior s τ z Δ) i j)) :=
  ⟨posterior_channelComplexTiltDensity_real prior s τ z Δ, channelComplexTiltMean_real prior s τ z Δ,
    channelComplexTiltCovariance_real prior s τ z Δ⟩

/-! ### (b) Mean and covariance bounds with explicit constants -/

/-- Mean constant of `eq:local-bounds`, time part: `3456 C^{3/2} / c^{3/2}`. -/
def fineLocalMeanTimeConstant (c C : ℝ) : ℝ := 3456 * C * Real.sqrt C / (c * Real.sqrt c)

/-- Mean constant of `eq:local-bounds`, spatial part: `1152 C / c`. -/
def fineLocalMeanSpaceConstant (c C : ℝ) : ℝ := 1152 * C / c

/-- Covariance constant of `eq:local-bounds`: `270 C / c`. -/
def fineLocalCovConstant (c C : ℝ) : ℝ := 270 * C / c

/-- `lem:local-posterior`(b) on the complex neighbourhood, with explicit constants:
`|m_u(x) - v m_s| ≤ A|τ| d₁^{3/2} + B|Δ| d₁` and `|C_u(x)|_F ≤ D d₁`, where `v = e^τ`. -/
theorem fineLocal_bounds (s : ℝ) (z : EuclideanSpace ℝ ι) {c C d₁ : ℝ} (hc : 0 < c) (hC : 1 ≤ C)
    (hd₁ : 1 ≤ d₁) (hm : LocalMoments prior s z c C d₁) {p : EulerTiltParameter ι}
    (hp : p ∈ fineLocalDomain (fineLocalRadius c C) d₁) :
    ‖channelComplexTiltMean prior s z p - Complex.exp p.1 •
      realEuclideanComplexification (Channel.posteriorMean prior s z)‖ ≤
      fineLocalMeanTimeConstant c C * ‖p.1‖ * (d₁ * Real.sqrt d₁) +
        fineLocalMeanSpaceConstant c C * ‖p.2‖ * d₁ ∧
    complexFrobeniusNorm (channelComplexTiltCovariance prior s z p) ≤ fineLocalCovConstant c C * d₁ := by
  obtain ⟨h1, h2⟩ := channelComplexTilt_source_bounds prior s z hc hC hd₁ hm.1 hm.2 hp.1 hp.2
  refine ⟨?_, ?_⟩
  · refine h1.trans_eq ?_
    unfold fineLocalMeanTimeConstant fineLocalMeanSpaceConstant
    ring
  · refine h2.trans_eq ?_
    unfold fineLocalCovConstant
    ring

/-- The same bounds for the actual real posterior at the Euler point `x = z + (e^τ - 1) m_s + Δ`,
for real `τ` (either sign) and real `Δ` in the neighbourhood. -/
theorem fineLocal_real_bounds (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) {c C d₁ : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hm : LocalMoments prior s z c C d₁)
    (hτ : |τ| ≤ fineLocalRadius c C / d₁) (hΔ : ‖Δ‖ ≤ fineLocalRadius c C / Real.sqrt d₁) :
    ‖Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
        Real.exp τ • Channel.posteriorMean prior s z‖ ≤
      fineLocalMeanTimeConstant c C * |τ| * (d₁ * Real.sqrt d₁) +
        fineLocalMeanSpaceConstant c C * ‖Δ‖ * d₁ ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + τ)
      (channelEulerPoint prior s τ z Δ))) ≤ fineLocalCovConstant c C * d₁ := by
  have hp : channelComplexRealParameter τ Δ ∈ fineLocalDomain (fineLocalRadius c C) d₁ := by
    refine ⟨?_, ?_⟩
    · simpa only [channelComplexRealParameter, Complex.norm_real, Real.norm_eq_abs] using hτ
    · simpa only [channelComplexRealParameter, realEuclideanComplexification.norm_map] using hΔ
  obtain ⟨h1, h2⟩ := fineLocal_bounds prior s z hc hC hd₁ hm hp
  have hn1 : ‖(channelComplexRealParameter τ Δ).1‖ = |τ| := by
    simp [channelComplexRealParameter, Complex.norm_real]
  have hn2 : ‖(channelComplexRealParameter τ Δ).2‖ = ‖Δ‖ := by
    simp [channelComplexRealParameter]
  rw [hn1, hn2] at h1
  constructor
  · rw [channelComplexTiltMean_real] at h1
    have heq : realEuclideanComplexification
        (Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ)) -
        Complex.exp (channelComplexRealParameter τ Δ).1 •
          realEuclideanComplexification (Channel.posteriorMean prior s z) =
        realEuclideanComplexification (Channel.posteriorMean prior (s + τ)
          (channelEulerPoint prior s τ z Δ) - Real.exp τ • Channel.posteriorMean prior s z) := by
      simp only [channelComplexRealParameter, map_sub, map_smul]
      rw [← Complex.ofReal_exp]
      rfl
    rw [heq, LinearIsometry.norm_map] at h1
    exact h1
  · have heq : channelComplexTiltCovariance prior s z (channelComplexRealParameter τ Δ) =
        fun i j => ((channelCovarianceMatrix prior (s + τ) (channelEulerPoint prior s τ z Δ) i j : ℝ) : ℂ) := by
      funext i j
      exact channelComplexTiltCovariance_real prior s τ z Δ i j
    rw [heq, complexFrobeniusNorm, complexFrobeniusSq_ofReal] at h2
    exact h2

/-! ### (c) Real recentering -/

/-- `lem:local-posterior`(c): for real `Δ` in the neighbourhood, `eq:local-moments` holds at
`(s, z + Δ)` with constants `(c/6, (17+c) C)` (mean and denoising residual at `z + Δ`). -/
theorem fineLocal_spatial_recentered (s : ℝ) (z Δ : EuclideanSpace ℝ ι) {c C d₁ : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hΔ : ‖Δ‖ ≤ fineLocalRadius c C / Real.sqrt d₁)
    (hm : LocalMoments prior s z c C d₁) :
    LocalMoments prior s (z + Δ) (c / 6) ((17 + c) * C) d₁ := by
  have h := channelComplexTilt_source_recentered_exponential_bound prior s z Δ hc hC hd₁ hΔ hm.1 hm.2
  exact ⟨h.1, h.2⟩

/-- Elementary core of the real-time recentering: rescaling the centered fluctuation by `v ∈ (0,3]`
and the mean shift of the residual by `v` costs a factor `12` and the size of the shift. -/
theorem eulerTiltStatistic_scaled_recenter_le {v : ℝ} (hv0 : 0 < v) (hv3 : v ≤ 3)
    (r Δ ζ U : EuclideanSpace ℝ ι) :
    eulerTiltStatistic (r + Δ - v • ζ) (v • (U - ζ)) ≤
      12 * eulerTiltStatistic (r + Δ - ζ) (U - ζ) + 3 * ‖ζ‖ ^ 2 := by
  have hR : r + Δ - v • ζ = (r + Δ - ζ) - (v - 1) • ζ := by module
  rw [hR]
  generalize r + Δ - ζ = R0
  generalize U - ζ = W
  unfold eulerTiltStatistic
  have hinner : ⟪R0 - (v - 1) • ζ, v • W⟫ = v * (⟪R0, W⟫ - (v - 1) * ⟪ζ, W⟫) := by
    rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left]
  rw [hinner, norm_smul, Real.norm_eq_abs, abs_of_pos hv0, abs_mul, abs_of_pos hv0]
  have hb : |⟪ζ, W⟫| ≤ ‖ζ‖ * ‖W‖ := abs_real_inner_le_norm _ _
  have hv1 : |v - 1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hab : |⟪R0, W⟫ - (v - 1) * ⟪ζ, W⟫| ≤ |⟪R0, W⟫| + 2 * (‖ζ‖ * ‖W‖) := by
    calc |⟪R0, W⟫ - (v - 1) * ⟪ζ, W⟫| ≤ |⟪R0, W⟫| + |(v - 1) * ⟪ζ, W⟫| := abs_sub _ _
      _ = |⟪R0, W⟫| + |v - 1| * |⟪ζ, W⟫| := by rw [abs_mul]
      _ ≤ |⟪R0, W⟫| + 2 * (‖ζ‖ * ‖W‖) := by
        gcongr
  have hv9 : v ^ 2 ≤ 9 := by nlinarith
  have h1 : (v * ‖W‖) ^ 2 ≤ 9 * ‖W‖ ^ 2 := by
    calc (v * ‖W‖) ^ 2 = v ^ 2 * ‖W‖ ^ 2 := by ring
      _ ≤ 9 * ‖W‖ ^ 2 := by gcongr
  have h2 : v * |⟪R0, W⟫ - (v - 1) * ⟪ζ, W⟫| ≤ 3 * (|⟪R0, W⟫| + 2 * (‖ζ‖ * ‖W‖)) :=
    mul_le_mul hv3 hab (abs_nonneg _) (by norm_num)
  have h3 : 6 * (‖ζ‖ * ‖W‖) ≤ 3 * ‖ζ‖ ^ 2 + 3 * ‖W‖ ^ 2 := by
    nlinarith [sq_nonneg (‖ζ‖ - ‖W‖)]
  nlinarith [abs_nonneg ⟪R0, W⟫, norm_nonneg W]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → EuclideanSpace ℝ ι}

/-- Abstract real-time recentering: for the positive weight `w` (an `L²` density with `∫ w² ≤ 4`)
and the scale factor `v ∈ (0,3]`, the rescaled recentered statistic has an exponential moment under the
weighted law, with constants `(c/72, (18+c)K)`. -/
theorem positiveWeightMeasure_scaled_recentered_exponential_bound [IsProbabilityMeasure μ]
    (r Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ ≤ 1) (hU : Measurable U) {w : Ω → ℝ}
    (hwm : Measurable w) (hw : MemLp w 2 μ) (hwsq : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ 4)
    (hwnonneg : ∀ᵐ x ∂μ, 0 ≤ w x) (hwnorm : (∫ x, w x ∂μ) = 1)
    {K c v : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hv0 : 0 < v) (hv3 : v ≤ 3)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    let ν := positiveWeightMeasure μ w
    let ζ := ∫ x, U x ∂ν
    Integrable (fun x => Real.exp ((c / 72) * eulerTiltStatistic (r + Δ - v • ζ) (v • (U x - ζ)))) ν ∧
    (∫ x, Real.exp ((c / 72) * eulerTiltStatistic (r + Δ - v • ζ) (v • (U x - ζ))) ∂ν) ≤
      Real.exp ((18 + c) * K) := by
  intro ν ζ
  obtain ⟨_, _, hiF, hF⟩ := positiveWeightMeasure_recentered_exponential_bound r Δ hΔ hU hwm hw hwsq
    hwnonneg hwnorm hK hc hexp hmoment
  have hmean : (∫ x, U x ∂ν) = ∫ x, w x • U x ∂μ :=
    integral_positiveWeightMeasure_eq_weighted w U hwm hwnonneg
  have hζ : ‖ζ‖ ^ 2 ≤ 20 * K / c := by
    change ‖∫ x, U x ∂ν‖ ^ 2 ≤ _
    rw [hmean]
    exact (real_weighted_mean_eulerTilt_bound r hU hw hwsq hK hc hexp hmoment).2
  change Integrable (fun x => Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ))) ν at hiF
  change (∫ x, Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ)) ∂ν) ≤ _ at hF
  have hpoint (x : Ω) : Real.exp ((c / 72) * eulerTiltStatistic (r + Δ - v • ζ) (v • (U x - ζ))) ≤
      Real.exp (5 * K / 6) * Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := eulerTiltStatistic_scaled_recenter_le hv0 hv3 r Δ ζ (U x)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c / 72)
    have hz := mul_le_mul_of_nonneg_left hζ (by positivity : 0 ≤ c / 24)
    have heq : c / 24 * (20 * K / c) = 5 * K / 6 := by field_simp; ring
    nlinarith
  have hmeas : Measurable (fun x => Real.exp ((c / 72) *
      eulerTiltStatistic (r + Δ - v • ζ) (v • (U x - ζ)))) :=
    ((measurable_eulerTiltStatistic (r + Δ - v • ζ) ((hU.sub_const ζ).const_smul v)).const_mul (c / 72)).exp
  have hi : Integrable (fun x => Real.exp ((c / 72) *
      eulerTiltStatistic (r + Δ - v • ζ) (v • (U x - ζ)))) ν := by
    apply (hiF.const_mul (Real.exp (5 * K / 6))).mono' hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hpoint x)
  refine ⟨hi, ?_⟩
  calc (∫ x, Real.exp ((c / 72) * eulerTiltStatistic (r + Δ - v • ζ) (v • (U x - ζ))) ∂ν)
      ≤ ∫ x, Real.exp (5 * K / 6) * Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ)) ∂ν :=
        integral_mono hi (hiF.const_mul _) hpoint
    _ = Real.exp (5 * K / 6) * ∫ x, Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ)) ∂ν :=
        integral_const_mul _ _
    _ ≤ Real.exp (5 * K / 6) * Real.exp ((17 + c) * K) :=
        mul_le_mul_of_nonneg_left hF (Real.exp_nonneg _)
    _ = Real.exp (5 * K / 6 + (17 + c) * K) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((18 + c) * K) := by
        apply Real.exp_le_exp.mpr
        nlinarith

/-- Real-time recentering for the actual channel: at real `τ` (either sign) and real `Δ` in the
working radii, the actual posterior at the Euler point `x = z + (e^τ - 1) m_s + Δ` satisfies the
exponential moment bound `eq:exp-moment` (time `s + τ`, mean and denoising residual at `x`) with
constants `(c/72, (18+c)K)`.  This is the real-time analogue of `fineLocal_spatial_recentered`. -/
theorem channelComplexTilt_real_time_exponential_bound (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : |τ| ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z))
    (hmoment : (∫ x, Real.exp (c * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ) (c / 72) ((18 + c) * K) := by
  have hp1 : ‖(channelComplexRealParameter τ Δ).1‖ ≤ eulerTiltCommonRadius c / K := by
    simpa only [channelComplexRealParameter, Complex.norm_real, Real.norm_eq_abs] using hτ
  have hp2 : ‖(channelComplexRealParameter τ Δ).2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K := by
    simpa only [channelComplexRealParameter, realEuclideanComplexification.norm_map] using hΔ
  have hUm := measurable_channelComplexTilt_signal prior s z
  have hctrl := channelComplexTilt_control prior s z hK hc hp1 hp2 hexp hmoment
  have hHm := measurable_channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ)
  let w : EuclideanSpace ℝ ι → ℝ := fun x =>
    (channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x).re
  have hwm : Measurable w := Complex.measurable_re.comp hHm
  have hcast (x : EuclideanSpace ℝ ι) :
      (w x : ℂ) = channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x := by
    dsimp only [w]
    rw [channelComplexTiltDensity_real]
    simp
  have hnormEq (x : EuclideanSpace ℝ ι) :
      ‖w x‖ = ‖channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) x‖ := by
    rw [← hcast x, Complex.norm_real]
  have hL2 := memLp_normalized_eulerTiltWeight (z - Channel.posteriorMean prior s z) hUm hK hc hp1 hp2 hexp
  have hwL2 : MemLp w 2 (Channel.posterior prior s z) :=
    hL2.of_le hwm.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => (hnormEq x).le))
  have hwsq : (∫ x, ‖w x‖ ^ 2 ∂Channel.posterior prior s z) ≤ 4 := by
    have h := integral_sq_norm_normalized_eulerTiltWeight_le_four (z - Channel.posteriorMean prior s z)
      hUm hK hc hp1 hp2 hexp hmoment
    simp_rw [hnormEq]
    exact h
  have hwnonneg : ∀ᵐ x ∂Channel.posterior prior s z, 0 ≤ w x :=
    Filter.Eventually.of_forall (fun x => by
      dsimp only [w]
      rw [channelComplexTiltDensity_real]
      exact div_nonneg (Real.exp_nonneg _) (channelEuler_partition_pos prior s τ z Δ).le)
  have hwnorm : (∫ x, w x ∂Channel.posterior prior s z) = 1 := by
    have h1 : (((∫ x, w x ∂Channel.posterior prior s z : ℝ)) : ℂ) = 1 := by
      rw [← integral_complex_ofReal]
      simp_rw [hcast]
      exact hctrl.2.2.2.2
    exact_mod_cast h1
  have hΔone : ‖Δ‖ ≤ 1 := by
    have hsK : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hK
    have h := (le_div_iff₀ (Real.sqrt_pos.2 (by linarith : 0 < K))).mp hΔ
    have hR := eulerTiltCommonRadius_le_one c
    nlinarith [norm_nonneg Δ]
  have hv3 : Real.exp τ ≤ 3 := by
    have hτ1 : τ ≤ 1 := by
      have hK' : eulerTiltCommonRadius c / K ≤ 1 := by
        rw [div_le_one (by linarith)]
        have := eulerTiltCommonRadius_le_one c
        linarith
      exact (le_abs_self τ).trans (hτ.trans hK')
    exact (Real.exp_le_exp.mpr hτ1).trans Real.exp_one_lt_three.le
  have hmain := positiveWeightMeasure_scaled_recentered_exponential_bound
    (z - Channel.posteriorMean prior s z) Δ hΔone hUm hwm hwL2 hwsq hwnonneg hwnorm hK hc
    (Real.exp_pos τ) hv3 hexp hmoment
  have hν : positiveWeightMeasure (Channel.posterior prior s z) w =
      Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) :=
    (posterior_channelComplexTiltDensity_real prior s τ z Δ).symm
  have hζ : (∫ x, Channel.posteriorFluctuation prior s z x
      ∂positiveWeightMeasure (Channel.posterior prior s z) w) = channelEulerTiltMean prior s τ z Δ := by
    rw [hν]
    exact (channelEulerTiltMean_eq_integral_later prior s τ z Δ).symm
  dsimp only at hmain
  rw [hζ, hν] at hmain
  have hres : channelEulerPoint prior s τ z Δ -
      Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) =
      (z - Channel.posteriorMean prior s z) + Δ - Real.exp τ • channelEulerTiltMean prior s τ z Δ := by
    rw [posteriorMean_channelEuler]
    unfold channelEulerPoint
    module
  have hstat (y : EuclideanSpace ℝ ι) :
      channelExpMomentStatistic prior (s + τ) (channelEulerPoint prior s τ z Δ) y =
        eulerTiltStatistic ((z - Channel.posteriorMean prior s z) + Δ -
          Real.exp τ • channelEulerTiltMean prior s τ z Δ)
          (Real.exp τ • (Channel.posteriorFluctuation prior s z y - channelEulerTiltMean prior s τ z Δ)) := by
    unfold channelExpMomentStatistic
    rw [hres, channelEuler_fluctuation_later]
  unfold PosteriorExpMoment
  simp_rw [hstat]
  exact hmain

/-- Source-scaled real-time recentering: for real `τ` (of either sign) with `|τ| ≤ c₁/d₁` and real `Δ`
with `|Δ| ≤ c₁/√d₁`, the exponential moment bound `eq:local-moments`-type holds at the actual real
posterior `ν_{s+τ,x}`, `x = z + (e^τ - 1) m_s + Δ`, with constants `(c/72, (18+c)C)` and the same `d₁`. -/
theorem fineLocal_real_time_moment (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) {c C d₁ : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hm : LocalMoments prior s z c C d₁)
    (hτ : |τ| ≤ fineLocalRadius c C / d₁) (hΔ : ‖Δ‖ ≤ fineLocalRadius c C / Real.sqrt d₁) :
    LocalMoments prior (s + τ) (channelEulerPoint prior s τ z Δ) (c / 72) ((18 + c) * C) d₁ := by
  have hp : channelComplexRealParameter τ Δ ∈ fineLocalDomain (fineLocalRadius c C) d₁ := by
    refine ⟨?_, ?_⟩
    · simpa only [channelComplexRealParameter, Complex.norm_real, Real.norm_eq_abs] using hτ
    · simpa only [channelComplexRealParameter, realEuclideanComplexification.norm_map] using hΔ
  have hw := fineLocalDomain_subset_working (ι := ι) hc hC hd₁ hp
  have hK : 1 ≤ C * d₁ := by nlinarith
  have h := channelComplexTilt_real_time_exponential_bound prior s τ z Δ hK hc
    (by simpa only [channelComplexRealParameter, Complex.norm_real, Real.norm_eq_abs] using hw.1.le)
    (by simpa only [channelComplexRealParameter, realEuclideanComplexification.norm_map] using hw.2.le)
    hm.1 hm.2
  simpa only [LocalMoments, mul_assoc] using h

end SqrtDiffusion.Posterior
