import SqrtDiffusion.Posterior.TwoPointMoments

/-! # Actual bilinear covariance of the normalized two-point interpolation -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {κ ι Ω : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Actual normalized first and second moments follow from the component laws' L2 moments. -/
theorem twoPointNormalizedDensity_weighted_moments
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hP : ∀ i, P i = positiveDensityLaw μ (ψ i))
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (Y : Ω → EuclideanSpace ℝ ι) (hYmeas : Measurable Y) (hY : ∀ i, MemLp Y 2 (P i))
    (hZ : 1 / 2 ≤ ‖twoPointPartition μ w ψ‖) :
    (∀ i, Integrable (fun x => twoPointNormalizedDensity μ w ψ x * (Y x i : ℂ)) μ) ∧
      (∀ i j, Integrable (fun x => twoPointNormalizedDensity μ w ψ x * (Y x i * Y x j : ℝ)) μ) ∧
      (∀ i j, Integrable (fun x => ‖twoPointNormalizedDensity μ w ψ x‖ * (Y x i * Y x j)) μ) := by
  let H := twoPointNormalizedDensity μ w ψ
  let s := fun x => 2 * ∑ k, (w k).re * ψ k x
  have hHmeas : Measurable H := (measurable_twoPointWeight w ψ hψmeas).div_const _
  have hYcoord (i : ι) : Measurable (fun x => Y x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hYmeas
  have hψsecond (k : κ) (i j : ι) : Integrable (fun x => ψ k x * (Y x i * Y x j)) μ := by
    simpa only [PiLp.zero_apply, sub_zero] using
      integrable_density_reference_coordinate_product (P k) (ψ k) (hP k) (hψmeas k)
        (fun x => (hpos k x).le) Y (hY k) 0 i j
  have hssecond (i j : ι) : Integrable (fun x => s x * (Y x i * Y x j)) μ := by
    have h := (integrable_mixture_coordinate_product Finset.univ (fun k => (w k).re) ψ Y
      (fun k _ => hψsecond k) i j).const_mul 2
    simpa only [s, mul_assoc] using h
  have hdom : ∀ᵐ x ∂μ, 0 ≤ ‖H x‖ ∧ ‖H x‖ ≤ s x :=
    Filter.Eventually.of_forall fun x => ⟨norm_nonneg _,
      twoPointNormalizedDensity_norm_domination w ψ hw hre hpos hZ x⟩
  have habssecond := integrable_weighted_coordinate_product_of_le (fun x => ‖H x‖) s Y
    hHmeas.norm hYcoord hdom hssecond
  have hHint := integrable_twoPointNormalizedDensity w ψ hw hre hψmeas hψ hpos
  exact ⟨integrable_complex_weighted_first_of_second H Y hHmeas hYcoord hHint.norm habssecond,
    fun i j => integrable_complex_coordinate_product_of_abs H Y i j hHmeas hYcoord (habssecond i j),
    habssecond⟩

/-- Each actual centered bilinear complex covariance entry is genuinely integrable. -/
theorem integrable_twoPointCenteredSecondMoment_entry
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hP : ∀ i, P i = positiveDensityLaw μ (ψ i))
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (Y : Ω → EuclideanSpace ℝ ι) (hYmeas : Measurable Y) (hY : ∀ i, MemLp Y 2 (P i))
    (hZ : 1 / 2 ≤ ‖twoPointPartition μ w ψ‖) (i j : ι) :
    Integrable (fun x => twoPointNormalizedDensity μ w ψ x *
      ((Y x i : ℂ) - complexWeightedMean μ (twoPointNormalizedDensity μ w ψ) Y i) *
      ((Y x j : ℂ) - complexWeightedMean μ (twoPointNormalizedDensity μ w ψ) Y j)) μ := by
  let H := twoPointNormalizedDensity μ w ψ
  let mi := complexWeightedMean μ H Y i
  let mj := complexWeightedMean μ H Y j
  obtain ⟨hfirst, hsecond, _⟩ := twoPointNormalizedDensity_weighted_moments P ψ hψmeas hψ hpos hP
    w hw hre Y hYmeas hY hZ
  have hiH := integrable_twoPointNormalizedDensity w ψ hw hre hψmeas hψ hpos
  have hi := ((hsecond i j).sub ((hfirst j).const_mul mi) |>.sub
    ((hfirst i).const_mul mj)).add (hiH.const_mul (mi * mj))
  exact hi.congr (Filter.Eventually.of_forall fun x => by
    change ((H x * ((Y x i * Y x j : ℝ) : ℂ) - mi * (H x * (Y x j : ℂ))) -
      mj * (H x * (Y x i : ℂ))) + (mi * mj) * H x =
        H x * ((Y x i : ℂ) - mi) * ((Y x j : ℂ) - mj)
    rw [Complex.ofReal_mul]
    ring)

/-- Covariance control around any real reference mean, with the exact rank-one scale. -/
theorem twoPoint_covariance_le_of_partition_bound
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i))
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (Y : Ω → EuclideanSpace ℝ ι) (hYmeas : Measurable Y) (hY : ∀ i, MemLp Y 2 (P i))
    (m₀ : EuclideanSpace ℝ ι) (B L : ℝ) (_hB : 0 ≤ B) (hL : 0 ≤ L)
    (hcov : ∀ i, Real.sqrt (frobeniusSq (realCenteredSecondMoment (P i) Y)) ≤ L)
    (hmean : ∀ i, ‖(∫ x, Y x ∂P i) - m₀‖ ≤ B * Real.sqrt L)
    (hZ : 1 / 2 ≤ ‖twoPointPartition μ w ψ‖) :
    complexFrobeniusNorm (complexCenteredSecondMoment μ (twoPointNormalizedDensity μ w ψ) Y) ≤
      6 * (1 + B ^ 2) * L := by
  let H := twoPointNormalizedDensity μ w ψ
  let U := fun x => Y x - m₀
  have hHmeas : Measurable H := (measurable_twoPointWeight w ψ hψmeas).div_const _
  have hUmeas : Measurable U := hYmeas.sub measurable_const
  have hUcoord (i : ι) : Measurable (fun x => U x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUmeas
  have hZne : twoPointPartition μ w ψ ≠ 0 := by intro h; rw [h, norm_zero] at hZ; norm_num at hZ
  have hHnorm : (∫ x, H x ∂μ) = 1 := integral_twoPointNormalizedDensity_eq_one w ψ hZne
  have hψsecond : ∀ k ∈ (Finset.univ : Finset κ), ∀ i j,
      Integrable (fun x => ψ k x * (U x i * U x j)) μ := by
    intro k _ i j
    exact integrable_density_reference_coordinate_product (P k) (ψ k) (hP k) (hψmeas k)
      (fun x => (hpos k x).le) Y (hY k) m₀ i j
  have hψmoment : ∀ k ∈ (Finset.univ : Finset κ),
      Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (ψ k) U)) ≤ (1 + B ^ 2) * L := by
    intro k _
    have h := sqrt_density_reference_secondMoment_le_covariance_add_mean_sq (P k) (ψ k) (hP k)
      (hψmeas k) (fun x => (hpos k x).le) (hψ k) (hmass k) Y hYmeas (hY k) m₀
    have hs := pow_le_pow_left₀ (norm_nonneg _) (hmean k) 2
    rw [mul_pow, Real.sq_sqrt hL] at hs
    exact h.trans (by nlinarith [hcov k])
  have hαmass : (∑ k, (w k).re) ≤ 1 := (re_sum_eq_one_of_sum_eq_one w hw).le
  have hdom : ∀ᵐ x ∂μ, ‖H x‖ ≤ 2 * ∑ k, (w k).re * ψ k x :=
    Filter.Eventually.of_forall (twoPointNormalizedDensity_norm_domination w ψ hw hre hpos hZ)
  have hcovariance := complex_covariance_le_of_domination Finset.univ (fun k => (w k).re) ψ H U
    hHmeas hUcoord (fun k _ => hre k) (fun k _ => hmass k) hψsecond
    (C := 2) (A := 1) (L := (1 + B ^ 2) * L) (by norm_num) (by norm_num) (by positivity)
    hαmass hψmoment hdom hHnorm
  have hHint := integrable_twoPointNormalizedDensity w ψ hw hre hψmeas hψ hpos
  have hfirstY := (twoPointNormalizedDensity_weighted_moments P ψ hψmeas hψ hpos hP
    w hw hre Y hYmeas hY hZ).1
  rw [show U = fun x => Y x - m₀ from rfl,
    complexCenteredSecondMoment_sub_const H Y m₀ hHint hfirstY hHnorm] at hcovariance
  convert hcovariance using 1; ring

variable [Nonempty κ]

/-- The actual-law covariance consumer discharges normalization from Hellinger smallness. -/
theorem twoPoint_covariance_le_of_hellinger
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (ε : ℝ)
    (hH : ∀ i j, SqrtDiffusion.squaredHellinger (P i) (P j) ≤ ε)
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K)
    (hsmall : (twoPointComparisonConstant K + 1) * (Fintype.card κ : ℝ) ^ 2 * Real.sqrt ε ≤ 1 / 2)
    (Y : Ω → EuclideanSpace ℝ ι) (hYmeas : Measurable Y) (hY : ∀ i, MemLp Y 2 (P i))
    (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hcov : ∀ i, Real.sqrt (frobeniusSq (realCenteredSecondMoment (P i) Y)) ≤ L)
    (hmean : ∀ i j, ‖(∫ x, Y x ∂P i) - (∫ x, Y x ∂P j)‖ ≤ B * Real.sqrt L) :
    complexFrobeniusNorm (complexCenteredSecondMoment μ (twoPointNormalizedDensity μ w ψ) Y) ≤
      6 * (1 + B ^ 2) * L := by
  let i₀ := Classical.choice (inferInstance : Nonempty κ)
  have hZ := twoPointPartition_norm_ge_half_of_hellinger P ψ hψmeas hψ hpos hmass hP ε hH w hw hre K hK hsmall
  exact twoPoint_covariance_le_of_partition_bound P ψ hψmeas hψ hpos hmass hP w hw hre Y hYmeas hY
    (∫ x, Y x ∂P i₀) B L hB hL hcov (fun i => hmean i i₀) hZ

end SqrtDiffusion.Posterior
