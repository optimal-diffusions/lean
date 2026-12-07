import SqrtDiffusion.Posterior.InterpolationKL
import SqrtDiffusion.Probability.MeanHellinger

/-!
# Actual finite-KL interpolation covariance assembly

The actual unhalved Hellinger distance and scalar mean comparison are reused
from Probability.MeanHellinger. No alternate distance definition is introduced.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The reference square-root density is genuinely one almost everywhere. -/
theorem sqrtDensity_self_ae : Probability.sqrtDensity μ μ =ᵐ[μ] fun _ => 1 := by
  filter_upwards [μ.rnDeriv_self] with x hx
  simp [Probability.sqrtDensity, hx]

theorem sqrt_exp_eq_exp_half (θ : ℝ) : Real.sqrt (Real.exp θ) = Real.exp (θ / 2) := by
  have hs := Real.sq_sqrt (Real.exp_nonneg θ)
  have heq : (Real.exp (θ / 2)) ^ 2 = Real.exp θ := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  nlinarith [Real.sqrt_nonneg (Real.exp θ), Real.exp_pos (θ / 2)]

/-- The actual RN square-root likelihood agrees with the half log-likelihood exponential. -/
theorem sqrtDensity_reverse_llr_ae (hμν : μ ≪ ν) :
    Probability.sqrtDensity ν μ =ᵐ[μ] fun x => Real.exp (llr ν μ x / 2) := by
  filter_upwards [exp_reverse_llr_eq_rnDeriv hμν] with x hx
  rw [Probability.sqrtDensity, ← hx, sqrt_exp_eq_exp_half]

/-- The half likelihood is genuinely L², hence L¹ under the reference probability. -/
theorem memLp_exp_half_reverse_llr (hμν : μ ≪ ν) :
    MemLp (fun x => Real.exp (llr ν μ x / 2)) 2 μ :=
  MemLp.ae_eq (sqrtDensity_reverse_llr_ae hμν) (Probability.memLp_sqrtDensity ν μ)

/-- Actual common-density formula for the unhalved Hellinger square. -/
theorem squaredHellinger_eq_integral_reverse_llr (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    squaredHellinger μ ν = ∫ x, (1 - Real.exp (llr ν μ x / 2)) ^ 2 ∂μ := by
  rw [squaredHellinger_eq_integral μ ν μ Measure.AbsolutelyContinuous.rfl hνμ]
  apply integral_congr_ae
  filter_upwards [sqrtDensity_self_ae (μ := μ), sqrtDensity_reverse_llr_ae hμν] with x hx hy
  rw [hx, hy]

/-- Elementary square-root likelihood error is at most the exponential log remainder. -/
theorem sq_one_sub_exp_half_le_exp_log_remainder (θ : ℝ) :
    (1 - Real.exp (θ / 2)) ^ 2 ≤ Real.exp θ - 1 - θ := by
  have heq : (Real.exp (θ / 2)) ^ 2 = Real.exp θ := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  nlinarith [Real.add_one_le_exp (θ / 2)]

/-- Finite reverse KL bounds the actual unhalved Hellinger square in the equivalent-law regime. -/
theorem squaredHellinger_le_finite_klDiv (hνμ : ν ≪ μ)
    (hfinite : InformationTheory.klDiv μ ν ≠ ∞) :
    squaredHellinger μ ν ≤ (InformationTheory.klDiv μ ν).toReal := by
  have hμν := (InformationTheory.klDiv_ne_top_iff.mp hfinite).1
  have hlog := integrable_reverse_llr_of_klDiv_ne_top hfinite
  have hnorm := integral_exp_reverse_llr_eq_one hμν hνμ
  rw [squaredHellinger_eq_integral_reverse_llr hμν hνμ,
    ← logIntegralDeficit_reverse_llr_eq_klDiv_toReal hfinite]
  have hsq : Integrable (fun x => (1 - Real.exp (llr ν μ x / 2)) ^ 2) μ :=
    ((memLp_const (1 : ℝ)).sub (memLp_exp_half_reverse_llr hμν)).integrable_sq
  calc
    _ ≤ ∫ x, Real.exp (llr ν μ x) - 1 - llr ν μ x ∂μ :=
      integral_mono hsq (integrable_log_exp_remainder hlog hnorm)
        (fun x => sq_one_sub_exp_half_le_exp_log_remainder _)
    _ = _ := integral_log_exp_remainder hlog hnorm

variable {ι : Type*} [Fintype ι]

omit [IsProbabilityMeasure μ] in
theorem memLp_real_coordinate (Y : Ω → EuclideanSpace ℝ ι) (hY : MemLp Y 2 μ) (i : ι) :
    MemLp (fun x => Y x i) 2 μ := by
  apply hY.of_le ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
    hY.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => PiLp.norm_apply_le (Y x) i)

omit [IsProbabilityMeasure μ] in
theorem integrable_real_coordinate_products (Y : Ω → EuclideanSpace ℝ ι) (hY : MemLp Y 2 μ)
    (i j : ι) : Integrable (fun x => Y x i * Y x j) μ :=
  (memLp_real_coordinate Y hY i).integrable_mul (memLp_real_coordinate Y hY j)

omit [IsProbabilityMeasure μ] in
/-- The coordinate mean is exactly the genuine Bochner mean. -/
theorem realCoordinateMean_eq_integral (Y : Ω → EuclideanSpace ℝ ι) (hY : Integrable Y μ) :
    realCoordinateMean μ Y = ∫ x, Y x ∂μ := by
  ext i
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hY

/-- Scalar directional variance is controlled by the actual centered Frobenius covariance. -/
theorem variance_inner_le_centered_frobenius (Y : Ω → EuclideanSpace ℝ ι)
    (hY : MemLp Y 2 μ) (v : EuclideanSpace ℝ ι) :
    variance (fun x => ⟪v, Y x⟫) μ ≤
      ‖v‖ ^ 2 * Real.sqrt (frobeniusSq (realCenteredSecondMoment μ Y)) := by
  have hYInt := hY.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hg : MemLp (fun x => ⟪v, Y x⟫) 2 μ := hY.const_inner v
  have hmean := integral_inner (𝕜 := ℝ) hYInt v
  have hcenter : MemLp (fun x => Y x - realCoordinateMean μ Y) 2 μ := hY.sub (memLp_const _)
  have hsecond := integrable_real_coordinate_products _ hcenter
  have hproj := integral_weighted_projection_sq_le (fun _ => 1)
    (fun x => Y x - realCoordinateMean μ Y) v (by
      intro i j
      simpa only [one_mul] using hsecond i j)
  rw [variance_eq_integral hg.aestronglyMeasurable.aemeasurable, hmean]
  have heq (x : Ω) : ⟪v, Y x⟫ - ⟪v, ∫ y, Y y ∂μ⟫ =
      ⟪v, Y x - realCoordinateMean μ Y⟫ := by
    rw [realCoordinateMean_eq_integral Y hYInt, inner_sub_right]
  simp_rw [heq]
  have hmatrix : realWeightedSecondMoment μ (fun _ => 1)
      (fun x => Y x - realCoordinateMean μ Y) =
      secondMomentMatrix (μ := μ) (fun x => Y x - realCoordinateMean μ Y) := by
    ext i j
    simp [realWeightedSecondMoment, secondMomentMatrix]
  rw [hmatrix] at hproj
  simpa only [one_mul, realCenteredSecondMoment, mul_comm] using hproj

/-- Actual vector mean displacement from the scalar Hellinger theorem, with no dimension factor. -/
theorem norm_mean_sub_sq_le_hellinger_frobenius (Y : Ω → EuclideanSpace ℝ ι)
    (hYμ : MemLp Y 2 μ) (hYν : MemLp Y 2 ν)
    {L : ℝ} (hL : 0 ≤ L)
    (hcovμ : Real.sqrt (frobeniusSq (realCenteredSecondMoment μ Y)) ≤ L)
    (hcovν : Real.sqrt (frobeniusSq (realCenteredSecondMoment ν Y)) ≤ L)
    (hH : squaredHellinger μ ν ≤ 1 / 2) :
    ‖(∫ x, Y x ∂ν) - (∫ x, Y x ∂μ)‖ ^ 2 ≤ 8 * squaredHellinger μ ν * L := by
  let δ : EuclideanSpace ℝ ι := (∫ x, Y x ∂ν) - (∫ x, Y x ∂μ)
  have hgμ : MemLp (fun x => ⟪δ, Y x⟫) 2 μ := hYμ.const_inner δ
  have hgν : MemLp (fun x => ⟪δ, Y x⟫) 2 ν := hYν.const_inner δ
  have h := SqrtDiffusion.mean_sub_sq_le_four_hellinger_mul_variance_add μ ν
    (fun x => ⟪δ, Y x⟫) hgμ hgν hH
  have hmeanμ := integral_inner (𝕜 := ℝ) (hYμ.integrable (by norm_num : (1 : ENNReal) ≤ 2)) δ
  have hmeanν := integral_inner (𝕜 := ℝ) (hYν.integrable (by norm_num : (1 : ENNReal) ≤ 2)) δ
  have hdiff : (∫ x, ⟪δ, Y x⟫ ∂μ) - (∫ x, ⟪δ, Y x⟫ ∂ν) = -‖δ‖ ^ 2 := by
    rw [hmeanμ, hmeanν, ← inner_sub_right]
    have heq : (∫ x, Y x ∂μ) - (∫ x, Y x ∂ν) = -δ := by dsimp [δ]; abel
    rw [heq, inner_neg_right, real_inner_self_eq_norm_sq]
  have hvarμ := (variance_inner_le_centered_frobenius Y hYμ δ).trans
    (mul_le_mul_of_nonneg_left hcovμ (sq_nonneg ‖δ‖))
  have hvarν := (variance_inner_le_centered_frobenius Y hYν δ).trans
    (mul_le_mul_of_nonneg_left hcovν (sq_nonneg ‖δ‖))
  rw [hdiff, sq_abs, neg_sq] at h
  have hHnonneg := squaredHellinger_nonneg μ ν
  have hbound := h.trans (mul_le_mul_of_nonneg_left (add_le_add hvarμ hvarν)
    (mul_nonneg (by norm_num) hHnonneg))
  change ‖δ‖ ^ 2 ≤ _
  by_cases hzero : ‖δ‖ ^ 2 = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < ‖δ‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hzero)
    have hcancel : (‖δ‖ ^ 2) * (‖δ‖ ^ 2) ≤ (8 * squaredHellinger μ ν * L) * (‖δ‖ ^ 2) := by
      nlinarith only [hbound]
    exact (mul_le_mul_iff_left₀ hpos).mp hcancel

/-- The actual finite reverse-KL regime gives a dimension-free vector mean-shift bound. -/
theorem norm_mean_sub_sq_le_finite_klDiv (Y : Ω → EuclideanSpace ℝ ι)
    (hYμ : MemLp Y 2 μ) (hYν : MemLp Y 2 ν)
    {L : ℝ} (hL : 0 ≤ L)
    (hcovμ : Real.sqrt (frobeniusSq (realCenteredSecondMoment μ Y)) ≤ L)
    (hcovν : Real.sqrt (frobeniusSq (realCenteredSecondMoment ν Y)) ≤ L)
    (hνμ : ν ≪ μ) (hfinite : InformationTheory.klDiv μ ν ≠ ∞)
    (hsmall : (InformationTheory.klDiv μ ν).toReal ≤ 1 / 2) :
    ‖(∫ x, Y x ∂ν) - (∫ x, Y x ∂μ)‖ ^ 2 ≤
      8 * (InformationTheory.klDiv μ ν).toReal * L := by
  have hH := squaredHellinger_le_finite_klDiv hνμ hfinite
  exact (norm_mean_sub_sq_le_hellinger_frobenius Y hYμ hYν hL hcovμ hcovν
    (hH.trans hsmall)).trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num)) hL)

/-- A component's reference-centered second moment is at most five times its covariance scale. -/
theorem sqrt_reference_secondMoment_le_five (Y : Ω → EuclideanSpace ℝ ι)
    (hYμ : MemLp Y 2 μ) (hYν : MemLp Y 2 ν)
    {L : ℝ} (hL : 0 ≤ L)
    (hcovμ : Real.sqrt (frobeniusSq (realCenteredSecondMoment μ Y)) ≤ L)
    (hcovν : Real.sqrt (frobeniusSq (realCenteredSecondMoment ν Y)) ≤ L)
    (hνμ : ν ≪ μ) (hfinite : InformationTheory.klDiv μ ν ≠ ∞)
    (hsmall : (InformationTheory.klDiv μ ν).toReal ≤ 1 / 2) :
    Real.sqrt (frobeniusSq (secondMomentMatrix (μ := ν)
      (fun x => Y x - ∫ y, Y y ∂μ))) ≤ 5 * L := by
  let m₀ : EuclideanSpace ℝ ι := ∫ x, Y x ∂μ
  let U : Ω → EuclideanSpace ℝ ι := fun x => Y x - m₀
  have hUν : MemLp U 2 ν := hYν.sub (memLp_const m₀)
  have hfirst (i : ι) : Integrable (fun x => U x i) ν :=
    (memLp_real_coordinate U hUν i).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hYfirst (i : ι) : Integrable (fun x => Y x i) ν :=
    (memLp_real_coordinate Y hYν i).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hraw := sqrt_secondMoment_le_centered_add_mean_sq U hfirst
    (integrable_real_coordinate_products U hUν)
  rw [show U = fun x => Y x - m₀ from rfl, realCenteredSecondMoment_sub_const Y m₀ hYfirst,
    realCoordinateMean_sub_const Y m₀ hYfirst,
    realCoordinateMean_eq_integral Y (hYν.integrable (by norm_num : (1 : ENNReal) ≤ 2))] at hraw
  have hshift := norm_mean_sub_sq_le_finite_klDiv Y hYμ hYν hL hcovμ hcovν hνμ hfinite hsmall
  have hmul := mul_le_mul_of_nonneg_right hsmall hL
  change Real.sqrt (frobeniusSq (secondMomentMatrix (μ := ν) U)) ≤ _
  dsimp [U, m₀] at *
  nlinarith

omit [IsProbabilityMeasure μ] [Fintype ι] in
/-- Normalized complex centering is invariant under translating the real reference signal. -/
theorem complexCenteredSecondMoment_sub_const (H : Ω → ℂ) (Y : Ω → EuclideanSpace ℝ ι)
    (m₀ : EuclideanSpace ℝ ι) (hH : Integrable H μ)
    (hfirst : ∀ i, Integrable (fun x => H x * (Y x i : ℂ)) μ)
    (hnorm : (∫ x, H x ∂μ) = 1) :
    complexCenteredSecondMoment μ H (fun x => Y x - m₀) = complexCenteredSecondMoment μ H Y := by
  have hmean (i : ι) : complexWeightedMean μ H (fun x => Y x - m₀) i =
      complexWeightedMean μ H Y i - (m₀ i : ℂ) := by
    have heq (x : Ω) : H x * ((Y x - m₀) i : ℂ) =
        H x * (Y x i : ℂ) - (m₀ i : ℂ) * H x := by
      simp only [PiLp.sub_apply, Complex.ofReal_sub]
      ring
    unfold complexWeightedMean
    simp_rw [heq]
    rw [integral_sub (hfirst i) (hH.const_mul _), integral_const_mul, hnorm, mul_one]
  ext i j
  unfold complexCenteredSecondMoment
  rw [hmean i, hmean j]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    simp only [PiLp.sub_apply, Complex.ofReal_sub]
    ring)

variable {κ : Type*}

/-- A finite family with an explicit base-law index. -/
def interpolationMixtureIndex (s : Finset κ) : Finset (Option κ) :=
  (s.map Function.Embedding.some).cons none (by simp)

def interpolationMixtureWeight (s : Finset κ) (σ : κ → ℂ) (i : Option κ) : ℝ :=
  i.elim (1 - ∑ j ∈ s, (σ j).re) (fun j => (σ j).re)

def interpolationMixtureDensity (μ : Measure Ω) (νs : κ → Measure Ω) (i : Option κ) (x : Ω) : ℝ :=
  i.elim 1 (fun j => Real.exp (llr (νs j) μ x))

theorem interpolationMixtureWeight_sum (s : Finset κ) (σ : κ → ℂ) :
    (∑ i ∈ interpolationMixtureIndex s, interpolationMixtureWeight s σ i) = 1 := by
  simp [interpolationMixtureIndex, interpolationMixtureWeight, Finset.sum_cons, Finset.sum_map]

omit [IsProbabilityMeasure μ] in
theorem interpolationMixtureDensity_sum (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω) (x : Ω) :
    (∑ i ∈ interpolationMixtureIndex s, interpolationMixtureWeight s σ i *
      interpolationMixtureDensity μ νs i x) =
      1 - ∑ i ∈ s, (σ i).re + ∑ i ∈ s, (σ i).re * Real.exp (llr (νs i) μ x) := by
  simp [interpolationMixtureIndex, interpolationMixtureWeight, interpolationMixtureDensity,
    Finset.sum_cons, Finset.sum_map]

/-- Actual normalized interpolation covariance has explicit bound `30L`.

Mean displacement and reference-centered component moments are derived from
finite KL, actual L² signals, and the original centered covariance certificates.
-/
theorem complex_interpolation_covariance_le_thirty
    [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)]
    (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]
    (Y : Ω → EuclideanSpace ℝ ι) (hYmeas : Measurable Y)
    (hYμ : MemLp Y 2 μ) (hYν : ∀ i ∈ s, MemLp Y 2 (νs i))
    {L : ℝ} (hL : 0 ≤ L)
    (hcovμ : Real.sqrt (frobeniusSq (realCenteredSecondMoment μ Y)) ≤ L)
    (hcovν : ∀ i ∈ s, Real.sqrt (frobeniusSq (realCenteredSecondMoment (νs i) Y)) ≤ L)
    (hνμ : ∀ i ∈ s, νs i ≪ μ)
    (hfinite : ∀ i ∈ s, InformationTheory.klDiv μ (νs i) ≠ ∞)
    (hKLsmall : ∀ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal ≤ 1 / 2)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1)
    (hsmall : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal) ≤ 1 / 2) :
    complexFrobeniusNorm (complexCenteredSecondMoment μ
      (normalizedDensity μ (interpolationWeight s σ (fun i => llr (νs i) μ))) Y) ≤ 30 * L := by
  let ℓ : κ → Ω → ℝ := fun i => llr (νs i) μ
  let H := normalizedDensity μ (interpolationWeight s σ ℓ)
  let m₀ : EuclideanSpace ℝ ι := ∫ x, Y x ∂μ
  let U : Ω → EuclideanSpace ℝ ι := fun x => Y x - m₀
  let t := interpolationMixtureIndex s
  let α := interpolationMixtureWeight s σ
  let ψ := interpolationMixtureDensity μ νs
  have hμν (i : κ) (hi : i ∈ s) : μ ≪ νs i :=
    (InformationTheory.klDiv_ne_top_iff.mp (hfinite i hi)).1
  have hlogs (i : κ) (hi : i ∈ s) : Integrable (ℓ i) μ :=
    integrable_reverse_llr_of_klDiv_ne_top (hfinite i hi)
  have hnormLogs (i : κ) (hi : i ∈ s) := integral_exp_reverse_llr_eq_one (hμν i hi) (hνμ i hi)
  have hℓmeas (i : κ) (_hi : i ∈ s) : Measurable (ℓ i) := measurable_llr _ _
  have hsum : (∑ i ∈ s, logIntegralDeficit μ (ℓ i)) =
      ∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal :=
    Finset.sum_congr rfl (fun i hi => logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hfinite i hi))
  have hsmall' : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, logIntegralDeficit μ (ℓ i)) ≤ 1 / 2 := by rw [hsum]; exact hsmall
  have hHnorm : (∫ x, H x ∂μ) = 1 :=
    integral_normalized_interpolationWeight s σ ℓ hℓmeas hlogs hnormLogs K hK hre him hcap hsmall'
  have hHmeas : Measurable H := (measurable_interpolationWeight s σ ℓ hℓmeas).div_const _
  have hUmeas : Measurable U := hYmeas.sub measurable_const
  have hUcoord (i : ι) : Measurable (fun x => U x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUmeas
  have hUμ : MemLp U 2 μ := hYμ.sub (memLp_const m₀)
  have hα : ∀ i ∈ t, 0 ≤ α i := by
    intro i hi
    cases i with
    | none => change 0 ≤ 1 - ∑ i ∈ s, (σ i).re; linarith
    | some i =>
      have hi' : i ∈ s := by simpa [t, interpolationMixtureIndex] using hi
      exact hre i hi'
  have hψnorm : ∀ i ∈ t, (∫ x, ψ i x ∂μ) = 1 := by
    intro i hi
    cases i with
    | none => simp [ψ, interpolationMixtureDensity]
    | some i =>
      have hi' : i ∈ s := by simpa [t, interpolationMixtureIndex] using hi
      exact hnormLogs i hi'
  have hψsecond : ∀ i ∈ t, ∀ j k, Integrable (fun x => ψ i x * (U x j * U x k)) μ := by
    intro i hi j k
    cases i with
    | none => simpa [ψ, interpolationMixtureDensity] using integrable_real_coordinate_products U hUμ j k
    | some i =>
      have hi' : i ∈ s := by simpa [t, interpolationMixtureIndex] using hi
      have hUi : MemLp U 2 (νs i) := (hYν i hi').sub (memLp_const m₀)
      have h := (integrable_exp_reverse_llr_smul_iff (fun x => U x j * U x k)
        (hμν i hi') (hνμ i hi')).mpr (integrable_real_coordinate_products U hUi j k)
      simpa only [ψ, interpolationMixtureDensity, Option.elim_some, smul_eq_mul] using h
  have hψmoment : ∀ i ∈ t, Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (ψ i) U)) ≤ 5 * L := by
    intro i hi
    cases i with
    | none =>
      have heq : realWeightedSecondMoment μ (ψ none) U = realCenteredSecondMoment μ Y := by
        ext j k
        change (∫ x, 1 * (U x j * U x k) ∂μ) = _
        simp only [one_mul]
        rw [realCenteredSecondMoment, realCoordinateMean_eq_integral Y
          (hYμ.integrable (by norm_num : (1 : ENNReal) ≤ 2))]
        rfl
      rw [heq]
      exact hcovμ.trans (by nlinarith)
    | some i =>
      have hi' : i ∈ s := by simpa [t, interpolationMixtureIndex] using hi
      have heq : realWeightedSecondMoment μ (ψ (some i)) U = secondMomentMatrix (μ := νs i) U := by
        rw [realWeightedSecondMoment_eq_secondMomentMatrix (ψ (some i)) U
          ((measurable_llr (νs i) μ).exp) (Filter.Eventually.of_forall (fun x => Real.exp_nonneg _))]
        rw [show positiveWeightMeasure μ (ψ (some i)) = νs i from
          positiveWeightMeasure_exp_reverse_llr_eq (hμν i hi') (hνμ i hi')]
      rw [heq]
      exact sqrt_reference_secondMoment_le_five Y hYμ (hYν i hi') hL hcovμ (hcovν i hi')
        (hνμ i hi') (hfinite i hi') (hKLsmall i hi')
  have hαmass : (∑ i ∈ t, α i) ≤ 1 := (interpolationMixtureWeight_sum s σ).le
  have hdom : ∀ᵐ x ∂μ, ‖H x‖ ≤ 2 * ∑ i ∈ t, α i * ψ i x := by
    apply Filter.Eventually.of_forall
    intro x
    rw [show (∑ i ∈ t, α i * ψ i x) =
      1 - ∑ i ∈ s, (σ i).re + ∑ i ∈ s, (σ i).re * Real.exp (ℓ i x) from
        interpolationMixtureDensity_sum s σ νs x]
    exact (normalized_interpolationWeight_domination s σ ℓ hℓmeas hlogs hnormLogs
      K hK hre him hcap hsmall' x).1
  have hcov := complex_covariance_le_of_domination t α ψ H U hHmeas hUcoord hα hψnorm hψsecond
    (C := 2) (A := 1) (L := 5 * L) (by norm_num) (by norm_num) (by positivity)
    hαmass hψmoment hdom hHnorm
  obtain ⟨hHabsInt, hHsecond, _, _⟩ := absoluteWeight_domination_control t α ψ H U
    hHmeas hUcoord hα hψnorm hψsecond (C := 2) (A := 1) (L := 5 * L)
    (by norm_num) (by norm_num) (by positivity) hαmass hψmoment hdom
  have hHInt : Integrable H μ := by
    apply hHabsInt.mono' hHmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun _ => le_rfl)
  have hfirstU := integrable_complex_weighted_first_of_second H U hHmeas hUcoord hHabsInt hHsecond
  have hfirstY (i : ι) : Integrable (fun x => H x * (Y x i : ℂ)) μ := by
    have h := (hfirstU i).add (hHInt.const_mul (m₀ i : ℂ))
    exact h.congr (Filter.Eventually.of_forall (fun x => by
      change H x * ((Y x i - m₀ i : ℝ) : ℂ) + (m₀ i : ℂ) * H x = H x * (Y x i : ℂ)
      rw [Complex.ofReal_sub]
      ring))
  rw [show U = fun x => Y x - m₀ from rfl,
    complexCenteredSecondMoment_sub_const H Y m₀ hHInt hfirstY hHnorm] at hcov
  have hnum : ((2 : ℝ) * 1 + 2 ^ 2 * 1 ^ 2) * (5 * L) = 30 * L := by ring
  rw [hnum] at hcov
  simpa only [H, ℓ] using hcov

end SqrtDiffusion.Posterior
