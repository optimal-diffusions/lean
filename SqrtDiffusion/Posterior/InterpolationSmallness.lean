import SqrtDiffusion.Posterior.InterpolationCovariance

/-! A uniform positive extended-KL threshold for the actual interpolation consumers. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

/-- One threshold handles the radial disk, each KL, and the actual partition. -/
def interpolationUniformKLThreshold (K σ₀ : ℝ) : ℝ :=
  min (interpolationDiskDeficitThreshold K σ₀)
    (min (1 / 2) (1 / (2 * (1 + interpolationPartitionConstant K))))

theorem interpolationUniformKLThreshold_pos {K σ₀ : ℝ} (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2) :
    0 < interpolationUniformKLThreshold K σ₀ := by
  have hdisk := interpolationDiskDeficitThreshold_pos hK hcap
  have hD := interpolationPartitionConstant_nonneg hK
  unfold interpolationUniformKLThreshold
  positivity

theorem interpolationUniformKLThreshold_le_disk (K σ₀ : ℝ) :
    interpolationUniformKLThreshold K σ₀ ≤ interpolationDiskDeficitThreshold K σ₀ := min_le_left _ _

theorem interpolationUniformKLThreshold_le_half (K σ₀ : ℝ) :
    interpolationUniformKLThreshold K σ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)

theorem interpolationUniformKLThreshold_le_partition (K σ₀ : ℝ) :
    interpolationUniformKLThreshold K σ₀ ≤ 1 / (2 * (1 + interpolationPartitionConstant K)) :=
  (min_le_right _ _).trans (min_le_right _ _)

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Extended KL smallness first proves every KL finite, then bounds real total and individual KL. -/
theorem interpolationUniformKLThreshold_discharge (s : Finset κ) (νs : κ → Measure Ω)
    [∀ i, IsProbabilityMeasure (νs i)] {K σ₀ : ℝ} (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2)
    (hbound : ∑ i ∈ s, InformationTheory.klDiv μ (νs i) ≤ ENNReal.ofReal (interpolationUniformKLThreshold K σ₀)) :
    (∀ i ∈ s, InformationTheory.klDiv μ (νs i) ≠ ∞) ∧
    (∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal) ≤ interpolationUniformKLThreshold K σ₀ ∧
    (∀ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal ≤ 1 / 2) := by
  have hfinite := klDiv_ne_top_of_sum_le_ofReal s νs hbound
  have hsum : (∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal) ≤ interpolationUniformKLThreshold K σ₀ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_sum hfinite, ENNReal.toReal_ofReal (interpolationUniformKLThreshold_pos hK hcap).le] at h
    exact h
  refine ⟨hfinite, hsum, fun i hi => ?_⟩
  exact (Finset.single_le_sum (fun j (_ : j ∈ s) => ENNReal.toReal_nonneg (a := InformationTheory.klDiv μ (νs j))) hi).trans
    (hsum.trans (interpolationUniformKLThreshold_le_half K σ₀))

omit [IsProbabilityMeasure μ] in
/-- The uniform threshold discharges the genuine partition smallness premise. -/
theorem interpolationUniformKLThreshold_partition_small (s : Finset κ) (σ : κ → ℂ)
    (νs : κ → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]
    {K σ₀ : ℝ} (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hbound : ∑ i ∈ s, InformationTheory.klDiv μ (νs i) ≤ ENNReal.ofReal (interpolationUniformKLThreshold K σ₀)) :
    interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal) ≤ 1 / 2 := by
  have hD := interpolationPartitionConstant_nonneg hK
  have hα := Finset.sum_nonneg hre
  have hJ := Finset.sum_nonneg (fun i (_ : i ∈ s) => ENNReal.toReal_nonneg (a := InformationTheory.klDiv μ (νs i)))
  have hsum := (interpolationUniformKLThreshold_discharge s νs hK hcap hbound).2.1
  have hαone : (∑ i ∈ s, (σ i).re) ≤ 1 := by linarith
  have hδ := interpolationUniformKLThreshold_le_partition K σ₀
  calc
    _ ≤ interpolationPartitionConstant K * (∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαone hD) hJ
      simpa only [mul_one] using h
    _ ≤ interpolationPartitionConstant K * interpolationUniformKLThreshold K σ₀ :=
      mul_le_mul_of_nonneg_left hsum hD
    _ ≤ interpolationPartitionConstant K * (1 / (2 * (1 + interpolationPartitionConstant K))) :=
      mul_le_mul_of_nonneg_left hδ hD
    _ ≤ 1 / 2 := by
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity)).2
      linarith

/-- The uniform actual extended-KL condition implies the covariance conclusion directly. -/
theorem complex_interpolation_covariance_le_thirty_of_uniform_KL
    {ι : Type*} [Fintype ι]
    [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)]
    (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]
    (Y : Ω → EuclideanSpace ℝ ι) (hYmeas : Measurable Y)
    (hYμ : MemLp Y 2 μ) (hYν : ∀ i ∈ s, MemLp Y 2 (νs i))
    {L : ℝ} (hL : 0 ≤ L)
    (hcovμ : Real.sqrt (frobeniusSq (realCenteredSecondMoment μ Y)) ≤ L)
    (hcovν : ∀ i ∈ s, Real.sqrt (frobeniusSq (realCenteredSecondMoment (νs i) Y)) ≤ L)
    (hνμ : ∀ i ∈ s, νs i ≪ μ)
    {K σ₀ : ℝ} (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hbound : ∑ i ∈ s, InformationTheory.klDiv μ (νs i) ≤ ENNReal.ofReal (interpolationUniformKLThreshold K σ₀)) :
    complexFrobeniusNorm (complexCenteredSecondMoment μ
      (normalizedDensity μ (interpolationWeight s σ (fun i => llr (νs i) μ))) Y) ≤ 30 * L := by
  have hdis := interpolationUniformKLThreshold_discharge s νs hK hcap hbound
  exact complex_interpolation_covariance_le_thirty s σ νs Y hYmeas hYμ hYν hL hcovμ hcovν hνμ
    hdis.1 hdis.2.2 K hK hre him (by linarith)
    (interpolationUniformKLThreshold_partition_small s σ νs hK hcap hre hmass hbound)

/-- The actual KL condition gives the radial log derivative and bound, with derivative existence. -/
theorem centeredRadialLogPartition_cauchy_of_uniform_KL
    (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]
    (hνμ : ∀ i ∈ s, νs i ≪ μ) {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hbound : ∑ i ∈ s, InformationTheory.klDiv μ (νs i) ≤ ENNReal.ofReal (interpolationUniformKLThreshold K σ₀)) :
    let F := centeredRadialLogPartition μ s σ (fun i => llr (νs i) μ)
    HasDerivAt F (deriv F 1) 1 ∧
    ‖F 1‖ + ‖deriv F 1‖ ≤ interpolationDiskCauchyConstant K σ₀ *
      (∑ i ∈ s, (σ i).re) * (∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal) := by
  have hfinite := (interpolationUniformKLThreshold_discharge s νs hK hcap hbound).1
  have hlogs := fun i hi => integrable_reverse_llr_of_klDiv_ne_top (hfinite i hi)
  have hnorm (i : κ) (hi : i ∈ s) := integral_exp_reverse_llr_eq_one
    (InformationTheory.klDiv_ne_top_iff.mp (hfinite i hi)).1 (hνμ i hi)
  have hsum := sum_reverse_logIntegralDeficit_le_of_sum_klDiv_le s νs
    (interpolationUniformKLThreshold_pos hK hcap).le hbound
  have h := centeredRadialLogPartition_cauchy_of_deficit_threshold s σ (fun i => llr (νs i) μ)
    (fun i _ => measurable_llr _ _) hlogs hnorm hK hσ₀ hcap hre him hmass
    (hsum.trans (interpolationUniformKLThreshold_le_disk K σ₀))
  have heq : (∑ i ∈ s, logIntegralDeficit μ (llr (νs i) μ)) =
      ∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal :=
    Finset.sum_congr rfl (fun i hi => logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hfinite i hi))
  rw [heq] at h
  exact h

/-- Actual normalization and L² perturbation follow from the same uniform extended-KL condition. -/
theorem normalized_interpolation_L2_of_uniform_KL
    (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]
    (hνμ : ∀ i ∈ s, νs i ≪ μ) {K σ₀ : ℝ} (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hbound : ∑ i ∈ s, InformationTheory.klDiv μ (νs i) ≤ ENNReal.ofReal (interpolationUniformKLThreshold K σ₀)) :
    let H := normalizedDensity μ (interpolationWeight s σ (fun i => llr (νs i) μ))
    (∫ x, H x ∂μ) = 1 ∧ MemLp (fun x => H x - 1) 2 μ ∧
    (∫ x, ‖H x - 1‖ ^ 2 ∂μ) ≤ 4 * interpolationRemainderConstant K *
      (∑ i ∈ s, (σ i).re) * (∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal) := by
  have hfinite := (interpolationUniformKLThreshold_discharge s νs hK hcap hbound).1
  have hlogs := fun i hi => integrable_reverse_llr_of_klDiv_ne_top (hfinite i hi)
  have hnorm (i : κ) (hi : i ∈ s) := integral_exp_reverse_llr_eq_one
    (InformationTheory.klDiv_ne_top_iff.mp (hfinite i hi)).1 (hνμ i hi)
  have hmeas : ∀ i ∈ s, Measurable (llr (νs i) μ) := fun i _ => measurable_llr _ _
  have heq : (∑ i ∈ s, logIntegralDeficit μ (llr (νs i) μ)) =
      ∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal :=
    Finset.sum_congr rfl (fun i hi => logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hfinite i hi))
  have hsmall := interpolationUniformKLThreshold_partition_small s σ νs hK hcap hre hmass hbound
  have hsmall' : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, logIntegralDeficit μ (llr (νs i) μ)) ≤ 1 / 2 := by rw [heq]; exact hsmall
  have hcap' : 2 * ∑ i ∈ s, (σ i).re ≤ 1 := by linarith
  refine ⟨integral_normalized_interpolationWeight s σ _ hmeas hlogs hnorm K hK hre him hcap' hsmall',
    memLp_normalized_interpolationWeight_sub_one_two s σ _ hmeas hnorm hre hcap', ?_⟩
  have h := integral_sq_norm_normalized_interpolationWeight_sub_one_le s σ _ hmeas hlogs hnorm
    K hK hre him hcap' hsmall'
  rw [heq] at h
  exact h

/-- Absolute-weight and squared-weight positive measures are dominated by actual law mixtures. -/
theorem normalized_interpolation_measure_domination_of_uniform_KL
    (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]
    (hνμ : ∀ i ∈ s, νs i ≪ μ) {K σ₀ : ℝ} (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hbound : ∑ i ∈ s, InformationTheory.klDiv μ (νs i) ≤ ENNReal.ofReal (interpolationUniformKLThreshold K σ₀)) :
    let H := normalizedDensity μ (interpolationWeight s σ (fun i => llr (νs i) μ))
    positiveWeightMeasure μ (fun x => ‖H x‖) ≤
      ENNReal.ofReal (2 * (1 - ∑ i ∈ s, (σ i).re)) • μ +
        ∑ i ∈ s, ENNReal.ofReal (2 * (σ i).re) • νs i ∧
    positiveWeightMeasure μ (fun x => ‖H x‖ ^ 2) ≤
      ENNReal.ofReal (4 * (1 - 2 * ∑ i ∈ s, (σ i).re)) • μ +
        ∑ i ∈ s, ENNReal.ofReal (8 * (σ i).re) • νs i :=
  normalized_likelihood_interpolation_measure_domination s νs σ hνμ
    (interpolationUniformKLThreshold_discharge s νs hK hcap hbound).1 K hK hre him (by linarith)
    (interpolationUniformKLThreshold_partition_small s σ νs hK hcap hre hmass hbound)

end SqrtDiffusion.Posterior
