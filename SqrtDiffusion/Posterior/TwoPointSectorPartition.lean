import SqrtDiffusion.Posterior.TwoPointAssembly
import SqrtDiffusion.Posterior.TwoPointSectorOverlap

/-! # Sector-sensitive overlap control of a genuine complex partition

The sector condition retains the real coefficient weights in the pointwise gap.
Consequently the partition bound depends on overlap, with no family-cardinality
factor. All reference densities are genuinely integrable and normalized.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The nonnegative-log sector estimate retains the real weights. -/
theorem twoPoint_sector_exp_gap_le_five (w : κ → ℂ) (ℓ : κ → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (him : ∀ i, |(w i).im| ≤ (w i).re) (hℓ : ∀ i, 0 ≤ ℓ i) :
    ‖Complex.exp (∑ i, w i * (ℓ i : ℂ)) - 1‖ ≤
      5 * ∑ i, (w i).re * (Real.exp (ℓ i) - 1) := by
  let T : ℝ := ∑ i, (w i).re * ℓ i
  let z : ℂ := ∑ i, w i * (ℓ i : ℂ)
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => mul_nonneg (hre i) (hℓ i))
  have hα := re_sum_eq_one_of_sum_eq_one w hw
  have hz : ‖z‖ ≤ 2*T := by
    have h := norm_sum_mul_real_le Finset.univ w ℓ 1 (fun i _ => hre i)
      (fun i _ => by simpa using him i)
    simpa only [abs_of_nonneg (hℓ _), show (1:ℝ)+1=2 by norm_num] using h
  have hzre : z.re = T := by
    simp only [z, T, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hgap : ‖Complex.exp z - 1‖ ≤ 5 * (Real.exp T - 1) := by
    have hTaylor := Real.add_one_le_exp T
    by_cases hsmall : T ≤ 1/2
    · have h := Complex.norm_exp_sub_one_le (x := z) (by linarith : ‖z‖ ≤ 1)
      nlinarith
    · have h := norm_sub_le (Complex.exp z) 1
      rw [Complex.norm_exp, hzre, norm_one] at h
      linarith
  have hJ := exp_weighted_sum_le Finset.univ (fun i => (w i).re) ℓ
    (fun i _ => hre i) hα.le
  have he : Real.exp T - 1 ≤ ∑ i, (w i).re * (Real.exp (ℓ i) - 1) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hα] at *
    dsimp only [T] at hJ ⊢
    linarith
  exact hgap.trans (mul_le_mul_of_nonneg_left he (by norm_num))

omit [MeasurableSpace Ω] in
/-- Sector-admissible complex interpolation differs from a positive common lower
density by at most five times the real-weighted density gap. -/
theorem twoPointWeight_sector_gap_bound (w : κ → ℂ) (ψ : κ → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (him : ∀ i, |(w i).im| ≤ (w i).re) (hpos : ∀ i x, 0 < ψ i x)
    (x : Ω) (g : ℝ) (hg : 0 < g) (hgle : ∀ i, g ≤ ψ i x) :
    ‖twoPointWeight w ψ x - (g : ℂ)‖ ≤
      5 * ∑ i, (w i).re * (ψ i x - g) := by
  have hℓ : ∀ i, 0 ≤ Real.log (ψ i x/g) := fun i =>
    Real.log_nonneg ((le_div_iff₀ hg).2 (by simpa using hgle i))
  have h := twoPoint_sector_exp_gap_le_five w (fun i => Real.log (ψ i x/g)) hw hre him hℓ
  have heq : twoPointWeight w ψ x - (g : ℂ) = (g : ℂ) *
      (Complex.exp (∑ i, w i * (Real.log (ψ i x/g) : ℂ)) - 1) := by
    rw [twoPointWeight_eq_positive_common_factor w ψ hw hpos x g hg]
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  refine (mul_le_mul_of_nonneg_left h hg.le).trans_eq ?_
  simp_rw [Real.exp_log (div_pos (hpos _ x) hg)]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp

variable [Nonempty κ]

omit [MeasurableSpace Ω] in
/-- Pointwise sector estimate at the finite positive overlap. -/
theorem twoPointWeight_sector_minimum_gap_bound (w : κ → ℂ) (ψ : κ → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (him : ∀ i, |(w i).im| ≤ (w i).re) (hpos : ∀ i x, 0 < ψ i x) (x : Ω) :
    ‖twoPointWeight w ψ x - (twoPointMinimum ψ x : ℂ)‖ ≤
      5 * ∑ i, (w i).re * (ψ i x - twoPointMinimum ψ x) :=
  twoPointWeight_sector_gap_bound w ψ hw hre him hpos x _
    (twoPointMinimum_pos ψ hpos x) (fun i => twoPointMinimum_le ψ i x)

/-- The genuine partition is within six times the overlap deficit of one.
There is no family-cardinality factor in this estimate. -/
theorem norm_twoPointPartition_sub_one_le_six_overlap
    (w : κ → ℂ) (ψ : κ → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (him : ∀ i, |(w i).im| ≤ (w i).re)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1) :
    ‖twoPointPartition μ w ψ - 1‖ ≤ 6 * (1 - ∫ x, twoPointMinimum ψ x ∂μ) := by
  let g : ℝ := ∫ x, twoPointMinimum ψ x ∂μ
  have hig := integrable_twoPointMinimum ψ hψmeas hψ hpos
  have hiA := integrable_twoPointWeight w ψ hw hre hψmeas hψ hpos
  have hirem := hiA.sub (hig.ofReal : Integrable (fun x => (twoPointMinimum ψ x : ℂ)) μ)
  have hiB : Integrable (fun x => 5 * ∑ i, (w i).re *
      (ψ i x - twoPointMinimum ψ x)) μ :=
    (integrable_finsetSum _ (fun i _ => ((hψ i).sub hig).const_mul _)).const_mul _
  have hgap (i : κ) : ∫ x, ψ i x - twoPointMinimum ψ x ∂μ = 1 - g := by
    rw [integral_sub (hψ i) hig, hmass i]
  have hbound : ‖twoPointPartition μ w ψ - (g : ℂ)‖ ≤ 5 * (1-g) := by
    have heq : (∫ x, twoPointWeight w ψ x - (twoPointMinimum ψ x : ℂ) ∂μ) =
        twoPointPartition μ w ψ - (g : ℂ) := by
      rw [integral_sub (f := fun x => twoPointWeight w ψ x)
        (g := fun x => (twoPointMinimum ψ x : ℂ)) hiA hig.ofReal, integral_complex_ofReal]
      rfl
    rw [← heq]
    calc
      _ ≤ ∫ x, ‖twoPointWeight w ψ x - (twoPointMinimum ψ x : ℂ)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, 5 * ∑ i, (w i).re * (ψ i x - twoPointMinimum ψ x) ∂μ :=
        integral_mono hirem.norm hiB (fun x => twoPointWeight_sector_minimum_gap_bound w ψ hw hre him hpos x)
      _ = 5 * (1-g) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ
          (f := fun i x => (w i).re * (ψ i x - twoPointMinimum ψ x))
          (fun i _ => ((hψ i).sub hig).const_mul _)]
        simp_rw [integral_const_mul, hgap]
        rw [← Finset.sum_mul, re_sum_eq_one_of_sum_eq_one w hw, one_mul]
  have hg : g ≤ 1 := twoPoint_overlap_mass_le_one ψ hψmeas hψ hpos hmass
  have hnorm : ‖(g : ℂ) - 1‖ = 1-g := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have heq : twoPointPartition μ w ψ - 1 = (twoPointPartition μ w ψ - (g:ℂ)) + ((g:ℂ)-1) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans (by rw [hnorm]; dsimp only [g] at *; linarith)

/-- An explicit overlap margin rules out cancellation of the actual partition. -/
theorem twoPointPartition_norm_ge_half_of_sector_overlap
    (w : κ → ℂ) (ψ : κ → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (him : ∀ i, |(w i).im| ≤ (w i).re)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hsmall : 6 * (1 - ∫ x, twoPointMinimum ψ x ∂μ) ≤ 1/2) :
    1/2 ≤ ‖twoPointPartition μ w ψ‖ := by
  have h := (norm_twoPointPartition_sub_one_le_six_overlap w ψ hw hre him hψmeas hψ hpos hmass).trans hsmall
  have ht := norm_sub_le (twoPointPartition μ w ψ) (twoPointPartition μ w ψ - 1)
  simp only [sub_sub_cancel, norm_one] at ht
  linarith

/-- Sector interpolation is controlled by the square root of the aggregate
Hellinger squares against one actual reference law. -/
theorem norm_twoPointPartition_sub_one_le_twelve_sqrt_sum_squaredHellinger
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (i₀ : κ)
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (him : ∀ i, |(w i).im| ≤ (w i).re) :
    ‖twoPointPartition μ w ψ - 1‖ ≤
      12 * Real.sqrt (∑ i, SqrtDiffusion.squaredHellinger (P i₀) (P i)) := by
  have ho := twoPoint_overlap_deficit_le_two_mul_sqrt_sum_squaredHellinger
    P ψ hψmeas hψ hpos hmass hP i₀
  exact (norm_twoPointPartition_sub_one_le_six_overlap w ψ hw hre him hψmeas hψ hpos hmass).trans
    (by linarith)

/-- A uniform squared-Hellinger bound costs only the square root of the family size. -/
theorem norm_twoPointPartition_sub_one_le_twelve_sqrt_card_mul
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (i₀ : κ) (ε : ℝ)
    (hH : ∀ i, SqrtDiffusion.squaredHellinger (P i₀) (P i) ≤ ε)
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (him : ∀ i, |(w i).im| ≤ (w i).re) :
    ‖twoPointPartition μ w ψ - 1‖ ≤ 12 * Real.sqrt ((Fintype.card κ : ℝ) * ε) := by
  have hs : (∑ i, SqrtDiffusion.squaredHellinger (P i₀) (P i)) ≤ (Fintype.card κ : ℝ)*ε := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset κ)) => hH i)
  exact (norm_twoPointPartition_sub_one_le_twelve_sqrt_sum_squaredHellinger
    P ψ hψmeas hψ hpos hmass hP i₀ w hw hre him).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (by norm_num))

/-- The aggregate Hellinger margin supplies a genuine nonzero partition. -/
theorem twoPointPartition_norm_ge_half_of_sector_hellinger
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (i₀ : κ)
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (him : ∀ i, |(w i).im| ≤ (w i).re)
    (hsmall : 12 * Real.sqrt (∑ i, SqrtDiffusion.squaredHellinger (P i₀) (P i)) ≤ 1/2) :
    1/2 ≤ ‖twoPointPartition μ w ψ‖ := by
  have h := (norm_twoPointPartition_sub_one_le_twelve_sqrt_sum_squaredHellinger
    P ψ hψmeas hψ hpos hmass hP i₀ w hw hre him).trans hsmall
  have ht := norm_sub_le (twoPointPartition μ w ψ) (twoPointPartition μ w ψ - 1)
  simp only [sub_sub_cancel, norm_one] at ht
  linarith

/-- Actual integrability, unit mass and mixture domination after sector normalization. -/
theorem twoPointNormalizedDensity_control_of_sector_hellinger
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (i₀ : κ)
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (him : ∀ i, |(w i).im| ≤ (w i).re)
    (hsmall : 12 * Real.sqrt (∑ i, SqrtDiffusion.squaredHellinger (P i₀) (P i)) ≤ 1/2) :
    twoPointPartition μ w ψ ≠ 0 ∧
      Integrable (twoPointNormalizedDensity μ w ψ) μ ∧
      (∫ x, twoPointNormalizedDensity μ w ψ x ∂μ) = 1 ∧
      (∀ x, ‖twoPointNormalizedDensity μ w ψ x‖ ≤ 2 * ∑ i, (w i).re * ψ i x) ∧
      (∫ x, ‖twoPointNormalizedDensity μ w ψ x‖ ∂μ) ≤ 2 := by
  have hZ := twoPointPartition_norm_ge_half_of_sector_hellinger
    P ψ hψmeas hψ hpos hmass hP i₀ w hw hre him hsmall
  have hZne : twoPointPartition μ w ψ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hZ
    norm_num at hZ
  exact ⟨hZne, integrable_twoPointNormalizedDensity w ψ hw hre hψmeas hψ hpos,
    integral_twoPointNormalizedDensity_eq_one w ψ hZne,
    twoPointNormalizedDensity_norm_domination w ψ hw hre hpos hZ,
    integral_norm_twoPointNormalizedDensity_le_two w ψ hw hre hψmeas hψ hpos hmass hZ⟩

end SqrtDiffusion.Posterior
