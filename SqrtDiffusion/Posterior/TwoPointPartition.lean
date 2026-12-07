import SqrtDiffusion.Posterior.TwoPointInterpolation

/-! # Genuine complex integrability and overlap-based partition bounds -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {μ : Measure Ω}

def twoPointPartition (μ : Measure Ω) (w : ι → ℂ) (ψ : ι → Ω → ℝ) : ℂ :=
  ∫ x, twoPointWeight w ψ x ∂μ

def twoPointNormalizedDensity (μ : Measure Ω) (w : ι → ℂ) (ψ : ι → Ω → ℝ) (x : Ω) : ℂ :=
  twoPointWeight w ψ x / twoPointPartition μ w ψ

omit [Nonempty ι] in
theorem measurable_twoPointWeight (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) : Measurable (twoPointWeight w ψ) := by
  unfold twoPointWeight
  fun_prop

omit [Nonempty ι] in
theorem integrable_twoPointWeight (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) : Integrable (twoPointWeight w ψ) μ := by
  have hi : Integrable (fun x => ∑ i, (w i).re * ψ i x) μ :=
    integrable_finsetSum _ (fun i _ => (hψ i).const_mul _)
  exact hi.mono' (measurable_twoPointWeight w ψ hψmeas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => twoPointWeight_norm_domination w ψ hw hre hpos x)

theorem norm_twoPointPartition_sub_overlap_le (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K) :
    ‖twoPointPartition μ w ψ - ((∫ x, twoPointMinimum ψ x ∂μ : ℝ) : ℂ)‖ ≤
      twoPointComparisonConstant K * ∑ i, ∫ x, ψ i x - twoPointMinimum ψ x ∂μ := by
  have hiA := integrable_twoPointWeight w ψ hw hre hψmeas hψ hpos
  have hig := integrable_twoPointMinimum ψ hψmeas hψ hpos
  have hirem := hiA.sub (hig.ofReal : Integrable (fun x => (twoPointMinimum ψ x : ℂ)) μ)
  have heq : (∫ x, twoPointWeight w ψ x - (twoPointMinimum ψ x : ℂ) ∂μ) =
      twoPointPartition μ w ψ - ((∫ x, twoPointMinimum ψ x ∂μ : ℝ) : ℂ) := by
    rw [integral_sub (f := fun x => twoPointWeight w ψ x)
      (g := fun x => (twoPointMinimum ψ x : ℂ)) hiA hig.ofReal, integral_complex_ofReal]
    rfl
  rw [← heq]
  calc
    _ ≤ ∫ x, ‖twoPointWeight w ψ x - (twoPointMinimum ψ x : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, twoPointComparisonConstant K * ∑ i, (ψ i x - twoPointMinimum ψ x) ∂μ :=
      integral_mono hirem.norm ((integrable_finsetSum _ (fun i _ => (hψ i).sub hig)).const_mul _)
        (fun x => twoPointWeight_minimum_gap_bound w ψ hw hre hpos K hK x)
    _ = _ := by rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun i x => ψ i x - twoPointMinimum ψ x)
      (fun i _ => (hψ i).sub hig)]

theorem twoPoint_overlap_mass_le_one (ψ : ι → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1) :
    ∫ x, twoPointMinimum ψ x ∂μ ≤ 1 := by
  let i := Classical.choice (inferInstance : Nonempty ι)
  rw [← hmass i]
  exact integral_mono (integrable_twoPointMinimum ψ hψmeas hψ hpos) (hψ i)
    (fun x => twoPointMinimum_le ψ i x)

theorem norm_twoPointPartition_sub_one_le (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K) :
    ‖twoPointPartition μ w ψ - 1‖ ≤
      (twoPointComparisonConstant K * Fintype.card ι + 1) *
        (1 - ∫ x, twoPointMinimum ψ x ∂μ) := by
  let g := ∫ x, twoPointMinimum ψ x ∂μ
  have hig := integrable_twoPointMinimum ψ hψmeas hψ hpos
  have hg : g ≤ 1 := twoPoint_overlap_mass_le_one ψ hψmeas hψ hpos hmass
  have h := norm_twoPointPartition_sub_overlap_le w ψ hw hre hψmeas hψ hpos K hK
  have hgap (i : ι) : ∫ x, ψ i x - twoPointMinimum ψ x ∂μ = 1 - g := by
    rw [integral_sub (hψ i) hig, hmass i]
  simp_rw [hgap] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have heq : twoPointPartition μ w ψ - 1 = (twoPointPartition μ w ψ - (g : ℂ)) + ((g : ℂ) - 1) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have hn : ‖(g : ℂ) - 1‖ = 1 - g := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  rw [hn]
  nlinarith

theorem twoPointPartition_norm_ge_half (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K)
    (hsmall : (twoPointComparisonConstant K * Fintype.card ι + 1) *
      (1 - ∫ x, twoPointMinimum ψ x ∂μ) ≤ 1 / 2) :
    1 / 2 ≤ ‖twoPointPartition μ w ψ‖ := by
  have h := (norm_twoPointPartition_sub_one_le w ψ hw hre hψmeas hψ hpos hmass K hK).trans hsmall
  have ht := norm_sub_le (twoPointPartition μ w ψ) (twoPointPartition μ w ψ - 1)
  simp only [sub_sub_cancel, norm_one] at ht
  linarith

omit [Nonempty ι] in
theorem twoPointNormalizedDensity_norm_domination (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re) (hpos : ∀ i x, 0 < ψ i x)
    (hZ : 1 / 2 ≤ ‖twoPointPartition μ w ψ‖) (x : Ω) :
    ‖twoPointNormalizedDensity μ w ψ x‖ ≤ 2 * ∑ i, (w i).re * ψ i x := by
  have hZpos : 0 < ‖twoPointPartition μ w ψ‖ := by linarith
  unfold twoPointNormalizedDensity
  rw [norm_div]
  apply (div_le_iff₀ hZpos).2
  have hA := twoPointWeight_norm_domination w ψ hw hre hpos x
  have hm : 0 ≤ ∑ i, (w i).re * ψ i x := Finset.sum_nonneg (fun i _ => mul_nonneg (hre i) (hpos i x).le)
  nlinarith [mul_le_mul_of_nonneg_left hZ hm]

omit [Nonempty ι] in
theorem integral_twoPointNormalizedDensity_eq_one (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hZ : twoPointPartition μ w ψ ≠ 0) :
    ∫ x, twoPointNormalizedDensity μ w ψ x ∂μ = 1 := by
  unfold twoPointNormalizedDensity
  simp only [div_eq_mul_inv]
  rw [integral_mul_const]
  exact mul_inv_cancel₀ hZ

omit [Nonempty ι] in
theorem integrable_twoPointNormalizedDensity (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) : Integrable (twoPointNormalizedDensity μ w ψ) μ := by
  have h := (integrable_twoPointWeight w ψ hw hre hψmeas hψ hpos).mul_const (twoPointPartition μ w ψ)⁻¹
  change Integrable (fun x => twoPointWeight w ψ x / twoPointPartition μ w ψ) μ
  simpa only [div_eq_mul_inv] using h

omit [Nonempty ι] in
theorem integral_norm_twoPointNormalizedDensity_le_two (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hZ : 1 / 2 ≤ ‖twoPointPartition μ w ψ‖) :
    ∫ x, ‖twoPointNormalizedDensity μ w ψ x‖ ∂μ ≤ 2 := by
  calc
    _ ≤ ∫ x, 2 * ∑ i, (w i).re * ψ i x ∂μ := integral_mono
      (integrable_twoPointNormalizedDensity w ψ hw hre hψmeas hψ hpos).norm
      ((integrable_finsetSum _ (fun i _ => (hψ i).const_mul _)).const_mul _)
      (fun x => twoPointNormalizedDensity_norm_domination w ψ hw hre hpos hZ x)
    _ = 2 := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hψ i).const_mul _)]
      simp_rw [integral_const_mul, hmass, mul_one]
      rw [re_sum_eq_one_of_sum_eq_one w hw]
      ring

end SqrtDiffusion.Posterior
