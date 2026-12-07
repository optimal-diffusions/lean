import SqrtDiffusion.Simulation.SimplexNormalization
import SqrtDiffusion.Simulation.GammaBeta

/-!
# Beta extension of the normalized ordered-time simplex

The construction appends a beta-distributed final time and scales all earlier
coordinates. All measures are the actual forward-gap densities from B02.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Append the beta-distributed final time, scaling the previous unit simplex. -/
def simplexExtend (n : ℕ) (h : ℝ) (z : (Fin n → ℝ) × ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc (fun i => h * z.2 * z.1 i) (h * z.2)

@[fun_prop] lemma measurable_simplexExtend (n : ℕ) (h : ℝ) :
    Measurable (simplexExtend n h) := by
  apply Measurable.of_eval
  intro i
  induction i using Fin.lastCases with
  | last => simp only [simplexExtend, Fin.snoc_last]; fun_prop
  | cast i => simp only [simplexExtend, Fin.snoc_castSucc]; fun_prop

lemma orderedTimes_scale {n : ℕ} {h u : ℝ} (hh : 0 < h) (t : Fin n → ℝ) :
    (fun i => h * t i) ∈ orderedTimes n (h*u) ↔ t ∈ orderedTimes n u := by
  simp only [orderedTimes, mem_ofPred_eq, StrictMono, mul_lt_mul_iff_right₀ hh,
    mul_pos_iff_of_pos_left hh]

lemma forwardGap_scale (n : ℕ) (h u : ℝ) (t : Fin n → ℝ) (j : Fin n) :
    forwardGap n (h*u) (fun i => h*t i) j = h * forwardGap n u t j := by
  simp only [forwardGap, nextTime_eq]
  split_ifs <;> ring

lemma simplexWeight_scale (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : ℝ) (t : Fin n → ℝ) :
    simplexWeight n (h*u) (fun i => h*t i) = (Real.sqrt h)⁻¹ ^ n * simplexWeight n u t := by
  simp only [simplexWeight, forwardGap_scale, Real.sqrt_mul hh, mul_inv_rev]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma simplexNormalizer_scale (n : ℕ) {h : ℝ} (hh : 0 ≤ h) {u : ℝ} (hu : 0 ≤ u) :
    simplexNormalizer n (h*u) = Real.sqrt h ^ n * simplexNormalizer n u := by
  unfold simplexNormalizer
  rw [Real.mul_rpow hh hu, Real.rpow_div_two_eq_sqrt _ hh, Real.rpow_natCast]
  ring

lemma volume_scale_pi (n : ℕ) {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (h ^ n) • Measure.map (fun t : Fin n → ℝ => fun i => h*t i) volume =
      volume := by
  have hd : Matrix.det (Matrix.diagonal (fun _ : Fin n => h)) = h^n := by simp
  have hv := Real.smul_map_diagonal_volume_pi (D := fun _ : Fin n => h)
    (by rw [hd]; positivity)
  rw [hd, abs_of_pos (pow_pos hh n)] at hv
  have he : (fun t : Fin n → ℝ => fun i => h*t i) =
      Matrix.toLin' (Matrix.diagonal (fun _ : Fin n => h)) := by
    funext t i
    simp [Matrix.diagonal_toLin']
  rw [he]
  exact hv


lemma lintegral_scale_pi (n : ℕ) {h : ℝ} (hh : 0 < h)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t) = ENNReal.ofReal (h^n) * ∫⁻ t : Fin n → ℝ, f (fun i => h*t i) := by
  conv_lhs => rw [← volume_scale_pi n hh]
  rw [lintegral_smul_measure, lintegral_map hf (by fun_prop), smul_eq_mul]

lemma simplexDensity_scale (n : ℕ) {h : ℝ} (hh : 0 < h) (t : Fin n → ℝ) :
    ENNReal.ofReal (h^n) * simplexDensity n h (fun i => h*t i) = simplexDensity n 1 t := by
  have hmem : (fun i => h*t i) ∈ orderedTimes n h ↔ t ∈ orderedTimes n 1 := by
    simpa using orderedTimes_scale hh (u := 1) t
  by_cases ht : t ∈ orderedTimes n 1
  · rw [simplexDensity, indicator_of_mem (hmem.mpr ht), simplexDensity, indicator_of_mem ht,
      ← ENNReal.ofReal_div_of_pos (simplexNormalizer_pos n hh),
      ← ENNReal.ofReal_div_of_pos (simplexNormalizer_pos n zero_lt_one),
      ← ENNReal.ofReal_mul (pow_nonneg hh.le n)]
    congr 1
    have hs := simplexWeight_scale n hh.le 1 t
    have hz := simplexNormalizer_scale n hh.le (u := 1) zero_le_one
    simp only [mul_one] at hs hz
    rw [hs, hz]
    have hhpow : h^n = (Real.sqrt h ^ n)^2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hh.le]
    rw [hhpow, inv_pow]
    field_simp
  · simp only [simplexDensity, indicator_of_notMem ht,
      indicator_of_notMem (fun hx => ht (hmem.mp hx)), mul_zero]

/-- Positive dilation transports the actual normalized simplex density. -/
theorem simplexScale_preserving (n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (fun t : Fin n → ℝ => fun i => h*t i)
      (simplexMeasure n 1) (simplexMeasure n h) := by
  have hm : Measurable (fun t : Fin n → ℝ => fun i => h*t i) := by fun_prop
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm, simplexMeasure, simplexMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (simplexDensity_measurable n 1) (show Measurable (fun t => f (fun i => h*t i)) from hf.comp hm),
    lintegral_withDensity_eq_lintegral_mul _ (simplexDensity_measurable n h) hf,
    lintegral_scale_pi n hh ((simplexDensity_measurable n h).mul hf),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply]
  rw [← mul_assoc, simplexDensity_scale n hh]

lemma simplexDensity_snoc {n : ℕ} {h u : ℝ} (hu : u ∈ Ioo (0 : ℝ) h)
    (t : Fin n → ℝ) :
    simplexDensity (n+1) h (Fin.snoc t u) =
      ENNReal.ofReal (simplexNormalizer n u * (Real.sqrt (h-u))⁻¹ /
        simplexNormalizer (n+1) h) * simplexDensity n u t := by
  have hh : 0 < h := lt_trans hu.1 hu.2
  by_cases ht : t ∈ orderedTimes n u
  · rw [simplexDensity, indicator_of_mem (orderedTimes_snoc.mpr ⟨hu, ht⟩),
      simplexDensity, indicator_of_mem ht,
      ← ENNReal.ofReal_div_of_pos (simplexNormalizer_pos (n+1) hh),
      ← ENNReal.ofReal_div_of_pos (simplexNormalizer_pos n hu.1),
      ← ENNReal.ofReal_mul (div_nonneg
        (mul_nonneg (simplexNormalizer_pos n hu.1).le (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        (simplexNormalizer_pos (n+1) hh).le)]
    congr 1
    rw [simplexWeight_snoc]
    field_simp [(simplexNormalizer_pos n hu.1).ne']
  · simp only [simplexDensity, indicator_of_notMem ht,
      indicator_of_notMem (fun hx => ht (orderedTimes_snoc.mp hx).2), mul_zero]

lemma simplex_beta_density (n : ℕ) {h q : ℝ} (hh : 0 < h) (hq : q ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal h * ENNReal.ofReal
      (simplexNormalizer n (h*q) * (Real.sqrt (h-h*q))⁻¹ / simplexNormalizer (n+1) h) =
      betaPDF (1+(n:ℝ)/2) (1/2) q := by
  rw [← ENNReal.ofReal_mul hh.le, betaPDF_of_pos_lt_one hq.1 hq.2]
  congr 1
  rw [simplexNormalizer_scale n hh.le hq.1.le]
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hg : Real.Gamma (1/2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hgn : Real.Gamma (1+(n:ℝ)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgn1 : Real.Gamma (1+((n+1:ℕ):ℝ)/2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [show h-h*q = h*(1-q) by ring, Real.sqrt_mul hh.le,
    show (1+(n:ℝ)/2)-1 = (n:ℝ)/2 by ring,
    show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num,
    Real.rpow_neg (sub_pos.mpr hq.2).le, ← Real.sqrt_eq_rpow]
  unfold simplexNormalizer beta
  rw [Real.rpow_div_two_eq_sqrt _ hq.1.le, Real.rpow_natCast,
    Real.rpow_div_two_eq_sqrt _ hh.le, Real.rpow_natCast,
    show 1+(n:ℝ)/2+1/2 = 1+((n+1:ℕ):ℝ)/2 by push_cast; ring]
  nth_rw 1 [show h = Real.sqrt h ^ 2 by rw [Real.sq_sqrt hh.le]]
  field_simp [hs, hg, hgn, hgn1]
  ring

/-- Last-coordinate disintegration, with its exact scalar marginal density. -/
lemma lintegral_simplexMeasure_succ (n : ℕ) (h : ℝ)
    {f : (Fin (n+1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂simplexMeasure (n+1) h) =
      ∫⁻ u in Ioo (0 : ℝ) h,
        ENNReal.ofReal (simplexNormalizer n u * (Real.sqrt (h-u))⁻¹ /
          simplexNormalizer (n+1) h) *
            ∫⁻ t, f (Fin.snoc t u) ∂simplexMeasure n u := by
  let g : (Fin (n+1) → ℝ) → ℝ≥0∞ := fun t => simplexDensity (n+1) h t * f t
  have hg : Measurable g := (simplexDensity_measurable (n+1) h).mul hf
  have hsnoc (u : ℝ) : Measurable (fun t : Fin n → ℝ => (Fin.snoc t u : Fin (n+1) → ℝ)) :=
    (volume_preserving_snoc n).measurable.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ t, g t :=
      lintegral_withDensity_eq_lintegral_mul _ (simplexDensity_measurable (n+1) h) hf
    _ = ∫⁻ z : ℝ × (Fin n → ℝ), g (Fin.snoc z.2 z.1) :=
      ((volume_preserving_snoc n).lintegral_comp hg).symm
    _ = ∫⁻ u : ℝ, ∫⁻ t : Fin n → ℝ, g (Fin.snoc t u) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod _ (hg.comp (volume_preserving_snoc n).measurable).aemeasurable
    _ = _ := ?_
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Ioo (0 : ℝ) h
  · rw [indicator_of_mem hu]
    simp_rw [g, simplexDensity_snoc hu, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      simplexMeasure, lintegral_withDensity_eq_lintegral_mul _ (simplexDensity_measurable n u)
        (show Measurable (fun t => f (Fin.snoc t u)) from hf.comp (hsnoc u))]
    rfl
  · rw [indicator_of_notMem hu]
    calc
      _ = ∫⁻ _t : Fin n → ℝ, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro t
        simp only [g, simplexDensity,
          indicator_of_notMem (fun hx => hu (orderedTimes_snoc.mp hx).1), zero_mul]
      _ = 0 := lintegral_zero

lemma lintegral_Ioo_scale {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo (0 : ℝ) h, f u) = ∫⁻ q in Ioo (0 : ℝ) 1, ENNReal.ofReal h * f (h*q) := by
  have himage : (fun x : ℝ => h*x) '' Ioo 0 1 = Ioo 0 h := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mul_pos hh hy.1, by nlinarith [hy.2]⟩
    · intro hx
      exact ⟨x/h, ⟨div_pos hx.1 hh, (div_lt_one hh).2 hx.2⟩, mul_div_cancel₀ x hh.ne'⟩
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x => h*x)
    (f' := fun _ => h) measurableSet_Ioo
    (fun x _ => by simpa only [id_eq, mul_one] using
      ((hasDerivAt_id x).const_mul h).hasDerivWithinAt)
    (fun _ _ _ _ he => mul_left_cancel₀ hh.ne' he)]
  simp only [abs_of_pos hh]

/-- Beta extension transports unit-simplex density to the next horizon simplex. -/
theorem simplexExtend_preserving (n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (simplexExtend n h)
      ((simplexMeasure n 1).prod (betaMeasure (1+(n:ℝ)/2) (1/2)))
      (simplexMeasure (n+1) h) := by
  let : IsProbabilityMeasure (simplexMeasure n 1) :=
    isProbabilityMeasure_simplexMeasure n zero_lt_one
  let : IsProbabilityMeasure (betaMeasure (1+(n:ℝ)/2) (1/2)) :=
    isProbabilityMeasureBeta (by positivity) (by norm_num)
  have hm := measurable_simplexExtend n h
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  have hinner : Measurable (fun q => ∫⁻ t, f (simplexExtend n h (t,q)) ∂simplexMeasure n 1) :=
    (hf.comp hm).lintegral_prod_left'
  rw [lintegral_map hf hm, lintegral_prod_symm (fun z => f (simplexExtend n h z)) (hf.comp hm).aemeasurable,
    betaMeasure_restrict_density,
    lintegral_withDensity_eq_lintegral_mul _ (betaPDF_measurable _ _) hinner,
    lintegral_simplexMeasure_succ n h hf, lintegral_Ioo_scale hh]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro q hq
  have hsnoc : Measurable (fun t : Fin n → ℝ => (Fin.snoc t (h*q) : Fin (n+1) → ℝ)) :=
    (volume_preserving_snoc n).measurable.comp (measurable_const.prodMk measurable_id)
  have hscale := (simplexScale_preserving n (mul_pos hh hq.1)).lintegral_comp
    (show Measurable (fun t => f (Fin.snoc t (h*q))) from hf.comp hsnoc)
  change betaPDF (1+(n:ℝ)/2) (1/2) q *
      (∫⁻ t, f (Fin.snoc (fun i => h*q*t i) (h*q)) ∂simplexMeasure n 1) = _
  rw [hscale]
  dsimp only
  rw [← mul_assoc, simplex_beta_density n hh hq]

end SqrtDiffusion.Simulation
