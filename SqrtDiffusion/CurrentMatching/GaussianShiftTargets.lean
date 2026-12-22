import SqrtDiffusion.CurrentMatching.GaussianShift
import DiffusionLower.Ambiguity.TwoGaussiansTail

/-! Exact target-coordinate laws and the common-output obstruction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
namespace SqrtDiffusion.CurrentMatching.GaussianShift
open DiffusionLower DiffusionLower.Revision20261203
open GaussianHeat DiffusionLower.TwoGaussians

theorem target_coordinate {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    (smoothed (prior hd m v) δ).map (fun x => x (Fin.castLE hd 0)) =
      gaussianReal m (v+δ.toNNReal) := by
  let := compactModelPrior_probability (gaussianReal m v) 1
  have he (x : Euc d) : compactScalarCoord (DiffusionLower.Dense.localPoint hd 1 x) =
      x (Fin.castLE hd 0) := by
    simp [DiffusionLower.Dense.localPoint,DiffusionLower.Dense.projection_apply]
  have h := DiffusionLower.Dense.smoothed_map_localPoint hd zero_lt_one hδ
    (compactModelPrior (gaussianReal m v) 1)
  have h' := congrArg (fun μ : Measure (Euc 1) => μ.map compactScalarCoord) h
  rw [Measure.map_map (by fun_prop) (DiffusionLower.Dense.measurable_localPoint hd 1)] at h'
  rw [show (⇑compactScalarCoord ∘ DiffusionLower.Dense.localPoint hd 1) =
    (fun x => x (Fin.castLE hd 0)) from funext he] at h'
  simp only [DiffusionLower.Dense.localVariance,one_pow,div_one] at h'
  rw [prior,h',compact_model_project_density _ hδ (by
    have heq : compactHeatDensity (gaussianReal m v) 1 δ = density (gaussianReal m v) δ :=
      (funext (density_eq_compact _ _)).symm
    rw [heq]
    exact (continuous_density _ hδ).measurable)]
  have hv : v+δ.toNNReal ≠ 0 := by
    have : 0 < δ.toNNReal := Real.toNNReal_pos.mpr hδ
    positivity
  rw [gaussianReal_of_var_ne_zero _ hv]
  congr 1
  funext x
  rw [← density_eq_compact,density_gaussianReal m v hδ]
  rfl

theorem gaussian_Ici_zero (m : ℝ) (s : ℝ≥0) (hs : 0 < s) :
    (gaussianReal m s).real (Ici 0) = normalCDF (m/sqrt s) := by
  have hsR : 0 < (s:ℝ) := hs
  have hsqrt : 0 < sqrt (s:ℝ) := sqrt_pos.mpr hsR
  have hmap : (gaussianReal 0 1).map (fun x => m+sqrt (s:ℝ)*x) = gaussianReal m s := by
    have hsq : NNReal.mk ((sqrt (s:ℝ))^2) (sq_nonneg _) * 1 = s := by
      apply NNReal.coe_injective
      simpa only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_one,mul_one] using sq_sqrt hsR.le
    rw [show (fun x : ℝ => m+sqrt (s:ℝ)*x) =
      (fun x => m+x) ∘ (fun x => sqrt (s:ℝ)*x) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,hsq]
    simp only [mul_zero,gaussianReal_map_const_add,zero_add]
  rw [← hmap,map_measureReal_apply (by fun_prop) measurableSet_Ici]
  have he : (fun x : ℝ => m+sqrt (s:ℝ)*x) ⁻¹' Ici 0 = Ici (-(m/sqrt s)) := by
    ext x
    simp only [mem_preimage,mem_Ici]
    constructor
    · intro h
      apply (le_of_mul_le_mul_left ?_ hsqrt)
      rw [mul_neg,mul_div_cancel₀ _ hsqrt.ne']
      nlinarith
    · intro h
      have h' := mul_le_mul_of_nonneg_right h hsqrt.le
      rw [neg_mul,div_mul_cancel₀ _ hsqrt.ne'] at h'
      linarith
  rw [he,standardGaussian_Ici_neg]

def halfspace {d : ℕ} (hd : 1 ≤ d) : Set (Euc d) :=
  (fun x => x (Fin.castLE hd 0)) ⁻¹' Ici 0

theorem halfspace_measurable {d : ℕ} (hd : 1 ≤ d) : MeasurableSet (halfspace hd) := by
  exact (by fun_prop : Measurable (fun x : Euc d => x (Fin.castLE hd 0))) measurableSet_Ici

theorem target_halfspace {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    (smoothed (prior hd m v) δ).real (halfspace hd) = normalCDF (m/sqrt ((v:ℝ)+δ)) := by
  have hs : 0 < v+δ.toNNReal := by
    have : 0 < δ.toNNReal := Real.toNNReal_pos.mpr hδ
    positivity
  have h := congrArg (fun μ : Measure ℝ => μ.real (Ici 0)) (target_coordinate hd m v hδ)
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,gaussian_Ici_zero m _ hs] at h
  simpa only [halfspace,NNReal.coe_add,Real.coe_toNNReal _ hδ.le] using h

theorem common_output_cdf_bound {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (ν : Measure (Euc d)) [IsProbabilityMeasure ν] :
    normalCDF (m/sqrt ((v:ℝ)+δ))-1/2 ≤
      max (SqrtDiffusion.totalVariationDistance (smoothed (prior hd m v) δ) ν)
        (SqrtDiffusion.totalVariationDistance (smoothed (prior hd (-m) v) δ) ν) := by
  let P := smoothed (prior hd m v) δ
  let Q := smoothed (prior hd (-m) v) δ
  let a := m/sqrt ((v:ℝ)+δ)
  have hsym : normalCDF (-a) = 1-normalCDF a := by
    rw [← standardGaussian_Ici_neg,neg_neg,standardGaussian_Ici]
  have hP : P.real (halfspace hd) = normalCDF a := target_halfspace hd m v hδ
  have hQ : Q.real (halfspace hd) = 1-normalCDF a := by
    rw [show Q = smoothed (prior hd (-m) v) δ by rfl,target_halfspace hd (-m) v hδ,neg_div,hsym]
  have h1 := SqrtDiffusion.abs_measureReal_sub_le_totalVariationDistance P ν
    (halfspace hd) (halfspace_measurable hd)
  have h2 := SqrtDiffusion.abs_measureReal_sub_le_totalVariationDistance Q ν
    (halfspace hd) (halfspace_measurable hd)
  rw [hP] at h1
  rw [hQ] at h2
  have h1' := (le_abs_self (normalCDF a-ν.real (halfspace hd))).trans h1
  have h2' := (neg_le_abs (1-normalCDF a-ν.real (halfspace hd))).trans h2
  have hmax1 := le_max_left (SqrtDiffusion.totalVariationDistance P ν)
    (SqrtDiffusion.totalVariationDistance Q ν)
  have hmax2 := le_max_right (SqrtDiffusion.totalVariationDistance P ν)
    (SqrtDiffusion.totalVariationDistance Q ν)
  change normalCDF a-1/2 ≤ _
  linarith

theorem common_output_shift_bound {d : ℕ} (hd : 1 ≤ d) (esc : ℝ) (v : ℝ≥0)
    (hv : 0 < v) (ν : Measure (Euc d)) [IsProbabilityMeasure ν] :
    normalCDF (esc/sqrt 3)-1/2 ≤
      max (SqrtDiffusion.totalVariationDistance (smoothed (prior hd (esc*sqrt v) v) (2*v)) ν)
        (SqrtDiffusion.totalVariationDistance (smoothed (prior hd (-(esc*sqrt v)) v) (2*v)) ν) := by
  have he : (esc*sqrt (v:ℝ))/sqrt ((v:ℝ)+2*v) = esc/sqrt 3 := by
    rw [show (v:ℝ)+2*v = 3*v by ring,sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    field_simp [(sqrt_pos.mpr (show (0:ℝ) < v from hv)).ne']
  simpa only [he] using common_output_cdf_bound hd (esc*sqrt v) v (by positivity : (0:ℝ) < 2*v) ν

theorem common_output_linear_bound {d : ℕ} (hd : 1 ≤ d) {esc : ℝ}
    (hesc : 0 ≤ esc) (hesc1 : esc ≤ 1) (v : ℝ≥0) (hv : 0 < v)
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν] :
    (centralDensity/sqrt 3)*esc ≤
      max (SqrtDiffusion.totalVariationDistance (smoothed (prior hd (esc*sqrt v) v) (2*v)) ν)
        (SqrtDiffusion.totalVariationDistance (smoothed (prior hd (-(esc*sqrt v)) v) (2*v)) ν) := by
  have hroot : (1:ℝ) ≤ sqrt 3 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hunit : esc/sqrt 3 ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hesc (sqrt_nonneg _),(div_le_iff₀ (by positivity : (0:ℝ) < sqrt 3)).2 (by linarith)⟩
  have h := normalCDF_gap_lower hunit
  have he : centralDensity*(esc/sqrt 3) = (centralDensity/sqrt 3)*esc := by ring
  rw [he] at h
  exact h.trans (common_output_shift_bound hd esc v hv ν)

end SqrtDiffusion.CurrentMatching.GaussianShift
