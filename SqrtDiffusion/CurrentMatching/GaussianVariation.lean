import SqrtDiffusion.CurrentMatching.GaussianDensityFactor

/-! The positive coordinate halfspace attains the full ambient TV distance. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal NNReal
namespace SqrtDiffusion.CurrentMatching.GaussianShift
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.TwoGaussians SqrtDiffusion.Probability

private theorem tv_of_rn_order {X : Type*} [MeasurableSpace X]
    (P Q ρ : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite ρ]
    (hP : P ≪ ρ) (hQ : Q ≪ ρ) (A : Set X) (hA : MeasurableSet A)
    (horder : ∀ᵐ x ∂ρ,
      (x ∈ A → (Q.rnDeriv ρ x).toReal ≤ (P.rnDeriv ρ x).toReal) ∧
      (x ∉ A → (P.rnDeriv ρ x).toReal ≤ (Q.rnDeriv ρ x).toReal)) :
    totalVariationDistance P Q = P.real A-Q.real A := by
  let d := fun x => (P.rnDeriv ρ x).toReal-(Q.rnDeriv ρ x).toReal
  have hd : Integrable d ρ := (integrable_toReal_rnDeriv ρ P).sub (integrable_toReal_rnDeriv ρ Q)
  have hev (s : Set X) : (∫ x in s, d x ∂ρ) = P.real s-Q.real s := by
    rw [integral_sub (integrable_toReal_rnDeriv ρ P).integrableOn
      (integrable_toReal_rnDeriv ρ Q).integrableOn,
      Measure.setIntegral_toReal_rnDeriv hP,Measure.setIntegral_toReal_rnDeriv hQ]
  have hz : (∫ x, d x ∂ρ) = 0 := by simpa using hev univ
  have hp : (∫ x, (d x)⁺ ∂ρ) = ∫ x in A, d x ∂ρ := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [horder] with x hx
    by_cases ha : x∈A
    · simp only [indicator_of_mem ha,PosPart.posPart]
      exact max_eq_left (sub_nonneg.mpr (hx.1 ha))
    · simp only [indicator_of_notMem ha,PosPart.posPart]
      exact max_eq_right (sub_nonpos.mpr (hx.2 ha))
  have habs := integral_abs_eq_two_mul_integral_posPart_sub_integral hd
  rw [hz,sub_zero,hp,hev A] at habs
  rw [totalVariationDistance_eq_integral_abs P Q ρ hP hQ]
  change (∫ x, |d x| ∂ρ)/2 = _
  linarith

private theorem rn_smoothed_density {d : ℕ} (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    (fun x => ((smoothed μ t).rnDeriv volume x).toReal) =ᵐ[volume] smoothedDensity μ t := by
  have hm : Measurable (smoothedDensity μ t) :=
    (DiffusionLower.Dense.PhysicalChannel.measurable_smoothedDensity μ).comp (measurable_const.prodMk measurable_id)
  have h := Measure.rnDeriv_withDensity (volume : Measure (Euc d)) hm.ennreal_ofReal
  rw [← DiffusionLower.Dense.PhysicalChannel.smoothed_eq_withDensity μ ht] at h
  filter_upwards [h] with x hx
  rw [hx,ENNReal.toReal_ofReal (DiffusionLower.Dense.PhysicalChannel.smoothedDensity_pos μ ht x).le]

theorem target_tv_exact {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 0 ≤ m) (v : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    totalVariationDistance (smoothed (prior hd m v) δ) (smoothed (prior hd (-m) v) δ) =
      2*normalCDF (m/sqrt ((v:ℝ)+δ))-1 := by
  let P := smoothed (prior hd m v) δ
  let Q := smoothed (prior hd (-m) v) δ
  have hP : P ≪ volume := by
    rw [show P = smoothed (prior hd m v) δ by rfl,
      DiffusionLower.Dense.PhysicalChannel.smoothed_eq_withDensity _ hδ]
    exact withDensity_absolutelyContinuous _ _
  have hQ : Q ≪ volume := by
    rw [show Q = smoothed (prior hd (-m) v) δ by rfl,
      DiffusionLower.Dense.PhysicalChannel.smoothed_eq_withDensity _ hδ]
    exact withDensity_absolutelyContinuous _ _
  have he := tv_of_rn_order P Q volume hP hQ (halfspace hd) (halfspace_measurable hd) (by
    filter_upwards [rn_smoothed_density (prior hd m v) hδ,
      rn_smoothed_density (prior hd (-m) v) hδ] with x hx hy
    rw [hx,hy]
    exact density_order hd hm v hδ x)
  dsimp only [P,Q] at he
  rw [target_halfspace hd m v hδ,target_halfspace hd (-m) v hδ,neg_div] at he
  have hsym (a : ℝ) : normalCDF (-a) = 1-normalCDF a := by
    rw [← standardGaussian_Ici_neg,neg_neg,standardGaussian_Ici]
  rw [hsym] at he
  linarith

theorem gaussian_shift_accuracy_equality {d : ℕ} (hd : 1 ≤ d) {esc : ℝ}
    (he : 0 ≤ esc) (v : ℝ≥0) (hv : 0 < v) :
    (1/2:ℝ)*totalVariationDistance (smoothed (prior hd (esc*sqrt v) v) (2*v))
      (smoothed (prior hd (-(esc*sqrt v)) v) (2*v)) = normalCDF (esc/sqrt 3)-1/2 := by
  have h := target_tv_exact hd (mul_nonneg he (sqrt_nonneg (v:ℝ))) v (by positivity : (0:ℝ) < 2*v)
  have hratio : (esc*sqrt (v:ℝ))/sqrt ((v:ℝ)+2*v) = esc/sqrt 3 := by
    rw [show (v:ℝ)+2*v = 3*v by ring,sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    field_simp [(sqrt_pos.mpr (show (0:ℝ) < v from hv)).ne']
  rw [hratio] at h
  linarith

end SqrtDiffusion.CurrentMatching.GaussianShift
