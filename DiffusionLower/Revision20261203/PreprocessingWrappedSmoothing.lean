import DiffusionLower.Revision20261203.PreprocessingWrappedHeat
import DiffusionLower.Revision20261203.PreprocessingGaussianShiftHellinger

/-! From the actual positive heat formula, a finite envelope at one
strictly earlier wrapped heat variance controls the spatial Lipschitz
constant at all later variances. -/

open MeasureTheory Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

variable {m n : ℕ}

def empiricalWrappedReal (U : Fin n → Euc m) (ell s : ℝ) (x : Euc m) : ℝ :=
  (empiricalWrappedKernel U ell s x).toReal

theorem empirical_wrapped_centered_heat (U : Fin n → Euc m) (ell : ℝ)
    {T s eta : ℝ} (hT : 0 < T) (hs : 0 < s) (_hEta : 0 ≤ eta)
    (hFin : ∀ y, empiricalWrappedKernel U ell T y ≠ ∞)
    (hBound : ∀ y, |empiricalWrappedReal U ell T y-1| ≤ eta)
    (x : Euc m) :
    empiricalWrappedReal U ell (T+s) x-1 =
      ∫ y, (empiricalWrappedReal U ell T y-1)*gaussianKernel m s (y-x) := by
  let H := empiricalWrappedReal U ell T
  let G := fun y => gaussianKernel m s (y-x)
  have hH : Measurable H := (empiricalWrappedKernel_measurable U ell T).ennreal_toReal
  have hG : Measurable G := by unfold G gaussianKernel; fun_prop
  have hGI : Integrable G := Ambiguity.Revised.gaussianKernel_integrable hs x
  have hGN (y : Euc m) : 0 ≤ G y := (gaussianKernel_pos hs _).le
  have hHN (y : Euc m) : 0 ≤ H y := ENNReal.toReal_nonneg
  have hProd : Integrable (fun y => H y*G y) := by
    have Z : Integrable (fun y => (1+eta)*G y) := hGI.const_mul _
    apply Z.mono' (hH.mul hG).aestronglyMeasurable
    filter_upwards [] with y
    change ‖H y*G y‖ ≤ (1+eta)*G y
    rw [Real.norm_of_nonneg (mul_nonneg (hHN y) (hGN y))]
    apply mul_le_mul_of_nonneg_right _ (hGN y)
    have hb := (abs_le.1 (hBound y)).2
    change H y - 1 ≤ eta at hb
    linarith
  have hK (y : Euc m) : gaussianKernel m s (x-y)=G y := by
    unfold G gaussianKernel
    rw [norm_sub_rev]
  have hEq : ENNReal.ofReal (∫ y, H y*G y) = empiricalWrappedKernel U ell (T+s) x := by
    rw [ofReal_integral_eq_lintegral_ofReal hProd (Filter.Eventually.of_forall
      (fun y => mul_nonneg (hHN y) (hGN y)))]
    rw [← actual_empirical_wrapped_heat U ell hT hs]
    apply lintegral_congr
    intro y
    rw [hK,ENNReal.ofReal_mul (hHN y)]
    exact congrArg (fun a => a*ENNReal.ofReal (G y)) (ENNReal.ofReal_toReal (hFin y))
  have hMain : empiricalWrappedReal U ell (T+s) x = ∫ y, H y*G y := by
    change (empiricalWrappedKernel U ell (T+s) x).toReal=_
    rw [← hEq,ENNReal.toReal_ofReal (integral_nonneg (fun y => mul_nonneg (hHN y) (hGN y)))]
  rw [hMain]
  change (∫ y, H y*G y)-1 = ∫ y, (H y-1)*G y
  simp_rw [sub_mul,one_mul]
  rw [integral_sub hProd hGI,show (∫ y, G y)=1 from Ambiguity.Revised.gaussianKernel_integral hs x]

theorem empirical_wrapped_later_lipschitz (U : Fin n → Euc m) (ell : ℝ)
    {T s eta : ℝ} (hT : 0 < T) (hs : 0 < s) (hEta : 0 ≤ eta)
    (hFin : ∀ y, empiricalWrappedKernel U ell T y ≠ ∞)
    (hBound : ∀ y, |empiricalWrappedReal U ell T y-1| ≤ eta) :
    LipschitzWith (Real.toNNReal (eta/sqrt s)) (empiricalWrappedReal U ell (T+s)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,dist_eq_norm]
  let H := fun y => empiricalWrappedReal U ell T y-1
  let G := fun x y => gaussianKernel m s (y-x)
  have hH : Measurable H :=
    (empiricalWrappedKernel_measurable U ell T).ennreal_toReal.sub_const 1
  have hG (a : Euc m) : Measurable (G a) := by unfold G gaussianKernel; fun_prop
  have hGI (a : Euc m) : Integrable (G a) := Ambiguity.Revised.gaussianKernel_integrable hs a
  have hGN (a y : Euc m) : 0 ≤ G a y := (gaussianKernel_pos hs _).le
  have hI (a : Euc m) : Integrable (fun y => H y*G a y) := by
    apply ((hGI a).const_mul eta).mono' (hH.mul (hG a)).aestronglyMeasurable
    filter_upwards [] with y
    change ‖H y*G a y‖ ≤ eta*G a y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hGN a y)]
    exact mul_le_mul_of_nonneg_right (hBound y) (hGN a y)
  have hD : empiricalWrappedReal U ell (T+s) x-empiricalWrappedReal U ell (T+s) z =
      ∫ y, H y*(G x y-G z y) := by
    have hx := empirical_wrapped_centered_heat U ell hT hs hEta hFin hBound x
    have hz := empirical_wrapped_centered_heat U ell hT hs hEta hFin hBound z
    simp_rw [mul_sub]
    rw [integral_sub (hI x) (hI z)]
    change empiricalWrappedReal U ell (T+s) x-empiricalWrappedReal U ell (T+s) z =
      (∫ y, H y*G x y) - (∫ y, H y*G z y)
    rw [← hx,← hz]
    ring
  rw [hD]
  refine abs_integral_le_integral_abs.trans ?_
  have hDI := (hI x).sub (hI z)
  have hDI' : Integrable (fun y => H y*(G x y-G z y)) := by
    simp_rw [mul_sub]
    exact hDI
  refine (integral_mono hDI'.abs (((hGI x).sub (hGI z)).abs.const_mul eta) (fun y => ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hBound y) (abs_nonneg _)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_abs_gaussianKernel_shift_sub_le hs x z) hEta).trans_eq ?_
    ring

theorem empirical_wrapped_later_fderiv_bound (U : Fin n → Euc m) (ell : ℝ)
    {T s eta : ℝ} (hT : 0 < T) (hs : 0 < s) (hEta : 0 ≤ eta)
    (hFin : ∀ y, empiricalWrappedKernel U ell T y ≠ ∞)
    (hBound : ∀ y, |empiricalWrappedReal U ell T y-1| ≤ eta)
    (x : Euc m) :
    ‖fderiv ℝ (empiricalWrappedReal U ell (T+s)) x‖ ≤ eta/sqrt s := by
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀:=x)
    (empirical_wrapped_later_lipschitz U ell hT hs hEta hFin hBound)
  rwa [Real.coe_toNNReal _ (by positivity)] at h

end
end DiffusionLower.Revision20261203
