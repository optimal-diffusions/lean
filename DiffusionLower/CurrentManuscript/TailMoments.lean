import DiffusionLower.CurrentManuscript.TailLaw

/-! Exact scalar second moments of the present core and reciprocal tail. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript

theorem integral_tail_core_weight_sq {a R ell : ℝ} (hell : 0 < ell) :
    (∫ y in a..R, Real.exp (-(y-a)/ell)*y^2) =
      ell*(a^2+2*ell*a+2*ell^2) -
        ell*Real.exp (-(R-a)/ell)*(R^2+2*ell*R+2*ell^2) := by
  let F := fun y : ℝ => -ell*Real.exp (-(y-a)/ell)*(y^2+2*ell*y+2*ell^2)
  have hderiv (y : ℝ) : HasDerivAt F (Real.exp (-(y-a)/ell)*y^2) y := by
    have he := ((((hasDerivAt_id y).sub_const a).neg.div_const ell).exp).const_mul (-ell)
    have hp : HasDerivAt (fun z : ℝ => z^2+2*ell*z+2*ell^2) (2*y+2*ell) y := by
      convert (((hasDerivAt_id y).pow 2).add ((hasDerivAt_id y).const_mul (2*ell))).add_const
        (2*ell^2) using 1
      · funext z
        rfl
      · simp only [id_eq]
        ring
    convert he.mul hp using 1
    · rfl
    · dsimp only [Pi.neg_apply, id_eq]
      field_simp
      ring
  have hi : IntervalIntegrable (fun y : ℝ => Real.exp (-(y-a)/ell)*y^2) volume a R :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-(y-a)/ell)*y^2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) hi]
  dsimp only [F]
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

theorem tailCoreLaw_second {a R ell : ℝ} (ha : 0 ≤ a) (haR : a < R) (hell : 0 < ell) :
    Integrable (fun y : ℝ => y^2) (tailCoreLaw a R ell) ∧
      (∫ y, y^2 ∂tailCoreLaw a R ell) ≤ a^2+2*a*ell+2*ell^2 := by
  obtain ⟨hi, he⟩ := tailCoreLaw_integral haR hell
    (by fun_prop : Continuous (fun y : ℝ => y^2))
  refine ⟨hi, ?_⟩
  rw [he]
  simp_rw [tailCoreDensity, div_mul_eq_mul_div]
  rw [intervalIntegral.integral_div, integral_tail_core_weight_sq hell]
  apply (div_le_iff₀ (tailCoreNormalizer_pos haR hell)).mpr
  have hR : 0 ≤ R := ha.trans haR.le
  have hdiff : 0 ≤ (R^2+2*ell*R+2*ell^2)-(a^2+2*ell*a+2*ell^2) := by nlinarith
  have hh := mul_nonneg (show 0 ≤ ell*Real.exp (-(R-a)/ell) by positivity) hdiff
  unfold tailCoreNormalizer
  nlinarith only [hh]

theorem tailReciprocalLaw_second {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    Integrable (fun y : ℝ => y^2) (tailReciprocalLaw a R) ∧
      (∫ y, y^2 ∂tailReciprocalLaw a R) = (R^2-a^2)/(2*Real.log (R/a)) := by
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  obtain ⟨hi, he⟩ := Revision20261203.compact_tail_prior_integral ha haR.le
    (inv_nonneg.mpr hJ.le) (by fun_prop : Continuous (fun y : ℝ => y^2))
  refine ⟨hi, ?_⟩
  unfold tailReciprocalLaw
  rw [he]
  have heq : (∫ y in a..R, y^2/y) = (R^2-a^2)/2 := by
    have hfun : (fun y : ℝ => y^2/y) =ᵐ[volume.restrict (Ioc a R)] (fun y => y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : y ≠ 0 := ne_of_gt (ha.trans hy.1)
      field_simp
    rw [intervalIntegral.integral_of_le haR.le, integral_congr_ae hfun,
      ← intervalIntegral.integral_of_le haR.le, integral_id]
  rw [heq]
  field_simp

theorem currentTailScalarLaw_second {a R ell β w : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    Integrable (fun y : ℝ => y^2) (currentTailScalarLaw a R ell β w) ∧
      (∫ y, y^2 ∂currentTailScalarLaw a R ell β w) ≤
        a^2+2*a*ell+2*ell^2+β*R^2/Real.log (R/a) := by
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  obtain ⟨hiC, hC⟩ := tailCoreLaw_second ha.le haR hell
  obtain ⟨hiT, hT⟩ := tailReciprocalLaw_second ha haR
  have hi₁ := hiC.smul_measure (ENNReal.ofReal_ne_top (r := 1-w*β))
  have hi₂ := hiT.smul_measure (ENNReal.ofReal_ne_top (r := w*β))
  refine ⟨hi₁.add_measure hi₂, ?_⟩
  have hwb : 0 ≤ w*β := mul_nonneg (by linarith) hβ
  have hwble : w*β ≤ 1 := by nlinarith
  unfold currentTailScalarLaw
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-w*β), ENNReal.toReal_ofReal hwb, smul_eq_mul, smul_eq_mul, hT]
  have hCore : (1-w*β)*(∫ y, y^2 ∂tailCoreLaw a R ell) ≤ a^2+2*a*ell+2*ell^2 := by
    have hh := mul_le_mul_of_nonneg_left hC (show 0 ≤ 1-w*β by linarith)
    have hC0 : 0 ≤ a^2+2*a*ell+2*ell^2 := by positivity
    nlinarith
  have hTail : w*β*((R^2-a^2)/(2*Real.log (R/a))) ≤ β*R^2/Real.log (R/a) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.log (R/a))).mpr
    have heq : β*R^2/Real.log (R/a)*(2*Real.log (R/a)) = 2*β*R^2 := by field_simp
    rw [heq]
    nlinarith [mul_nonneg hwb (sq_nonneg a), mul_le_mul_of_nonneg_right hw' (show 0 ≤ β*R^2 by positivity)]
  exact add_le_add hCore hTail

theorem currentTailScalarLaw_physical_second {d δ β R w : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (haR : Real.sqrt δ/4 < R) (hR : R ≤ Real.sqrt (d/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    Integrable (fun y : ℝ => y^2) (currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w) ∧
      (∫ y, y^2 ∂currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w) ≤ d := by
  have ha : 0 < Real.sqrt δ/4 := by positivity
  obtain ⟨hi, hh⟩ := currentTailScalarLaw_second (ell := Real.sqrt δ/8)
    ha haR (by positivity) hβ.le hβ' hw hw'
  refine ⟨hi, hh.trans ?_⟩
  have hRpos : 0 < R := ha.trans haR
  have hR2 : R^2 ≤ d/(4*β) := by
    have hs := (sq_le_sq₀ hRpos.le (Real.sqrt_nonneg _)).mpr hR
    rwa [Real.sq_sqrt (by positivity)] at hs
  have hBR : β*R^2 ≤ d/4 := by
    have hh := (le_div_iff₀ (show 0 < 4*β by positivity)).mp hR2
    nlinarith
  have htail : β*R^2/Real.log (R/(Real.sqrt δ/4)) ≤ β*R^2 :=
    div_le_self (by positivity) hJ
  have hcore : (Real.sqrt δ/4)^2+2*(Real.sqrt δ/4)*(Real.sqrt δ/8)+
      2*(Real.sqrt δ/8)^2 ≤ δ/4 := by
    nlinarith [Real.sq_sqrt hδ.le]
  linarith

theorem currentTailScalarLaw_physical_moment {d δ β R w : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (haR : Real.sqrt δ/4 < R) (hR : R ≤ Real.sqrt (d/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    (∫⁻ y, ENNReal.ofReal (‖y‖^2)
      ∂currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w) ≤ ENNReal.ofReal d := by
  obtain ⟨hi, hh⟩ := currentTailScalarLaw_physical_second hd hδ hδ' hβ hβ' haR hR hJ hw hw'
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun y => sq_nonneg y)]
  exact ENNReal.ofReal_le_ofReal hh

end DiffusionLower.CurrentManuscript
