import DiffusionLower.Revision20261203.PreprocessingWrappedSup
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Differentiation of the actual one-dimensional wrapped Gaussian,
with a locally summable physical domination and an explicit global
spatial derivative bound. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1200000

def realWrappedGaussian (ell : ℝ) (s : ℝ≥0) (u : ℝ) : ℝ :=
  ∑' n : ℤ, ell * gaussianPDFReal 0 s (u+ell*n)

theorem summable_gaussianPDF_real_wrapped {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hS : 0<s) (u : ℝ) :
    Summable (fun n : ℤ => gaussianPDFReal 0 s (u+ell*n)) := by
  have h := wrapped_gaussian_uniform_envelope hL hS u
  unfold periodicOneDimWeight at h
  have hR : (1+2*(ENNReal.ofReal ell*ENNReal.ofReal
      ((sqrt (2*π*(s:ℝ)))⁻¹))) ≠ ∞ := by
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩
  have hN := ne_top_of_le_ne_top hR h
  have hL' : ENNReal.ofReal ell ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  have hFin : (∑' n : ℤ, gaussianPDF 0 s (u+ell*n)) ≠ ∞ := by
    intro he
    exact hN (by rw [he,ENNReal.mul_top hL'])
  let F := fun n : ℤ => (gaussianPDFReal 0 s (u+ell*n)).toNNReal
  have hc (n : ℤ) : (F n:ℝ≥0∞)=gaussianPDF 0 s (u+ell*n) := rfl
  have hm (n : ℤ) : (F n:ℝ)=gaussianPDFReal 0 s (u+ell*n) :=
    coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _)
  simp_rw [← hm]
  apply ENNReal.tsum_coe_ne_top_iff_summable_coe.1
  simpa only [hc] using hFin

theorem realWrappedGaussian_eq_actual {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (_hS : 0<s) (u : ℝ) :
    realWrappedGaussian ell s u=(periodicOneDimWeight ell (gaussianPDF 0 s) u).toReal := by
  unfold realWrappedGaussian periodicOneDimWeight
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hL.le,tsum_mul_left]
  change ell*(∑' n : ℤ, gaussianPDFReal 0 s (u+ell*n)) =
    ell*(∑' n : ℤ, ENNReal.ofReal (gaussianPDFReal 0 s (u+ell*n))).toReal
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  congr 1
  apply tsum_congr
  intro n
  exact (ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)).symm

private theorem wrappedPDF_deriv (ell : ℝ) {s : ℝ≥0} (hS : 0<s) (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y => ell*gaussianPDFReal 0 s (y+ell*n))
      (ell*(-(x+ell*n)/(s:ℝ))*gaussianPDFReal 0 s (x+ell*n)) x := by
  have hY := (hasDerivAt_id x).add_const (ell*(n:ℝ))
  have hE := (((hY.pow 2).neg).div_const (2*(s:ℝ))).exp
  unfold gaussianPDFReal
  simp only [sub_zero]
  convert (hE.const_mul (ell*(sqrt (2*π*(s:ℝ)))⁻¹)) using 1
  · funext y
    simp only [id_eq,Pi.neg_apply,Pi.pow_apply]
    ring
  · simp only [id_eq,Pi.neg_apply,Pi.pow_apply]
    have hs : (s:ℝ)≠0 := (NNReal.coe_pos.2 hS).ne'
    field_simp [hs]
    ring

private theorem abs_mul_gaussian_exp_bound {s : ℝ} (hS : 0<s) (y : ℝ) :
    |y| * exp (-y^2/(4*s))≤1+s := by
  have hy : |y|≤1+y^2/4 := by nlinarith [sq_nonneg (|y|-2),sq_abs y]
  have hP : 1+y^2/4 ≤ (1+s)*(1+y^2/(4*s)) := by
    have H : (1+s)*(1+y^2/(4*s))=1+y^2/4+s+y^2/(4*s) := by
      field_simp [hS.ne']
      ring
    rw [H]
    linarith only [hS,div_nonneg (sq_nonneg y) (by positivity : 0≤4*s)]
  have hExp := add_one_le_exp (y^2/(4*s))
  rw [show -y^2/(4*s)= -(y^2/(4*s)) by ring,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  exact hy.trans (hP.trans (mul_le_mul_of_nonneg_left (by linarith only [hExp]) (by positivity)))

private theorem wrapped_derivative_summand_domination {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hS : 0<s) (u x : ℝ) (hx : x∈Ioo (u-1) (u+1)) (n : ℤ) :
    ‖ell*(-(x+ell*n)/(s:ℝ))*gaussianPDFReal 0 s (x+ell*n)‖ ≤
    (ell*(sqrt (2*π*(s:ℝ)))⁻¹*(1+s)/(s:ℝ)*exp (1/(4*(s:ℝ))))*
      sqrt (2*π*(4*(s:ℝ))) * gaussianPDFReal 0 (4*s) (u+ell*n) := by
  let y := x+ell*(n:ℝ)
  let b := u+ell*(n:ℝ)
  let a := (s:ℝ)
  let K := (sqrt (2*π*a))⁻¹
  have ha : 0<a := NNReal.coe_pos.2 hS
  have hy : (y-b)^2 ≤ 1 := by
    have H : |y-b|≤1 := by
      apply abs_le.2
      change u-1<x ∧ x<u+1 at hx
      unfold y b
      constructor <;> linarith only [hx.1,hx.2]
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 H
  have hY : b^2/2-1≤y^2 := by nlinarith only [hy,sq_nonneg (y+(y-b))]
  have hE : exp (-y^2/(4*a)) ≤ exp (1/(4*a))*exp (-b^2/(8*a)) := by
    rw [← exp_add,exp_le_exp]
    have hA : 0<(4:ℝ)*a := by positivity
    rw [show 1/(4*a)+ -b^2/(8*a)=(1-b^2/2)/(4*a) by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hY]) hA.le
  have hK : 0≤K := by unfold K; positivity
  calc
    _ = (ell*K/a) * ((|y| * exp (-y^2/(4*a)))*exp (-y^2/(4*a))) := by
      unfold gaussianPDFReal
      simp only [Real.norm_eq_abs,sub_zero]
      change |ell*(-y/a)*((sqrt (2*π*a))⁻¹*exp (-y^2/(2*a)))|=_
      rw [abs_mul,abs_mul,abs_of_nonneg hL.le,abs_mul,abs_of_nonneg hK,
        abs_of_pos (exp_pos _),abs_div,abs_neg,abs_of_nonneg ha.le]
      have hE' : exp (-y^2/(4*a))*exp (-y^2/(4*a))=exp (-y^2/(2*a)) := by
        rw [← exp_add,show -y^2/(4*a)+ -y^2/(4*a) = -y^2/(2*a) by ring]
      rw [← hE']
      ring
    _ ≤ (ell*K/a) * ((1+a)*(exp (1/(4*a))*exp (-b^2/(8*a)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (abs_mul_gaussian_exp_bound ha y) hE
        (exp_nonneg _) (by positivity)) (by positivity)
    _ = _ := by
      unfold gaussianPDFReal
      simp only [sub_zero]
      push_cast
      change _ = ell*K*(1+a)/a*exp (1/(4*a))*sqrt (2*π*(4*a)) *
        ((sqrt (2*π*(4*a)))⁻¹*exp (-b^2/(2*(4*a))))
      have hB : 0<sqrt (2*π*(4*a)) := sqrt_pos.2 (by positivity)
      rw [show 2*(4*a)=8*a by ring]
      field_simp [hB.ne']

theorem hasDerivAt_realWrappedGaussian {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hS : 0<s) (u : ℝ) :
    HasDerivAt (realWrappedGaussian ell s)
      (∑' n : ℤ, ell*(-(u+ell*n)/(s:ℝ))*gaussianPDFReal 0 s (u+ell*n)) u := by
  let W := fun n : ℤ =>
    (ell*(sqrt (2*π*(s:ℝ)))⁻¹*(1+s)/(s:ℝ)*exp (1/(4*(s:ℝ))))*
      sqrt (2*π*(4*(s:ℝ))) * gaussianPDFReal 0 (4*s) (u+ell*n)
  have hW : Summable W := (summable_gaussianPDF_real_wrapped hL (by positivity) u).mul_left _
  have hU : u∈Ioo (u-1) (u+1) := by constructor <;> linarith
  apply hasDerivAt_tsum_of_isPreconnected hW isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y _ => wrappedPDF_deriv ell hS n y) (fun n y hy => wrapped_derivative_summand_domination hL hS u y hy n)
    hU ((summable_gaussianPDF_real_wrapped hL hS u).mul_left ell) hU

theorem realWrappedGaussian_envelope {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hS : 0<s) (u : ℝ) :
    realWrappedGaussian ell s u ≤ 1+2*(ell*(sqrt (2*π*(s:ℝ)))⁻¹) := by
  rw [realWrappedGaussian_eq_actual hL hS]
  have H := wrapped_gaussian_uniform_envelope hL hS u
  have hN : (1+2*(ENNReal.ofReal ell*ENNReal.ofReal
      ((sqrt (2*π*(s:ℝ)))⁻¹)))≠∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩
  have h := ENNReal.toReal_mono hN H
  rw [ENNReal.toReal_add ENNReal.one_ne_top (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_one,ENNReal.toReal_ofReal hL.le,ENNReal.toReal_ofReal (by positivity)] at h
  exact h

theorem realWrappedGaussian_deriv_envelope {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hS : 0<s) (u : ℝ) :
    |deriv (realWrappedGaussian ell s) u| ≤
      ((sqrt (2*π*(s:ℝ)))⁻¹*(1+(s:ℝ))/(s:ℝ)*sqrt (2*π*(2*(s:ℝ)))) *
        (1+2*(ell*(sqrt (2*π*(2*(s:ℝ))))⁻¹)) := by
  let a := (s:ℝ)
  let K := (sqrt (2*π*a))⁻¹
  let C := K*(1+a)/a*sqrt (2*π*(2*a))
  let f := fun n : ℤ => ell*(-(u+ell*n)/a)*gaussianPDFReal 0 s (u+ell*n)
  let g := fun n : ℤ => ell*gaussianPDFReal 0 (2*s) (u+ell*n)
  have ha : 0<a := NNReal.coe_pos.2 hS
  have hK : 0≤K := by unfold K; positivity
  have hC : 0≤C := by unfold C; positivity
  have hG : Summable g := (summable_gaussianPDF_real_wrapped hL (by positivity) u).mul_left ell
  have hFG (n : ℤ) : ‖f n‖≤C*g n := by
    let y := u+ell*(n:ℝ)
    change ‖ell*(-y/a)*gaussianPDFReal 0 s y‖≤C*(ell*gaussianPDFReal 0 (2*s) y)
    unfold gaussianPDFReal
    simp only [Real.norm_eq_abs,sub_zero]
    change |ell*(-y/a)*(K*exp (-y^2/(2*a)))|≤_
    rw [abs_mul,abs_mul,abs_of_nonneg hL.le,abs_mul,abs_of_nonneg hK,
      abs_of_pos (exp_pos _),abs_div,abs_neg,abs_of_nonneg ha.le]
    have hE : exp (-y^2/(2*a))=exp (-y^2/(4*a))*exp (-y^2/(4*a)) := by
      rw [← exp_add,show -y^2/(4*a)+ -y^2/(4*a)= -y^2/(2*a) by ring]
    rw [hE]
    calc
      _ = (ell*K/a)*(|y| * exp (-y^2/(4*a))) * exp (-y^2/(4*a)) := by ring
      _ ≤ (ell*K/a)*(1+a)*exp (-y^2/(4*a)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_mul_gaussian_exp_bound ha y) (by positivity))
          (exp_nonneg _)
      _ = _ := by
        unfold C
        push_cast
        change _ = (K*(1+a)/a*sqrt (2*π*(2*a)))*
          (ell*((sqrt (2*π*(2*a)))⁻¹*exp (-y^2/(2*(2*a)))))
        have hS' : 0<sqrt (2*π*(2*a)) := sqrt_pos.2 (by positivity)
        rw [show 2*(2*a)=4*a by ring]
        field_simp [hS'.ne']
  have hAbs : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hFG (hG.mul_left C)
  rw [(hasDerivAt_realWrappedGaussian hL hS u).deriv]
  change ‖∑' n, f n‖≤_
  apply (norm_tsum_le_tsum_norm hAbs).trans
  refine (hAbs.tsum_le_tsum hFG (hG.mul_left C)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (realWrappedGaussian_envelope hL (by positivity) u) hC

end
end DiffusionLower.Revision20261203
