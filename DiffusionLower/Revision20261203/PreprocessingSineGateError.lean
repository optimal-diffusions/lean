import DiffusionLower.Revision20261203.PreprocessingSineOrthantAnalytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Deterministic error on the genuine nonlinear score quotient used
in the small-smoothing pointwise oracle. The error is dimension-free
in the discarded total bridge mass, not in the number of orthants. -/

open Real
open scoped BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section

variable {I : Type*} [Fintype I]

private theorem physical_exponential_frequency_envelope {y : ℝ} (_hy : 0≤y) :
    y*exp (-y^2/2)≤1 := by
  rw [show -y^2/2= -(y^2/2) by ring,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),one_mul]
  have h := add_one_le_exp (y^2/2)
  nlinarith [sq_nonneg (y-1)]

theorem physical_normalized_sine_score_deriv_bound {a t : ℝ} (ha : 0≤a)
    (ht : 0<t) (x : ℝ) :
    |sqrt t*(a/(1+t)*exp (-(t/(1+t))*a^2/2)*cos (a*x/(1+t)))| ≤
      (sqrt (t/(1+t))*a)*exp (-(sqrt (t/(1+t))*a)^2/2) := by
  let s := t/(1+t)
  have hS : 0≤s := div_nonneg ht.le (by positivity)
  have hDen : 0 < 1+t := by positivity
  have hE : s*a^2=(sqrt s*a)^2 := by rw [mul_pow,sq_sqrt hS]
  have hR : sqrt t*(a/(1+t)) ≤ sqrt s*a := by
    rw [sqrt_div ht.le]
    have hSqrt : 1≤sqrt (1+t) := by
      simpa only [sqrt_one] using (sqrt_le_sqrt (show (1:ℝ)≤1+t by linarith))
    have hSq : sqrt (1+t) ≤ (1+t) := by
      nlinarith only [sq_sqrt hDen.le,hSqrt]
    rw [show sqrt t*(a/(1+t))=(sqrt t/(1+t))*a by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.2 hDen) hSq) ha
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (div_nonneg ha hDen.le),abs_of_pos (exp_pos _)]
  rw [← mul_assoc,← mul_assoc]
  calc
    _ ≤ sqrt t*(a/(1+t))*exp (-s*a^2/2) := mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    _ ≤ (sqrt s*a)*exp (-s*a^2/2) := mul_le_mul_of_nonneg_right hR (exp_nonneg _)
    _ = _ := by rw [← hE,show -(s*a^2)/2= -s*a^2/2 by ring]

theorem physical_normalized_sine_score_deriv_le_one {a t : ℝ} (ha : 0≤a)
    (ht : 0<t) (x : ℝ) :
    |sqrt t*(a/(1+t)*exp (-(t/(1+t))*a^2/2)*cos (a*x/(1+t)))| ≤ 1 := by
  exact (physical_normalized_sine_score_deriv_bound ha ht x).trans
    (physical_exponential_frequency_envelope (mul_nonneg (sqrt_nonneg _) ha))

theorem finite_score_quotient_stability [DecidableEq I]
    (a v b : I → ℝ) (j : I) (ha : ∀ i, 0≤a i) (hA : (∑ i, a i)≤1)
    (hv : ∀ i, |v i|≤1) (hb : ∀ i, |b i|≤1)
    {g q e : ℝ} (hg : g∈Set.Icc (0:ℝ) 1) (_hq : q∈Set.Icc (0:ℝ) 1)
    (he : |(1-q)*b j|≤e) :
    |(∑ i, a i*b i)/(2+∑ i, a i*v i)-(g*q)*(a j*b j/(2+a j*v j))| ≤
      2*(∑ i ∈ Finset.univ.erase j, a i)+(1-g)*a j+e := by
  classical
  let R := ∑ i ∈ Finset.univ.erase j, a i
  let B := ∑ i ∈ Finset.univ.erase j, a i*b i
  let V := ∑ i ∈ Finset.univ.erase j, a i*v i
  let u := a j*b j
  let C := 2+a j*v j
  have hsum (w : I → ℝ) : (∑ i, a i*w i) = (∑ i ∈ Finset.univ.erase j, a i*w i)+a j*w j :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  have hBounds (w : I → ℝ) (hw : ∀ i, |w i|≤1) :
      |∑ i ∈ Finset.univ.erase j, a i*w i| ≤ R := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (ha i)]
    exact mul_le_of_le_one_right (ha i) (hw i)
  have hB := hBounds b hb
  have hV := hBounds v hv
  have hj : a j≤1 := (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ j)).trans hA
  have hu : |u|≤a j := by
    unfold u
    rw [abs_mul,abs_of_nonneg (ha j)]
    exact mul_le_of_le_one_right (ha j) (hb j)
  have hC : 1≤C := by
    have h := mul_le_mul_of_nonneg_left (abs_le.1 (hv j)).1 (ha j)
    unfold C; linarith only [h,hj]
  have hCV : 1≤C+V := by
    have H : a j+R≤1 := by
      convert hA using 1
      unfold R
      rw [add_comm,Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have h := mul_le_mul_of_nonneg_left (abs_le.1 (hv j)).1 (ha j)
    have h' := (abs_le.1 hV).1
    unfold C
    linarith only [H,h,h']
  have hcv : 0<C+V := zero_lt_one.trans_le hCV
  have hc : 0<C := zero_lt_one.trans_le hC
  have hDrop : |(B+u)/(C+V)-u/C|≤2*R := by
    have H : (B+u)/(C+V)-u/C = B/(C+V)-u*V/((C+V)*C) := by
      field_simp [hc.ne',hcv.ne']
      ring
    rw [H]
    refine (abs_sub _ _).trans ?_
    have HV : 1≤(C+V)*C := by nlinarith only [hC,hCV,mul_nonneg (sub_nonneg.2 hC) (sub_nonneg.2 hCV)]
    rw [abs_div,abs_div,abs_of_pos hcv,abs_mul,abs_of_pos (mul_pos hcv hc)]
    have h1 : |B|/(C+V)≤R := (div_le_self (abs_nonneg _) hCV).trans hB
    have h2 : |u| * |V| / ((C+V)*C)≤R := (div_le_self (by positivity) HV).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hu.trans hj)).trans hV)
    linarith only [h1,h2]
  have hReduce : |u/C-(g*q)*(u/C)|≤(1-g)*a j+e := by
    have H : u/C-(g*q)*(u/C)=(1-g)*(u/C)+g*((1-q)*u/C) := by ring
    rw [H]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (sub_nonneg.2 hg.2),abs_div,abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _) hC).trans hu) (sub_nonneg.2 hg.2)
    · rw [abs_mul,abs_of_nonneg hg.1,abs_div,abs_of_pos hc]
      have hU : |(1-q)*u|≤e := by
        have H : (1-q)*u=a j*((1-q)*b j) := by unfold u; ring
        rw [H,abs_mul,abs_of_nonneg (ha j)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hj).trans he
      exact (mul_le_of_le_one_left (by positivity) hg.2).trans
        ((div_le_self (abs_nonneg _) hC).trans hU)
  rw [hsum v,hsum b]
  have hD : 2+(∑ i ∈ Finset.univ.erase j, a i*v i)+a j*v j=C+V := by unfold C V; ring
  rw [← add_assoc,hD]
  change |(B+u)/(C+V)-(g*q)*(u/C)|≤_
  refine (abs_sub_le _ (u/C) _).trans ?_
  linarith only [hDrop,hReduce]

end
end DiffusionLower.Revision20261203
