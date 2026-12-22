import DiffusionLower.Revision20261203.PreprocessingWrappedA20
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! True joint continuity of the one-dimensional wrapped heat factor
and its first spatial derivative on strictly positive variances.
One uniform lattice domination is proved on each physical local box. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace DiffusionLower.Revision20261203
noncomputable section

def wrappedJointTerm (differentiate : Bool) (ell : ℝ) (n : ℤ) (q : ℝ × ℝ) : ℝ :=
  let y := q.2+ell*n
  ell*((sqrt (2*π*q.1))⁻¹ * exp (-y^2/(2*q.1))) *
    (if differentiate then -y/q.1 else 1)

private theorem wrapped_joint_moment {b : ℝ} (hb : 0 < b) (y : ℝ) :
    |y| *exp (-y^2/(4*b)) ≤ 1+b := by
  have hq : 0 ≤ y^2/(4*b) := by positivity
  have hY : |y| ≤ 1+b*(y^2/(4*b)) := by
    rw [show b*(y^2/(4*b))=y^2/4 by field_simp]
    nlinarith only [sq_nonneg (|y|-2),sq_abs y]
  have hExp : |y| ≤ (1+b)*exp (y^2/(4*b)) := by
    refine hY.trans ?_
    have h0 : 1 ≤ exp (y^2/(4*b)) := one_le_exp hq
    have h1 : y^2/(4*b) ≤ exp (y^2/(4*b)) := by linarith [add_one_le_exp (y^2/(4*b))]
    linarith [mul_le_mul_of_nonneg_left h1 hb.le]
  calc
    _ ≤ ((1+b)*exp (y^2/(4*b)))*exp (-y^2/(4*b)) :=
      mul_le_mul_of_nonneg_right hExp (exp_nonneg _)
    _ = _ := by rw [mul_assoc,← exp_add,show y^2/(4*b)+ -y^2/(4*b)=0 by ring,exp_zero,mul_one]

private theorem wrapped_joint_term_domination (differentiate : Bool)
    {ell a b u0 : ℝ} (hL : 0 < ell) (ha : 0 < a) (hb : 0 < b)
    (q : ℝ × ℝ) (hqa : a ≤ q.1) (hqb : q.1 ≤ b) (hU : |q.2-u0| ≤ 1)
    (n : ℤ) :
    ‖wrappedJointTerm differentiate ell n q‖ ≤
      ell*(sqrt (2*π*a))⁻¹*(1+(1+b)/a)*exp (1/(4*b)) *
        exp (-(u0+ell*n)^2/(8*b)) := by
  let y := q.2+ell*n
  let z := u0+ell*n
  let K := (sqrt (2*π*a))⁻¹
  have hS : 0 < q.1 := ha.trans_le hqa
  have hK : 0 ≤ K := by unfold K; positivity
  have hDiff : (y-z)^2 ≤ 1 := by
    have hh : |y-z| ≤ 1 := by
      rw [show y-z=q.2-u0 by unfold y z; ring]
      exact hU
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hh
  have hYY : z^2/2-1 ≤ y^2 := by nlinarith only [hDiff,sq_nonneg (y+(y-z))]
  have hInv : (sqrt (2*π*q.1))⁻¹ ≤ K := by
    unfold K
    exact (inv_le_inv₀ (by positivity : 0<sqrt (2*π*q.1)) (by positivity : 0<sqrt (2*π*a))).2
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqa (by positivity)))
  have hEleft : exp (-y^2/(2*q.1)) ≤ exp (-y^2/(2*b)) := by
    apply exp_le_exp.2
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hqb (by norm_num))
  have hE : exp (-y^2/(4*b)) ≤ exp (1/(4*b))*exp (-z^2/(8*b)) := by
    rw [← exp_add,exp_le_exp]
    rw [show 1/(4*b)+ -z^2/(8*b)=(1-z^2/2)/(4*b) by ring]
    exact div_le_div_of_nonneg_right (by linarith [hYY]) (by positivity)
  have hM : exp (-y^2/(2*q.1))*|(if differentiate then -y/q.1 else 1)| ≤
      (1+(1+b)/a)*(exp (1/(4*b))*exp (-z^2/(8*b))) := by
    cases differentiate with
    | false =>
      simp only [Bool.false_eq_true,ite_false,abs_one,mul_one]
      refine (hEleft.trans ((exp_le_exp.2 ?_).trans hE)).trans ?_
      · rw [neg_div,neg_div,neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      · exact le_mul_of_one_le_left (by positivity)
          (by linarith [div_nonneg (show 0≤1+b by linarith) ha.le])
    | true =>
      simp only [ite_true,abs_div,abs_neg,abs_of_pos hS]
      have hR : |y|/q.1 ≤ |y|/a :=
        div_le_div_of_nonneg_left (abs_nonneg _) ha hqa
      have hh := mul_le_mul hEleft hR (by positivity : 0≤|y|/q.1) (exp_nonneg _)
      refine hh.trans ?_
      rw [show exp (-y^2/(2*b))=exp (-y^2/(4*b))*exp (-y^2/(4*b)) by rw [← exp_add]; congr 1; ring]
      calc
        _ = ((|y| *exp (-y^2/(4*b)))/a)*exp (-y^2/(4*b)) := by ring
        _ ≤ ((1+b)/a)*(exp (1/(4*b))*exp (-z^2/(8*b))) :=
          mul_le_mul (div_le_div_of_nonneg_right (wrapped_joint_moment hb y) ha.le) hE
            (exp_nonneg _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  unfold wrappedJointTerm
  change |ell*((sqrt (2*π*q.1))⁻¹*exp (-y^2/(2*q.1))) *
      (if differentiate then -y/q.1 else 1)| ≤ _
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hL,abs_of_nonneg (by positivity : 0≤(sqrt (2*π*q.1))⁻¹),
    abs_of_pos (exp_pos _)]
  calc
    _ = ell*((sqrt (2*π*q.1))⁻¹*(exp (-y^2/(2*q.1))*|(if differentiate then -y/q.1 else 1)|)) := by ring
    _ ≤ ell*(K*((1+(1+b)/a)*(exp (1/(4*b))*exp (-z^2/(8*b))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hInv hM (by positivity) hK) hL.le
    _ = _ := by unfold K z; ring

def wrappedPositiveChart : Set (ℝ × ℝ) := {q | 0 < q.1}

theorem isOpen_wrappedPositiveChart : IsOpen wrappedPositiveChart :=
  isOpen_lt continuous_const continuous_fst

theorem wrapped_joint_tsum_continuousOn (differentiate : Bool) {ell : ℝ} (hL : 0 < ell) :
    ContinuousOn (fun q => ∑' n, wrappedJointTerm differentiate ell n q) wrappedPositiveChart := by
  intro q0 h0
  have h0' : 0 < q0.1 := h0
  let a := q0.1/2
  let b := 2*q0.1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  let U : Set (ℝ×ℝ) := {q | a < q.1 ∧ q.1 < b ∧ |q.2-q0.2| < 1}
  have hOpen : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt ((continuous_snd.sub continuous_const).abs : Continuous (fun q : ℝ×ℝ => |q.2-q0.2|)) continuous_const))
  have hN : q0∈U := by
    exact ⟨by unfold a; linarith,by unfold b; linarith,by simp⟩
  let K := ell*(sqrt (2*π*a))⁻¹*(1+(1+b)/a)*exp (1/(4*b))
  let bound := fun n : ℤ => K*exp (-(q0.2+ell*n)^2/(8*b))
  have hSummable : Summable bound := by
    let s : ℝ≥0 := ⟨4*b,by positivity⟩
    have hs : 0 < s := by exact_mod_cast (show (0:ℝ)<4*b by positivity)
    have H := (summable_gaussianPDF_real_wrapped hL hs q0.2).mul_left (K*sqrt (2*π*(4*b)))
    apply H.congr
    intro n
    unfold bound gaussianPDFReal
    simp only [sub_zero]
    change K*sqrt (2*π*(4*b))*((sqrt (2*π*(4*b)))⁻¹*exp (-(q0.2+ell*n)^2/(2*(4*b))))=_
    rw [show 2*(4*b)=8*b by ring]
    field_simp
  have hTerm (n : ℤ) : ContinuousOn (wrappedJointTerm differentiate ell n) U := by
    have hp (q : ℝ×ℝ) (hq : q∈U) : 0 < q.1 := ha.trans hq.1
    have hY : ContinuousOn (fun q : ℝ×ℝ => q.2+ell*(n:ℝ)) U := by fun_prop
    have hS : ContinuousOn (fun q : ℝ×ℝ => sqrt (2*π*q.1)) U := by fun_prop
    have hDen : ContinuousOn (fun q : ℝ×ℝ => 2*q.1) U := by fun_prop
    have hArg : ContinuousOn (fun q : ℝ×ℝ => -(q.2+ell*(n:ℝ))^2/(2*q.1)) U :=
      (hY.pow 2).neg.div hDen (fun q hq => (mul_pos (by norm_num : (0:ℝ)<2) (hp q hq)).ne')
    have hN' : ContinuousOn (fun q : ℝ×ℝ => exp (-(q.2+ell*(n:ℝ))^2/(2*q.1))) U :=
      continuous_exp.comp_continuousOn hArg
    unfold wrappedJointTerm
    apply ((continuousOn_const.mul ((hS.inv₀
      (fun q hq => (sqrt_pos.2 (mul_pos (mul_pos (by norm_num) pi_pos) (hp q hq))).ne')).mul hN'))).mul
    cases differentiate with
    | false => simpa only [Bool.false_eq_true,ite_false] using (continuousOn_const (c:=(1:ℝ)) (s:=U))
    | true =>
      simp only [ite_true]
      exact hY.neg.div continuousOn_fst (fun q hq => (hp q hq).ne')
  have hSeries : ContinuousOn (fun q => ∑' n, wrappedJointTerm differentiate ell n q) U :=
    continuousOn_tsum hTerm hSummable (fun n q hQ =>
      wrapped_joint_term_domination differentiate hL ha hb q hQ.1.le hQ.2.1.le hQ.2.2.le n)
  exact ((hSeries q0 hN).continuousAt (hOpen.mem_nhds hN)).continuousWithinAt

theorem wrapped_k_joint_continuousOn {ell : ℝ} (hL : 0 < ell) :
    ContinuousOn (fun q : ℝ×ℝ => realWrappedGaussian ell (Real.toNNReal q.1) q.2)
      wrappedPositiveChart := by
  apply (wrapped_joint_tsum_continuousOn false hL).congr
  intro q hq
  have hQ : 0 < q.1 := hq
  unfold realWrappedGaussian
  apply tsum_congr
  intro n
  unfold gaussianPDFReal wrappedJointTerm
  simp only [sub_zero,Real.coe_toNNReal _ hQ.le,Bool.false_eq_true,ite_false,mul_one]

theorem wrapped_k_deriv_joint_continuousOn {ell : ℝ} (hL : 0 < ell) :
    ContinuousOn (fun q : ℝ×ℝ => deriv (realWrappedGaussian ell (Real.toNNReal q.1)) q.2)
      wrappedPositiveChart := by
  apply (wrapped_joint_tsum_continuousOn true hL).congr
  intro q hq
  have hQ : 0 < q.1 := hq
  have hs : 0 < Real.toNNReal q.1 := by exact_mod_cast (Real.coe_toNNReal _ hQ.le) ▸ hQ
  change deriv (realWrappedGaussian ell (Real.toNNReal q.1)) q.2 = _
  rw [(hasDerivAt_realWrappedGaussian hL hs q.2).deriv]
  apply tsum_congr
  intro n
  unfold gaussianPDFReal wrappedJointTerm
  simp only [sub_zero,Real.coe_toNNReal _ hQ.le,ite_true]
  ring

end
end DiffusionLower.Revision20261203
