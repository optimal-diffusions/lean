import DiffusionLower.Cloud.RevisedInformation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The literal one-sixteenth posterior information tail of the current
manuscript, for its actual conditioned-Gaussian reference posterior. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open DiffusionLower.Cloud hiding posterior posterior_eq_ballCond isProbabilityMeasure_posterior centered_information_eq_energies
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

/-- The corrected negative logarithm has quadratic constant one on the
whole signed interval used for the posterior cumulant bound. -/
theorem neg_log_one_sub_sub_le_sq {θ : ℝ} (hθ : |θ| ≤ 1/2) :
    -Real.log (1-θ)-θ ≤ θ^2 := by
  let g : ℝ → ℝ := fun u => u^2+u+Real.log (1-u)
  have hd (u : ℝ) (hu : u ≤ 1/2) :
      HasDerivAt g (u*(1-2*u)/(1-u)) u := by
    have hn : 1-u ≠ 0 := by linarith
    have h := (((hasDerivAt_id u).pow 2).add (hasDerivAt_id u)).add
      (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).log hn)
    apply h.congr_deriv
    simp only [id_eq, Nat.cast_ofNat, show 2-1=(1:ℕ) by decide, pow_one, mul_one,Pi.sub_apply]
    field_simp
    ring
  have hc : ContinuousOn g (Icc (-(1/2):ℝ) (1/2)) := by
    intro u hu
    exact (hd u hu.2).continuousAt.continuousWithinAt
  have hnonneg : 0 ≤ g θ := by
    by_cases hpos : 0 ≤ θ
    · have hm : MonotoneOn g (Icc (0:ℝ) (1/2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.mono ?_) ?_ ?_
        · intro u hu
          exact ⟨by linarith [hu.1],hu.2⟩
        · intro u hu
          have hu' := interior_subset hu
          exact (hd u hu'.2).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hd u hu'.2).deriv]
          exact div_nonneg (mul_nonneg hu'.1 (by linarith [hu'.2])) (by linarith [hu'.2])
      have h := hm (show (0:ℝ) ∈ Icc 0 (1/2) by norm_num) ⟨hpos,(abs_le.mp hθ).2⟩ hpos
      simpa [g] using h
    · have hm : AntitoneOn g (Icc (-(1/2):ℝ) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono ?_) ?_ ?_
        · intro u hu
          exact ⟨hu.1,by linarith [hu.2]⟩
        · intro u hu
          have hu' := interior_subset hu
          exact (hd u (by linarith [hu'.2])).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hd u (by linarith [hu'.2])).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hu'.2 (by linarith [hu'.2])) (by linarith [hu'.2])
      have h := hm ⟨(abs_le.mp hθ).1,le_of_not_ge hpos⟩
        (show (0:ℝ) ∈ Icc (-(1/2):ℝ) 0 by norm_num) (le_of_not_ge hpos)
      simpa [g] using h
  dsimp [g] at hnonneg
  linarith

theorem log_mgf_gaussPotential_quadratic_sharp {m : ℕ} {σ R θ : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (hθ : |θ| ≤ 1/2) (c : Euc m) :
    Real.log (∫ y, Real.exp (θ*(gaussPotential c σ y-
      ∫ z, gaussPotential c σ z ∂ballCond c σ R)) ∂ballCond c σ R) ≤
      (m:ℝ)*θ^2 := by
  have ht : θ < 1 := by linarith [(abs_le.mp hθ).2]
  exact (log_mgf_gaussPotential_ballCond hσ hR ht c).trans
    (mul_le_mul_of_nonneg_left (neg_log_one_sub_sub_le_sq hθ) (Nat.cast_nonneg m))

open Cloud.Revised SquareRoot.ScalarConcentration
variable {m : ℕ}

private theorem real_le_exp_of_log_le {r b : ℝ} (h : Real.log r ≤ b) : r ≤ Real.exp b := by
  by_cases hr : 0 < r
  · rw [← Real.exp_log hr]
    exact Real.exp_le_exp.mpr h
  · exact (le_of_not_gt hr).trans (Real.exp_pos _).le

/-- Actual signed log-likelihood MGF; no factor involving the possibly
unbounded query point or the noise variance. -/
theorem exp_centeredInformation_le_sharp (hm : 1 ≤ m) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| ≤ 1/4) (x : Euc m) :
    (∫ y, Real.exp (θ * centeredInformation m t x y) ∂posterior m t x) ≤
      Real.exp (4 * (m : ℝ) * θ^2) := by
  let p := posterior m t x
  let V := gaussPotential (postCenter t x) (postScale t)
  let F := referenceEnergy (m := m)
  let Vc := fun y => V y - ∫ z, V z ∂p
  let Fc := fun y => F y - ∫ z, F z ∂p
  let R := Real.sqrt (m : ℝ)
  have hR : 0 < R := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
  have hR2 : R^2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hp : p = ballCond (postCenter t x) (postScale t) R := posterior_eq_ballCond ht hm x
  let := isProbabilityMeasure_posterior ht hm x
  have hσ := postScale_pos ht
  have hσ1 : postScale t^2 ≤ 1 := by
    rw [postScale_sq ht]
    exact (div_le_one (by positivity : 0 < 1+t)).mpr (by linarith)
  have hcutV : |(-2:ℝ)*θ| ≤ 1/2 := by rw [abs_mul]; norm_num; linarith
  have hcutF : |(2:ℝ)*θ| ≤ 1/2 := by rw [abs_mul]; norm_num; linarith
  have hVcont : Continuous Vc :=
    (contDiff_gaussPotential _ _).continuous.sub continuous_const
  have hFcont : Continuous Fc := contDiff_referenceEnergy.continuous.sub continuous_const
  have hVi : Integrable (fun y => Real.exp (((-2:ℝ)*θ) * Vc y)) p := by
    rw [hp]
    exact integrable_exp_mul_continuous_ballCond hσ hR _ hVcont _
  have hFi : Integrable (fun y => Real.exp (((2:ℝ)*θ) * Fc y)) p := by
    rw [hp]
    exact integrable_exp_mul_continuous_ballCond hσ hR _ hFcont _
  have hV : (∫ y, Real.exp (((-2:ℝ)*θ) * Vc y) ∂p) ≤ Real.exp (4 * (m : ℝ) * θ^2) := by
    apply real_le_exp_of_log_le
    have hh := log_mgf_gaussPotential_quadratic_sharp hσ hR hcutV (postCenter t x)
    simpa only [p, hp, Vc, V, mul_pow, neg_sq] using
      hh.trans (show (m : ℝ) * ((-2:ℝ)*θ)^2 ≤ 4 * (m : ℝ)*θ^2 by ring_nf; rfl)
  have hF : (∫ y, Real.exp (((2:ℝ)*θ) * Fc y) ∂p) ≤ Real.exp (4 * (m : ℝ) * θ^2) := by
    apply real_le_exp_of_log_le
    have hh := log_mgf_referenceEnergy_ballCond hσ hR hσ1 hcutF (postCenter t x)
    have hc : R^2*((2:ℝ)*θ)^2 ≤ 4 * (m : ℝ)*θ^2 := by
      rw [hR2]
      have he : 0 ≤ (m : ℝ)*θ^2 := by positivity
      nlinarith
    simpa only [p, hp, Fc, F] using hh.trans hc
  have hpoint (y : Euc m) :
      Real.exp (θ*centeredInformation m t x y) ≤
        (1/2 : ℝ)*Real.exp (((-2:ℝ)*θ) * Vc y) +
        (1/2 : ℝ)*Real.exp (((2:ℝ)*θ) * Fc y) := by
    have he : centeredInformation m t x y = -Vc y + Fc y :=
      centered_information_eq_energies hm ht x y
    rw [he]
    let a := -θ * Vc y
    let b := θ * Fc y
    have ha : ((-2:ℝ)*θ) * Vc y = a + a := by dsimp [a]; ring
    have hb : ((2:ℝ)*θ) * Fc y = b + b := by dsimp [b]; ring
    have hab : θ * (-Vc y + Fc y) = a+b := by dsimp [a,b]; ring
    rw [ha,hb,hab,Real.exp_add,Real.exp_add,Real.exp_add]
    nlinarith [sq_nonneg (Real.exp a - Real.exp b)]
  calc
    _ ≤ ∫ y, ((1/2 : ℝ)*Real.exp (((-2:ℝ)*θ) * Vc y) +
        (1/2 : ℝ)*Real.exp (((2:ℝ)*θ) * Fc y)) ∂p :=
      integral_mono (integral_exp_centeredInformation hm ht x θ)
        ((hVi.const_mul _).add (hFi.const_mul _)) hpoint
    _ = (1/2:ℝ) * (∫ y, Real.exp (((-2:ℝ)*θ) * Vc y) ∂p) +
        (1/2:ℝ) * (∫ y, Real.exp (((2:ℝ)*θ) * Fc y) ∂p) := by
      rw [integral_add (hVi.const_mul _) (hFi.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

/-- Uniform two-sided information tail for every positive physical variance. -/
theorem posterior_information_tail_sharp (hm : 1 ≤ m) {t v : ℝ} (ht : 0 < t)
    (hv : 0 < v) (x : Euc m) :
    (posterior m t x).real {y | v < |centeredInformation m t x y|} ≤
      2 * Real.exp (-(1/16) * min (v^2/(m : ℝ)) v) := by
  let := isProbabilityMeasure_posterior ht hm x
  let X := fun y => centeredInformation m t x y / 2
  have hExp (θ : ℝ) (_ : |θ| ≤ 1/2) :
      Integrable (fun y => Real.exp (θ * X y)) (posterior m t x) := by
    convert integral_exp_centeredInformation hm ht x (θ/2) using 1
    ext y
    congr 1
    dsimp [X]
    ring
  have hcgf (θ : ℝ) (hθ : |θ| ≤ 1/2) :
      cgf X (posterior m t x) θ ≤ (m : ℝ) * θ^2 := by
    have hθ' : |θ/2| ≤ 1/4 := by rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
    have hb := exp_centeredInformation_le_sharp hm ht hθ' x
    have hEq : (fun y => Real.exp (θ * X y)) =
        fun y => Real.exp ((θ/2)*centeredInformation m t x y) := by
      ext y
      congr 1
      dsimp [X]
      ring
    unfold cgf mgf
    rw [hEq]
    have hB : 4 * (m : ℝ) * (θ/2)^2 = (m : ℝ) * θ^2 := by ring
    rw [hB] at hb
    have hp : 0 < ∫ y, Real.exp ((θ/2)*centeredInformation m t x y) ∂posterior m t x :=
      integral_exp_pos (integral_exp_centeredInformation hm ht x (θ/2))
    exact (Real.log_le_log hp hb).trans_eq (Real.log_exp _)
  have htail := two_sided_tail_of_cgf (posterior m t x) hExp (B := 1) (m := (m : ℝ))
    (by norm_num) (by exact_mod_cast hm) (by simpa only [one_mul] using hcgf) (v := v/2) (by positivity)
  have heq : {y | v/2 < |X y|} = {y | v < |centeredInformation m t x y|} := by
    ext y
    change v/2 < |centeredInformation m t x y / 2| ↔
      v < |centeredInformation m t x y|
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    constructor <;> intro h <;> linarith
  rw [heq] at htail
  apply htail.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hh : min (v^2/(m : ℝ)) v / 4 ≤ min ((v/2)^2/(m : ℝ)) (v/2) := by
    apply le_min
    · linarith [min_le_left (v^2/(m : ℝ)) v,
        show (v/2)^2/(m : ℝ) = (v^2/(m : ℝ))/4 by ring]
    · linarith [min_le_right (v^2/(m : ℝ)) v]
  linarith

end DiffusionLower.CurrentManuscript
