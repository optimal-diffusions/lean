import DiffusionLower.Revision20261203.PreprocessingSinePhysicalField
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Dimension-free calibrated spatial Lipschitz bound for the
programmed score. The finite grid and very large frequencies do not
appear in the bound. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1700000
variable {r k : ℕ}

private theorem sine_exp_damping {y : ℝ} (hy : 0≤y) :
    y*exp (-y^2/2)≤2 ∧ y^2*exp (-y^2/2)≤2 := by
  have he : exp (-y^2/2)≤1 := exp_le_one_iff.2 (by linarith only [sq_nonneg y])
  have h2 : y^2*exp (-y^2/2)≤2 := by
    have H := mul_le_mul_of_nonneg_right (add_one_le_exp (y^2/2)) (exp_nonneg (-y^2/2))
    rw [← exp_add] at H
    rw [show y^2/2 + -y^2/2 =0 by ring,exp_zero] at H
    nlinarith only [H,exp_nonneg (-y^2/2)]
  refine ⟨?_,h2⟩
  by_cases H : y≤1
  · have J := mul_le_mul (show y≤1 from H) he (exp_nonneg _) zero_le_one
    linarith only [J]
  · have J := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_not_ge H) hy) (exp_nonneg (-y^2/2))
    nlinarith only [J,h2]

theorem sine_native_value_and_slope_spatial {t w : ℝ} (ht : 0<t) (hw : 0≤w)
    (sg : Bool) (x x' : ℝ) :
    |sineNativeValue w (orthantSign sg) t x|≤1 ∧
    |sineNativeSlope w (orthantSign sg) t x|≤2/sqrt t ∧
    |sineNativeValue w (orthantSign sg) t x-sineNativeValue w (orthantSign sg) t x'|≤
      (2/sqrt t)*|x-x'| ∧
    |sineNativeSlope w (orthantSign sg) t x-sineNativeSlope w (orthantSign sg) t x'|≤
      (2/t)*|x-x'| := by
  let a := w/(1+t)
  let q := sqrt (t/(1+t))*w
  let D := exp (-q^2/2)
  let b := sqrt t
  have hb : 0<b := sqrt_pos.2 ht
  have hb2 : b^2=t := sq_sqrt ht.le
  have hq : 0≤q := by unfold q; positivity
  have ha : 0≤a := by unfold a; positivity
  have hD : 0≤D := exp_nonneg _
  have hS : |orthantSign sg|=1 := by cases sg <;> simp [orthantSign]
  have hx (z : ℝ) : w*z/(1+t)=a*z := by unfold a; ring
  have hQ : q^2=(t/(1+t))*w^2 := by unfold q; rw [mul_pow,sq_sqrt (by positivity)]
  have he (z : ℝ) : sineNativeValue w (orthantSign sg) t z=orthantSign sg*D*sin (a*z) := by
    unfold sineNativeValue D
    rw [hx, hQ,neg_mul]
  have hs (z : ℝ) : sineNativeSlope w (orthantSign sg) t z=orthantSign sg*a*D*cos (a*z) := by
    unfold sineNativeSlope D a
    rw [hx,hQ,neg_mul]
  have hA : (a*b)^2≤q^2 := by
    rw [hQ,mul_pow,hb2]
    unfold a
    rw [div_pow]
    have H : w^2/(1+t)^2≤w^2/(1+t) :=
      div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by nlinarith only [ht,sq_nonneg t])
    have J := mul_le_mul_of_nonneg_right H ht.le
    convert J using 1
    ring
  have hA1 : a*b≤q := (sq_le_sq₀ (by positivity) hq).1 hA
  obtain ⟨h1,h2⟩ := sine_exp_damping hq
  have hC : a*D≤2/b := by
    apply (le_div_iff₀ hb).2
    calc
      _ = (a*b)*D := by ring
      _ ≤ q*D := mul_le_mul_of_nonneg_right hA1 hD
      _ ≤ 2 := h1
  have hE : a^2*D≤2/t := by
    apply (le_div_iff₀ ht).2
    calc
      _ = (a*b)^2*D := by rw [mul_pow,hb2]; ring
      _ ≤ q^2*D := mul_le_mul_of_nonneg_right hA hD
      _ ≤ 2 := h2
  refine ⟨sineNativeValue_abs_le_one ht w x sg,?_,?_,?_⟩
  · rw [hs,abs_mul,abs_mul,abs_mul,hS,one_mul,abs_of_nonneg ha,abs_of_nonneg hD]
    exact (mul_le_of_le_one_right (mul_nonneg ha hD) (abs_cos_le_one _)).trans hC
  · rw [he,he,← mul_sub,abs_mul,abs_mul,hS,one_mul,abs_of_nonneg hD]
    have hL := abs_sin_sub_sin_le (a*x) (a*x')
    rw [← mul_sub,abs_mul,abs_of_nonneg ha] at hL
    calc
      _ ≤ D*(a*|x-x'|) := mul_le_mul_of_nonneg_left hL hD
      _ = (a*D)*|x-x'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (abs_nonneg _)
  · rw [hs,hs,← mul_sub,abs_mul,abs_mul,abs_mul,hS,one_mul,abs_of_nonneg ha,abs_of_nonneg hD]
    have hL := abs_cos_sub_cos_le (a*x) (a*x')
    rw [← mul_sub,abs_mul,abs_of_nonneg ha] at hL
    calc
      _ ≤ (a*D)*(a*|x-x'|) := mul_le_mul_of_nonneg_left hL (mul_nonneg ha hD)
      _ = (a^2*D)*|x-x'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hE (abs_nonneg _)

theorem sine_bridge_single_weight_lipschitz {h t L : ℝ} (hh : 0<h) (ht : 0<t)
    (hL : 0≤L) (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (j : Orthant r) (z z' : Euc r) :
    |physicalBridgeOrthantWeight h t j z-physicalBridgeOrthantWeight h t j z'|≤
      2*((r:ℝ)*L/h)*‖z-z'‖/(1+t) := by
  classical
  let w := fun i : Orthant r => if i=j then (1:ℝ) else 0
  have hW : ∀ i, |w i|≤1 := by intro i; by_cases he : i=j <;> simp [w,he]
  have hBW := actual_sine_bridge_weighted_label_bound hh ht hL zero_le_one hχ w hW z z'
  have he (z₀ : Euc r) : (∑ i, physicalBridgeOrthantWeight h t i z₀*w i)=
      physicalBridgeOrthantWeight h t j z₀ := by
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ j)]
    · simp [w]
    · intro i _ hi
      simp [w,hi]
  rw [he z,he z',mul_one] at hBW
  exact hBW

end
end DiffusionLower.Revision20261203
