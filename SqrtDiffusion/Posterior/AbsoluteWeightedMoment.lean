import SqrtDiffusion.Posterior.WeightedEulerTiltPartition

/-! # Polynomial absolute first moments from a genuine weighted exponential bound

The weight need not normalize or be positive as a complex density. This real
lemma applies to its norm, and uses only the stated nonnegative absolute weight.
-/
noncomputable section
namespace SqrtDiffusion.Posterior
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {W Θ : Ω → ℝ} {θ D : ℝ}

theorem integrable_weighted_statistic_of_exp (hW : Measurable W) (hΘ : Measurable Θ)
    (hW0 : ∀ y,0≤W y) (hΘ0 : ∀ y,0≤Θ y) (hθ : 0<θ)
    (he : Integrable (fun y => W y*Real.exp (θ*Θ y)) μ) :
    Integrable (fun y => W y*Θ y) μ := by
  apply (he.const_mul (1/θ)).mono' (hW.mul hΘ).aestronglyMeasurable
  filter_upwards [] with y
  change ‖W y*Θ y‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hW0 y) (hΘ0 y))]
  have hb : θ*Θ y≤Real.exp (θ*Θ y) := by linarith [Real.add_one_le_exp (θ*Θ y)]
  have hm := mul_le_mul_of_nonneg_left hb (hW0 y)
  have hd : W y*Θ y≤(W y*Real.exp (θ*Θ y))/θ :=
    (le_div_iff₀ hθ).mpr (by nlinarith [hm])
  convert hd using 1
  ring

theorem integral_weighted_statistic_le_of_exp (hW : Measurable W) (hΘ : Measurable Θ)
    (hW0 : ∀ y,0≤W y) (hΘ0 : ∀ y,0≤Θ y) (hθ : 0<θ) (hD : 1≤D)
    (hWi : Integrable W μ) (hEi : Integrable (fun y => W y*Real.exp (θ*Θ y)) μ)
    (hMass : (∫ y,W y ∂μ)≤4) (hExp : (∫ y,W y*Real.exp (θ*Θ y) ∂μ)≤4*Real.exp D) :
    (∫ y,W y*Θ y ∂μ)≤12*D/θ := by
  let R := D+Real.log 4
  have hR : 1≤R := by dsimp [R]; linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤4)]
  have hlog : Real.log (4:ℝ)≤2 := by
    have he : Real.log (4:ℝ)=2*Real.log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    rw [he]
    linarith [Real.log_two_lt_d9]
  have hI := integrable_weighted_statistic_of_exp hW hΘ hW0 hΘ0 hθ hEi
  have heq : Real.exp (-R)*(4*Real.exp D)=1 := by
    dsimp [R]
    rw [Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]
    field_simp
  have hp (y : Ω) : θ*(W y*Θ y)≤(R-1)*W y+Real.exp (-R)*(W y*Real.exp (θ*Θ y)) := by
    have he := Real.add_one_le_exp (θ*Θ y-R)
    have hm := mul_le_mul_of_nonneg_left he (hW0 y)
    rw [Real.exp_sub] at hm
    rw [Real.exp_neg]
    calc
      _ = W y*(θ*Θ y-R+1)+(R-1)*W y := by ring
      _ ≤ W y*(Real.exp (θ*Θ y)/Real.exp R)+(R-1)*W y := add_le_add_left hm _
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hi := integral_mono (hI.const_mul θ) ((hWi.const_mul (R-1)).add (hEi.const_mul (Real.exp (-R)))) hp
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add (hWi.const_mul (R-1)) (hEi.const_mul (Real.exp (-R))),
    integral_const_mul,integral_const_mul] at hi
  have hm := mul_le_mul_of_nonneg_left hMass (sub_nonneg.mpr hR)
  have he := mul_le_mul_of_nonneg_left hExp (Real.exp_pos (-R)).le
  rw [heq] at he
  apply (le_div_iff₀ hθ).mpr
  dsimp [R] at hi hm
  nlinarith

end SqrtDiffusion.Posterior
