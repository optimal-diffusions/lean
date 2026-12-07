import DiffusionLower.Cloud.RevisedGaussianMedian
import DiffusionLower.Cloud.SmallBall
import DiffusionLower.Cloud.Witness

/-!
# Gaussian bounds for the literal half-coordinate decoder

At a true word, completion of the square gives a dimension-exponential
noncentral Gaussian tail. At any fixed output, the small-ball bound at
s=1/6 and the exact ball median give the source's false-hit exponent.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Cloud.Revised
noncomputable section

private theorem exp_shift_density {d : ℕ} {s : ℝ} (hs : s < 1/2)
    (x y : Euc d) :
    -‖y‖^2/2 + s*‖y-x‖^2 =
      s*‖x‖^2/(1-2*s) -
        (1/2-s)*‖y-((-s/(1/2-s)) • x)‖^2 := by
  have hne : (1/2-s) ≠ 0 := by linarith
  have hne' : (1-2*s) ≠ 0 := by linarith
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  field_simp [hne, hne']
  ring

private theorem integrable_exp_shift {d : ℕ} {s : ℝ} (hs : s < 1/2) (x : Euc d) :
    Integrable (fun y => Real.exp (s*‖y-x‖^2)) (stdGaussian (Euc d)) := by
  rw [SqrtDiffusion.Channel.stdGaussian_integrable_iff_density]
  let a := (-s/(1/2-s)) • x
  let K := SqrtDiffusion.Channel.gaussianConstant (Fin d) * Real.exp (s*‖x‖^2/(1-2*s))
  have hshift : MeasurePreserving (fun y : Euc d => y - a) volume volume := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Euc d)) (-a))
  have hint := SqrtDiffusion.Channel.integrable_exp_neg_norm_sq
    (ι:=Fin d) (1/2-s) (sub_pos.mpr hs)
  have htrans := (hshift.integrable_comp_of_integrable hint).const_mul K
  convert htrans using 1
  ext y
  dsimp [K,a,Function.comp_def]
  rw [mul_assoc, ← Real.exp_add, exp_shift_density hs x y, sub_eq_add_neg, Real.exp_add]
  ring

private theorem gaussian_exp_shift {d : ℕ} {s : ℝ} (hs : s < 1/2) (x : Euc d) :
    (∫ y, Real.exp (s*‖y-x‖^2) ∂stdGaussian (Euc d)) =
      Real.exp (s*‖x‖^2/(1-2*s)) * (1-2*s)^(-(d:ℝ)/2) := by
  let a := (-s/(1/2-s)) • x
  let G := SqrtDiffusion.Channel.gaussianConstant (Fin d)
  rw [SqrtDiffusion.Channel.integral_stdGaussian_density]
  have hf (y : Euc d) :
      G*Real.exp (-‖y‖^2/2)*Real.exp (s*‖y-x‖^2) =
        Real.exp (s*‖x‖^2/(1-2*s))*(G*Real.exp (-(1/2-s)*‖y-a‖^2)) := by
    dsimp [a]
    rw [mul_assoc, ← Real.exp_add, exp_shift_density hs x y, sub_eq_add_neg, Real.exp_add]
    ring
  change (∫ y : Euc d, G*Real.exp (-‖y‖^2/2)*Real.exp (s*‖y-x‖^2)) = _
  simp_rw [hf]
  rw [integral_const_mul]
  have htr := integral_sub_right_eq_self (μ := (volume : Measure (Euc d)))
    (fun y : Euc d => G*Real.exp (-(1/2-s)*‖y‖^2)) a
  rw [htr]
  have hn := SqrtDiffusion.Channel.integral_stdGaussian_exp_norm_sq (ι:=Fin d) s hs
  rw [SqrtDiffusion.Channel.integral_stdGaussian_density] at hn
  simp only [Fintype.card_fin] at hn
  have he (y : Euc d) :
      G*Real.exp (-(1/2-s)*‖y‖^2) =
        G*Real.exp (-‖y‖^2/2)*Real.exp (s*‖y‖^2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  dsimp [G]
  rw [hn]

/-- A word in the public ball has dimension-exponentially few decoding misses
under one unit of physical Gaussian variance. -/
theorem gaussian_recognition_tail {d : ℕ} (x : Euc d) (hx : x ∈ publicBall d) :
    (stdGaussian (Euc d)).real {g : Euc d | (3*d:ℝ) ≤ ‖g-x‖^2}
      ≤ Real.exp (-(d:ℝ)/20) := by
  have hs : (1/12:ℝ) < 1/2 := by norm_num
  have hint := integrable_exp_shift hs x
  have hmgf := gaussian_exp_shift hs x
  have hmark := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ:=stdGaussian (Euc d)) (X:=fun g : Euc d => ‖g-x‖^2) (t:=1/12)
    (3*d) (by norm_num) hint
  rw [mgf, hmgf] at hmark
  refine hmark.trans ?_
  have hn : ‖x‖ ≤ Real.sqrt d := by
    simpa only [publicBall, Metric.mem_closedBall, dist_zero_right] using hx
  have hsq : ‖x‖^2 ≤ (d:ℝ) := by
    simpa only [Real.sq_sqrt (by positivity : (0:ℝ) ≤ d)] using
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hn
  have hlog : -Real.log (5/6) ≤ (1/5 : ℝ) := by
    rw [← Real.log_inv, show ((5/6:ℝ)⁻¹) = 6/5 by norm_num]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6/5)
    linarith
  rw [show (1:ℝ)-2*(1/12) = 5/6 by norm_num, Real.rpow_def_of_pos (by norm_num)]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  norm_num
  nlinarith only [hsq, mul_le_mul_of_nonneg_right hlog (show (0:ℝ) ≤ d by positivity)]

/-- Exponential rate available before paying for the number of private words. -/
def falseHitRate : ℝ := Real.log (4/3)/2-1/8

theorem falseHitRate_pos : 0 < falseHitRate := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)
    (by norm_num : (3/4:ℝ) ≠ 1)
  rw [show (3/4:ℝ) = (4/3:ℝ)⁻¹ by norm_num, Real.log_inv] at h
  unfold falseHitRate
  linarith

theorem gaussian_false_hit {d : ℕ} (x : Euc d) :
    (stdGaussian (Euc d)).real {y : Euc d | ‖(1/2:ℝ) • x-y‖^2 ≤ 3*(d:ℝ)/4}
        ≤ Real.exp (-falseHitRate*d) := by
  have hr : 0 ≤ 3*(d:ℝ)/4 := by positivity
  have hsmall := DiffusionLower.Cloud.gaussian_small_ball (lam:=1/6)
    (r:=Real.sqrt (3*(d:ℝ)/4)) (by norm_num) ((1/2:ℝ) • x)
  have hEq :
      {y : Euc d | ‖(1/2:ℝ) • x-y‖^2 ≤ 3*(d:ℝ)/4} =
        {y : Euc d | ‖y-(1/2:ℝ) • x‖ ≤ Real.sqrt (3*(d:ℝ)/4)} := by
    ext y
    rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq, norm_sub_rev ((1/2:ℝ) • x) y]
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hr]
  rw [hEq]
  refine hsmall.trans (le_of_eq ?_)
  rw [Real.sq_sqrt hr, show (1:ℝ)+2*(1/6) = 4/3 by norm_num,
    Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
  unfold falseHitRate
  congr 1
  ring

theorem reference_le_double_gaussian {d : ℕ} (hd : 0 < d) (s : Set (Euc d)) :
    reference d s ≤ 2*stdGaussian (Euc d) s := by
  rw [reference_apply]
  have hhalf : ENNReal.ofReal (1/2 : ℝ) ≤ stdGaussian (Euc d) (publicBall d) := by
    calc
      ENNReal.ofReal (1/2 : ℝ) ≤ ENNReal.ofReal ((stdGaussian (Euc d)).real (publicBall d)) :=
        ENNReal.ofReal_le_ofReal (half_le_gaussian_publicBall hd)
      _ = stdGaussian (Euc d) (publicBall d) := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have he : ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [he] at hhalf
  have hInv : (stdGaussian (Euc d) (publicBall d))⁻¹ ≤ (2 : ℝ≥0∞) := by
    have hh := ENNReal.inv_le_inv.2 hhalf
    rwa [inv_inv] at hh
  calc (stdGaussian (Euc d) (publicBall d))⁻¹*stdGaussian (Euc d) (publicBall d∩s)
      ≤ 2*stdGaussian (Euc d) (publicBall d∩s) :=
        by gcongr
    _ ≤ 2*stdGaussian (Euc d) s :=
        by gcongr; exact Set.inter_subset_right

theorem reference_false_hit {d : ℕ} (hd : 0 < d) (x : Euc d) :
    (reference d).real {y : Euc d | ‖(1/2:ℝ) • x-y‖^2 ≤ 3*(d:ℝ)/4}
        ≤ 2*Real.exp (-falseHitRate*d) := by
  let s := {y : Euc d | ‖(1/2:ℝ) • x-y‖^2 ≤ 3*(d:ℝ)/4}
  have hf : 2*stdGaussian (Euc d) s ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have h := ENNReal.toReal_mono hf (reference_le_double_gaussian hd s)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gaussian_false_hit x) (by norm_num))

end
end DiffusionLower.Cloud.Revised
