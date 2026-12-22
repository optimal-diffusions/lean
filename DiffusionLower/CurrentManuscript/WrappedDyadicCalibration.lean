import DiffusionLower.CurrentManuscript.WrappedDyadicTotal
import DiffusionLower.Revision20261203.PreprocessingWrappedVisibilityScale

/-! Dimension-free logarithmic calibration of the current wrapped dyadic sum. -/

noncomputable section
open Real
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 1600000

theorem wrapped_dyadic_remainder_calibration {m : ℕ} (hm : 1≤m)
    {esc ζ A Q C a : ℝ} (he : 0<esc) (he1 : esc≤1) (hζ : 0<ζ) (hζ1 : ζ≤1)
    (hA : 0≤A) (hQ : 0≤Q) (hC : 0≤C) (hCQ : C≤Q*sqrt (m:ℝ))
    (ha : 0<a) (haA : a≤(1+A)^2) (hLm : currentScoreLog esc≤m) :
    let L := currentScoreLog esc
    let D := sqrt (m:ℝ)
    let ξ := ζ*esc
    let w := 8*(1+A)*sqrt ((m:ℝ)*L)
    (2*D/ξ+ξ/D+4*C^2/(D*ξ))*(8*exp (-w^2/(2*(m:ℝ)*a))+4*exp (-w/2))≤
      (12*(3+4*Q^2)/ζ)*sqrt (m:ℝ) := by
  intro L D ξ w
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  have hL : 1≤L := by dsimp [L,currentScoreLog]; linarith [log_nonpos he.le he1]
  have hL0 : 0≤L := by linarith
  have hD : 0<D := sqrt_pos.mpr hm0
  have hD1 : 1≤D := by dsimp [D]; simpa only [sqrt_one] using sqrt_le_sqrt hmR
  have hDsq : D^2=(m:ℝ) := sq_sqrt hm0.le
  have hξ : 0<ξ := mul_pos hζ he
  have hξ1 : ξ≤1 := by dsimp [ξ]; nlinarith [mul_le_mul hζ1 he1 he.le zero_le_one]
  have hS0 : 0≤sqrt ((m:ℝ)*L) := sqrt_nonneg _
  have hSsq : sqrt ((m:ℝ)*L)^2=(m:ℝ)*L := sq_sqrt (mul_nonneg hm0.le hL0)
  have hSL : L≤sqrt ((m:ℝ)*L) := by
    apply (sq_le_sq₀ hL0 hS0).mp
    rw [hSsq]
    nlinarith
  have hExpL : exp (-L)≤esc := by
    have hh : exp (-L)=esc/exp 1 := by
      dsimp [L,currentScoreLog]
      rw [neg_sub,exp_sub,exp_log he]
    rw [hh]
    exact div_le_self he.le (by linarith [add_one_le_exp (1:ℝ)])
  have hW : L≤w/2 := by dsimp [w]; nlinarith
  have hWG : L≤w^2/(2*(m:ℝ)*a) := by
    apply (le_div_iff₀ (by positivity : 0<2*(m:ℝ)*a)).mpr
    have hh := mul_le_mul_of_nonneg_right haA (mul_nonneg hm0.le hL0)
    dsimp [w]
    nlinarith [sq_nonneg (1+A)]
  have hEt : exp (-w^2/(2*(m:ℝ)*a))≤esc := by
    rw [neg_div]
    exact (exp_le_exp.mpr (neg_le_neg hWG)).trans hExpL
  have hEe : exp (-w/2)≤esc := by
    rw [neg_div]
    exact (exp_le_exp.mpr (neg_le_neg hW)).trans hExpL
  let B := 2*D/ξ+ξ/D+4*C^2/(D*ξ)
  have hB : 0≤B := by dsimp [B]; positivity
  have hCE : C^2≤Q^2*D^2 := by
    have hh := (sq_le_sq₀ hC (mul_nonneg hQ hD.le)).mpr hCQ
    simpa only [mul_pow] using hh
  have hBesc : B*esc≤((3+4*Q^2)/ζ)*D := by
    have h1 : (2*D/ξ)*esc=2*D/ζ := by dsimp [ξ]; field_simp
    have h2 : (ξ/D)*esc≤D/ζ := by
      apply (le_div_iff₀ hζ).mpr
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      apply (div_le_iff₀ hD).mpr
      dsimp [ξ]
      have hζsq : ζ^2≤1 := (sq_le_sq₀ hζ.le zero_le_one).mpr hζ1 |>.trans_eq (by norm_num)
      have hesq : esc^2≤1 := (sq_le_sq₀ he.le zero_le_one).mpr he1 |>.trans_eq (by norm_num)
      have hh := mul_le_mul hζsq hesq (sq_nonneg esc) zero_le_one
      nlinarith
    have h3 : (4*C^2/(D*ξ))*esc≤4*Q^2*D/ζ := by
      dsimp [ξ]
      apply (le_div_iff₀ hζ).mpr
      field_simp
      nlinarith
    dsimp [B]
    rw [add_mul,add_mul,h1]
    exact (add_le_add (add_le_add le_rfl h2) h3).trans_eq (by ring)
  calc
    _ ≤ B*(12*esc) := mul_le_mul_of_nonneg_left (by linarith) hB
    _ = 12*(B*esc) := by ring
    _ ≤ 12*(((3+4*Q^2)/ζ)*D) := mul_le_mul_of_nonneg_left hBesc (by norm_num)
    _ = _ := by dsimp [D]; ring

end DiffusionLower.CurrentManuscript
