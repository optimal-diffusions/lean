import SqrtDiffusion.Algorithm.DigestionFixedSelectorSourceMargins

/-! Uniform algebraic calibration of the genuine absolute selector precision.
Both directions of the Table 1 site length range are used. The order and
confidence multiples are fixed independently of the dimension and eta. -/
noncomputable section
open Real
namespace SqrtDiffusion.Algorithm.Digestion

theorem fixedBankToleranceMargins {σ ell D H k L Ck CL : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hel : 1 ≤ ell) (hD : 1 ≤ D) (hH : 0 < H)
    (hL0 : 0 ≤ L)
    (hmin : σ/(2*D) ≤ H) (hmax : H ≤ σ/Real.sqrt D)
    (hk : k ≤ Ck*ell) (hL : L ≤ CL*ell) :
    let a := selectorPrecision σ ell D
    let tol := σ/(8*H)
    let r := Real.sqrt a*(tol/3)
    a ≤ 1 ∧ 1/8 ≤ tol ∧ r^2 ≤ D ∧ a*k*D ≤ Ck*σ ∧
      a*r^2*L ≤ CL*σ^2/(144*ell) := by
  intro a tol r
  have he : 0 < ell := zero_lt_one.trans_le hel
  have hd : 0 < D := zero_lt_one.trans_le hD
  have ha : 0 ≤ a := by unfold a selectorPrecision; positivity
  have hTol : 0 ≤ tol := by positivity
  have h1 : 1 ≤ ell*D := one_le_mul_of_one_le_of_one_le hel hD
  have ha1 : a ≤ 1 := by
    change σ/(ell*D) ≤ 1
    exact (div_le_one (mul_pos he hd)).2 (hσ1.trans h1)
  have H1 : H ≤ σ := hmax.trans (div_le_self hσ.le (Real.one_le_sqrt.2 hD))
  have hTolLow : 1/8 ≤ tol := by
    apply (le_div_iff₀ (show 0<8*H by positivity)).2
    linarith only [H1]
  have hTolUp : tol ≤ D/4 := by
    apply (div_le_iff₀ (show 0<8*H by positivity)).2
    nlinarith only [(div_le_iff₀ (show 0<2*D by positivity)).1 hmin]
  have hr : r^2 ≤ σ*D/(144*ell) := by
    have hp := pow_le_pow_left₀
      (show 0 ≤ tol/3 by positivity) (div_le_div_of_nonneg_right hTolUp (by norm_num)) 2
    calc
      r^2 = a*(tol/3)^2 := by
        dsimp only [r]
        rw [mul_pow,Real.sq_sqrt ha]
      _ ≤ a*((D/4)/3)^2 := mul_le_mul_of_nonneg_left hp ha
      _ = _ := by
        dsimp only [a,selectorPrecision]
        field_simp
        ring
  have hrD : r^2 ≤ D := hr.trans (by
    apply (div_le_iff₀ (show 0<144*ell by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right hσ1 hd.le,mul_le_mul_of_nonneg_right hel hd.le,hd.le])
  have haK : a*k*D ≤ Ck*σ := by
    calc
      _ ≤ a*(Ck*ell)*D := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hd.le
      _ = _ := by dsimp only [a,selectorPrecision]; field_simp
  have haL : a*r^2*L ≤ CL*σ^2/(144*ell) := by
    calc
      _ ≤ a*(σ*D/(144*ell))*(CL*ell) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr ha) hL hL0 (by positivity)
      _ = _ := by dsimp only [a,selectorPrecision]; field_simp
  exact ⟨ha1,hTolLow,hrD,haK,haL⟩

end SqrtDiffusion.Algorithm.Digestion
