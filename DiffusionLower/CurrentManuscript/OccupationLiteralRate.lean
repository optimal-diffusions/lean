import SqrtDiffusion.November.TerminalMoment

/-! The printed rate has q squared inside the square root. -/
noncomputable section
open Real
namespace DiffusionLower.CurrentManuscript

def occupationLiteralRate (T q D c : ℝ) := c*q/sqrt (T*(q+T)*D+q^2)

theorem occupation_literal_rate_margin {T q D c C : ℝ} (hT : 0<T) (hq : 0<q)
    (hD : 0<D) (hc : 0<c) (hC : 1≤C) (hSmall : 2*(1+C)*(c+c^2)≤1) :
    (1+C)*(occupationLiteralRate T q D c*sqrt D+(occupationLiteralRate T q D c)^2*D)*T≤q/2 := by
  let R := sqrt (T*(q+T)*D+q^2)
  let rate := occupationLiteralRate T q D c
  have hR : 0<R := sqrt_pos.2 (by positivity)
  have hR2 : R^2=T*(q+T)*D+q^2 := sq_sqrt (by positivity)
  have hr : 0<rate := div_pos (mul_pos hc hq) hR
  have hRate : rate*R=c*q := by dsimp [rate,occupationLiteralRate,R]; field_simp
  have hRoot : T*sqrt D≤R := by
    have hh : (T*sqrt D)^2≤R^2 := by
      rw [mul_pow,sq_sqrt hD.le,hR2]
      nlinarith only [mul_nonneg (mul_nonneg hT.le hq.le) hD.le,sq_nonneg q]
    nlinarith only [hh,sq_nonneg (T*sqrt D-R),mul_nonneg hT.le (sqrt_nonneg D),hR.le]
  have hLinear : rate*sqrt D*T≤c*q := by
    have hh := mul_le_mul_of_nonneg_left hRoot hr.le
    nlinarith only [hh,hRate]
  have hQD : q*T*D≤R^2 := by
    rw [hR2]
    nlinarith only [mul_nonneg (sq_nonneg T) hD.le,sq_nonneg q]
  have hQuad : rate^2*D*T≤c^2*q := by
    apply le_of_mul_le_mul_right (a:=q) _ hq
    have hh := mul_le_mul_of_nonneg_left hQD (sq_nonneg rate)
    have he := congrArg (fun x : ℝ => x^2) hRate
    nlinarith only [hh,he]
  change (1+C)*(rate*sqrt D+rate^2*D)*T≤q/2
  have hC0 : 0≤1+C := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hLinear hQuad) hC0,
    mul_le_mul_of_nonneg_right hSmall hq.le]

theorem occupation_literal_rate_schedule {T q D c : ℝ} (hT : 0<T) (hq : 0<q)
    (hD : 1≤D) (hc : 0<c) (hc1 : c≤1) (hBalance : q^3≤T*D) :
    0<occupationLiteralRate T q D c ∧
      occupationLiteralRate T q D c*q≤1 ∧ occupationLiteralRate T q D c*T≤q := by
  let R := sqrt (T*(q+T)*D+q^2)
  let rate := occupationLiteralRate T q D c
  have hD0 : 0<D := by linarith
  have hR : 0<R := sqrt_pos.2 (by positivity)
  have hR2 : R^2=T*(q+T)*D+q^2 := sq_sqrt (by positivity)
  have hr : 0<rate := div_pos (mul_pos hc hq) hR
  have hRate : rate*R=c*q := by dsimp [rate,occupationLiteralRate,R]; field_simp
  have hQRoot : q^2≤R := by
    have hh := mul_le_mul_of_nonneg_left hBalance hq.le
    have hDiff : q^4≤R^2 := by
      rw [hR2]
      nlinarith only [hh,mul_nonneg (sq_nonneg T) hD0.le,sq_nonneg q]
    nlinarith only [hDiff,sq_nonneg (q^2-R),sq_nonneg q,hR.le]
  have hTRoot : T≤R := by
    have hh := mul_le_mul_of_nonneg_left hD (sq_nonneg T)
    have hh' : T^2≤R^2 := by
      rw [hR2]
      nlinarith only [hh,mul_nonneg (mul_nonneg hT.le hq.le) hD0.le,sq_nonneg q]
    nlinarith only [hh',sq_nonneg (T-R),hT.le,hR.le]
  refine ⟨hr,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hQRoot hr.le
    have hSmall : rate*q≤c := by
      apply le_of_mul_le_mul_right (a:=q) _ hq
      nlinarith only [hh,hRate]
    exact hSmall.trans hc1
  · have hh := mul_le_mul_of_nonneg_left hTRoot hr.le
    have hh' := mul_le_mul_of_nonneg_right hc1 hq.le
    nlinarith only [hh,hRate,hh']

end DiffusionLower.CurrentManuscript
