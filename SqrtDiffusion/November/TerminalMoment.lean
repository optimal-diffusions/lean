import SqrtDiffusion.November.OccupationTail
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Real

namespace SqrtDiffusion.November

/-- A scalar weighted Young inequality closes the covariance energy estimate.
The test coefficient is chosen from the existing schedule, without changing
the clipping rate or the sampler. -/
theorem absorb_weighted_covariance {g I W rate D C : ℝ}
    (hg : 0 ≤ g) (hI : 0 ≤ I) (hrate : 0 < rate) (hD : 0 < D) (hC : 1 ≤ C)
    (hyoung : ∀ b : ℝ, 0 < b → g - 1 ≤ b*W + rate^2/(4*b)*I)
    (hen : W ≤ C*D*(g+(1+rate^2*D)*I)) :
    g ≤ 2 + (1+C)*(rate*sqrt D+rate^2*D)*I := by
  let x := rate*sqrt D
  have hx : 0 < x := mul_pos hrate (sqrt_pos_of_pos hD)
  have hx2 : x^2 = rate^2*D := by simp [x,mul_pow,sq_sqrt hD.le]
  have hCp : 0 < C := by linarith
  let b := x/(2*C*D*(1+x))
  have hb : 0 < b := by dsimp [b]; positivity
  have eq1 : b*C*D = x/(2*(1+x)) := by dsimp [b]; field_simp
  have small : b*C*D ≤ 1/2 := by rw [eq1]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have eq2 : rate^2/(4*b) = C*(x+x^2)/2 := by
    dsimp [b]
    field_simp
    nlinarith only [hx2]
  have small2 : b*C*D*(1+x^2) ≤ (x+x^2)/2 := by
    rw [eq1,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg x]
  have H := (hyoung b hb).trans (add_le_add (mul_le_mul_of_nonneg_left hen hb.le) (le_refl (rate^2/(4*b)*I)))
  rw [eq2,←hx2] at H
  change g ≤ 2 + (1+C)*(x+rate^2*D)*I
  rw [←hx2]
  nlinarith only [H,mul_le_mul_of_nonneg_right small hg,mul_le_mul_of_nonneg_right small2 hI]

/-- Integral Grönwall on a shifted deterministic interval [0,T]. A continuous
moment function on this interval may be extended constantly outside it. -/
theorem clipped_moment_gronwall (G : ℝ → ℝ) {k T : ℝ}
    (hG : Continuous G) (hT : 0 ≤ T) (hk : 0 ≤ k)
    (hg : ∀ t ∈ Icc 0 T, 0 ≤ G t)
    (hle : ∀ t ∈ Icc 0 T, G t ≤ 2 + k*(∫ u in 0..t, G u)) :
    G T ≤ 2*exp (k*T) := by
  let H := fun t : ℝ ↦ 2 + k*(∫ u in 0..t, G u)
  have deriv t : HasDerivAt H (k * G t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := t)
      (hG.intervalIntegrable _ _) hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
    exact (h.const_mul k).const_add 2
  have bound (x : ℝ) (hx : x ∈ Icc 0 T) : 0 ≤ H x := (hg x hx).trans (hle x hx)
  have e := norm_le_gronwallBound_of_norm_deriv_right_le (f := H) (f' := fun t ↦ k * G t)
    (δ := 2) (K := k) (ε := 0) (a := 0) (b := T)
    (fun x _ ↦ (deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (deriv x).hasDerivWithinAt) (by simp [H])
    (fun x hx ↦ by
      have hi : x ∈ Icc 0 T := ⟨hx.1,hx.2.le⟩
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hk (hg x hi)),Real.norm_eq_abs,
        abs_of_nonneg (bound x hi),add_zero]
      exact mul_le_mul_of_nonneg_left (hle x hi) hk) T ⟨hT,le_rfl⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (bound T ⟨hT,le_rfl⟩),gronwallBound_ε0,sub_zero] at e
  exact (hle T ⟨hT,le_rfl⟩).trans e

/-- The exact appendix rate and its small absolute constant give the
exponent q/2. No change to the powers of T, q, or D is made. -/
theorem occupation_rate_margin {T q D c C : ℝ} (hT : 0 < T) (hq : 0 < q)
    (hD : 0 < D) (hc : 0 < c) (hC : 1 ≤ C) (hsmall : 2*(1+C)*(c+c^2) ≤ 1) :
    let rate := c*q/(sqrt (T*(q+T)*D)+q^2)
    (1+C)*(rate*sqrt D+rate^2*D)*T ≤ q/2 := by
  let R := sqrt (T*(q+T)*D)
  let rate := c*q/(R+q^2)
  have hR : 0 < R := sqrt_pos_of_pos (by positivity)
  have hr2 : R^2 = T*(q+T)*D := sq_sqrt (by positivity)
  have hden : 0 < R+q^2 := by positivity
  have hp : 0 < rate := div_pos (by positivity) hden
  have lr : rate*R ≤ c*q := by
    have H : rate*(R+q^2) = c*q := by dsimp [rate]; field_simp
    linarith [mul_nonneg hp.le (sq_nonneg q)]
  have troot : T*sqrt D ≤ R := by
    have h : (T*sqrt D)^2 ≤ R^2 := by
      rw [mul_pow,sq_sqrt hD.le,hr2]; nlinarith [mul_nonneg (mul_nonneg hT.le hq.le) hD.le]
    nlinarith [sq_nonneg (T*sqrt D-R), mul_nonneg hT.le (sqrt_nonneg D)]
  have line : rate*sqrt D*T ≤ c*q := by
    calc _ = rate*(T*sqrt D) := by ring
         _ ≤ rate*R := mul_le_mul_of_nonneg_left troot hp.le
         _ ≤ _ := lr
  have qD : q*T*D ≤ R^2 := by rw [hr2]; nlinarith [mul_nonneg (sq_nonneg T) hD.le]
  have sl : (rate*R)^2 ≤ (c*q)^2 := by gcongr
  have quad : rate^2*D*T ≤ c^2*q := by
    apply le_of_mul_le_mul_right (a := q) _ hq
    nlinarith only [mul_le_mul_of_nonneg_left qD (sq_nonneg rate),sl]
  change (1+C)*(rate*sqrt D+rate^2*D)*T ≤ q/2
  have hC0 : 0 ≤ 1+C := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add line quad) hC0,
    mul_le_mul_of_nonneg_right hsmall hq.le]

end SqrtDiffusion.November
