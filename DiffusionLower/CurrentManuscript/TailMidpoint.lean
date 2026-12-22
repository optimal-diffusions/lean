import DiffusionLower.CurrentManuscript.TailDensityBounds
import DiffusionLower.Revision20261203.CompactGaussianCovariance

/-! Midpoint contraction for the literal continuous tail mixture. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace DiffusionLower.CurrentManuscript

def tailGaussianLikelihood (t x u : ℝ) : ℝ := Real.exp (-(x-u)^2/(2*t))

theorem tailGaussianLikelihood_midpoint {a R t x u : ℝ}
    (haR : a ≤ R) (ht : 0 < t) (hu : u ∈ Icc a R) :
    let z := Revision20261203.compactCutCenter a R x
    Real.exp ((u-z)^2/(4*t))*tailGaussianLikelihood t x u ≤
      Real.exp (-(u-z)^2/(8*t))*tailGaussianLikelihood t x ((u+z)/2) := by
  dsimp only
  let z := Revision20261203.compactCutCenter a R x
  have hc : 0 ≤ (z-x)*(u-z) := Revision20261203.compactCutCenter_cross_nonneg haR hu
  unfold tailGaussianLikelihood
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hleft : (u-z)^2/(4*t) + (-(x-u)^2/(2*t)) =
      (2*(u-z)^2-4*(x-u)^2)/(8*t) := by field_simp; ring
  have hright : -(u-z)^2/(8*t) + (-(x-(u+z)/2)^2/(2*t)) =
      (-(u-z)^2-4*(x-(u+z)/2)^2)/(8*t) := by field_simp; ring
  rw [hleft, hright]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [hc]

theorem tail_midpoint_exponent {ell t r : ℝ} (hell : 0 < ell) (ht : 0 < t) :
    r/(2*ell)-r^2/(8*t) ≤ t/(2*ell^2) := by
  have he : r/(2*ell)-r^2/(8*t) = (4*t*ell*r-ell^2*r^2)/(8*t*ell^2) := by
    field_simp
    ring
  rw [he]
  apply (div_le_iff₀ (show 0 < 8*t*ell^2 by positivity)).mpr
  have he' : t/(2*ell^2)*(8*t*ell^2) = 4*t^2 := by field_simp; ring
  rw [he']
  nlinarith [sq_nonneg (ell*r-2*t)]

theorem midpoint_posterior_exp_moment {a R ell t x B : ℝ}
    (haR : a ≤ R) (hell : 0 < ell) (ht : 0 < t) (p : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a R)) (hp0 : ∀ u ∈ Icc a R, 0 ≤ p u)
    (hSlope : ∀ u ∈ Icc a R, ∀ z ∈ Icc a R,
      p u ≤ Real.exp (|u-z|/(2*ell))*p ((u+z)/2))
    (hUniform : ∀ u ∈ Icc a R, ∀ v ∈ Icc a R, p u ≤ Real.exp B*p v) :
    let z := Revision20261203.compactCutCenter a R x
    (∫ u in a..R, Real.exp ((u-z)^2/(4*t))*tailGaussianLikelihood t x u*p u) ≤
      2*Real.exp (min (t/(2*ell^2)) B) * (∫ u in a..R, tailGaussianLikelihood t x u*p u) := by
  dsimp only
  let z := Revision20261203.compactCutCenter a R x
  let f := fun u => tailGaussianLikelihood t x u*p u
  let K := Real.exp (min (t/(2*ell^2)) B)
  have hz : z ∈ Icc a R := Revision20261203.compactCutCenter_mem haR
  have hf : ContinuousOn f (Icc a R) := by
    apply ContinuousOn.mul _ hp
    unfold tailGaussianLikelihood
    fun_prop
  have hfI : IntervalIntegrable f volume a R := ContinuousOn.intervalIntegrable_of_Icc haR hf
  have hmid : ContinuousOn (fun u => f ((1/2)*u+z/2)) (Icc a R) :=
    hf.comp (by fun_prop) (fun u hu => ⟨by linarith [hu.1, hz.1], by linarith [hu.2, hz.2]⟩)
  have hmidI := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) haR hmid
  have hEI : IntervalIntegrable (fun u => Real.exp ((u-z)^2/(4*t))*f u) volume a R :=
    ContinuousOn.intervalIntegrable_of_Icc haR ((by fun_prop : ContinuousOn
      (fun u : ℝ => Real.exp ((u-z)^2/(4*t))) (Icc a R)).mul hf)
  have hpoint (u : ℝ) (hu : u ∈ Icc a R) :
      Real.exp ((u-z)^2/(4*t))*f u ≤ K*f ((1/2)*u+z/2) := by
    let v := (u+z)/2
    have hv : v ∈ Icc a R := ⟨by dsimp only [v]; linarith [hu.1, hz.1], by dsimp only [v]; linarith [hu.2, hz.2]⟩
    have hker := tailGaussianLikelihood_midpoint (x := x) haR ht hu
    have hposL : 0 ≤ tailGaussianLikelihood t x v := (Real.exp_pos _).le
    have hposP := hp0 v hv
    have hsq : |u-z|^2 = (u-z)^2 := sq_abs _
    have hslope := mul_le_mul hker (hSlope u hu z hz) (hp0 u hu)
      (mul_nonneg (Real.exp_pos _).le hposL)
    have huniform := mul_le_mul hker (hUniform u hu v hv) (hp0 u hu)
      (mul_nonneg (Real.exp_pos _).le hposL)
    have hs : Real.exp ((u-z)^2/(4*t))*f u ≤
        Real.exp (t/(2*ell^2))*f v := by
      have heq : (Real.exp (-(u-z)^2/(8*t))*tailGaussianLikelihood t x v) *
          (Real.exp (|u-z|/(2*ell))*p v) =
          Real.exp (|u-z|/(2*ell)-(u-z)^2/(8*t))*f v := by
        rw [Real.exp_sub]
        simp only [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
        dsimp only [f]
        ring
      apply (show Real.exp ((u-z)^2/(4*t))*f u ≤
        (Real.exp (-(u-z)^2/(8*t))*tailGaussianLikelihood t x v) *
          (Real.exp (|u-z|/(2*ell))*p v) from by simpa only [f, z, v, mul_assoc] using hslope).trans
      rw [heq]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hposL hposP)
      apply Real.exp_le_exp.mpr
      simpa only [hsq] using tail_midpoint_exponent (r := |u-z|) hell ht
    have hb : Real.exp ((u-z)^2/(4*t))*f u ≤ Real.exp B*f v := by
      have heq : (Real.exp (-(u-z)^2/(8*t))*tailGaussianLikelihood t x v) *
          (Real.exp B*p v) = Real.exp (B-(u-z)^2/(8*t))*f v := by
        rw [Real.exp_sub]
        simp only [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
        dsimp only [f]
        ring
      apply (show Real.exp ((u-z)^2/(4*t))*f u ≤
        (Real.exp (-(u-z)^2/(8*t))*tailGaussianLikelihood t x v) *
          (Real.exp B*p v) from by simpa only [f, z, v, mul_assoc] using huniform).trans
      rw [heq]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hposL hposP)
      apply Real.exp_le_exp.mpr
      have hh : 0 ≤ (u-z)^2/(8*t) := by positivity
      linarith
    have harg : (1/2)*u+z/2 = v := by dsimp only [v]; ring
    rw [harg]
    dsimp only [K]
    by_cases hle : t/(2*ell^2) ≤ B
    · simpa only [min_eq_left hle] using hs
    · simpa only [min_eq_right (le_of_not_ge hle)] using hb
  have hraw := intervalIntegral.integral_mono_on haR hEI (hmidI.const_mul K) hpoint
  have hInner : (∫ u in (1/2)*a+z/2..(1/2)*R+z/2, f u) ≤ ∫ u in a..R, f u := by
    apply intervalIntegral.integral_mono_interval (by linarith [hz.1]) (by linarith) (by linarith [hz.2]) _ hfI
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (Real.exp_pos _).le (hp0 u ⟨hu.1.le, hu.2⟩)
  simp only [mul_assoc]
  change (∫ u in a..R, Real.exp ((u-z)^2/(4*t))*f u) ≤ _
  calc
    _ ≤ ∫ u in a..R, K*f ((1/2)*u+z/2) := hraw
    _ = (2*K)*(∫ u in (1/2)*a+z/2..(1/2)*R+z/2, f u) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_add f (show (1:ℝ)/2 ≠ 0 by norm_num)]
      simp only [smul_eq_mul]
      ring
    _ ≤ (2*K)*(∫ u in a..R, f u) := mul_le_mul_of_nonneg_left hInner (by dsimp only [K]; positivity)
    _ = _ := by dsimp only [K, f]; ring

theorem midpoint_posterior_second_moment {a R ell t x B : ℝ}
    (haR : a ≤ R) (hell : 0 < ell) (ht : 0 < t) (p : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a R)) (hp0 : ∀ u ∈ Icc a R, 0 ≤ p u)
    (hSlope : ∀ u ∈ Icc a R, ∀ z ∈ Icc a R,
      p u ≤ Real.exp (|u-z|/(2*ell))*p ((u+z)/2))
    (hUniform : ∀ u ∈ Icc a R, ∀ v ∈ Icc a R, p u ≤ Real.exp B*p v) :
    let z := Revision20261203.compactCutCenter a R x
    (∫ u in a..R, (u-z)^2*tailGaussianLikelihood t x u*p u) ≤
      4*t*(Real.log 2+min (t/(2*ell^2)) B) *
        (∫ u in a..R, tailGaussianLikelihood t x u*p u) := by
  dsimp only
  let z := Revision20261203.compactCutCenter a R x
  let f := fun u => tailGaussianLikelihood t x u*p u
  let Q := 2*Real.exp (min (t/(2*ell^2)) B)
  let C₀ := 4*t*(Real.log Q-1)
  let Z := ∫ u in a..R, f u
  let M := ∫ u in a..R, Real.exp ((u-z)^2/(4*t))*f u
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hf : ContinuousOn f (Icc a R) := by
    apply ContinuousOn.mul _ hp
    unfold tailGaussianLikelihood
    fun_prop
  have hfI : IntervalIntegrable f volume a R := ContinuousOn.intervalIntegrable_of_Icc haR hf
  have hMI : IntervalIntegrable (fun u => Real.exp ((u-z)^2/(4*t))*f u) volume a R :=
    ContinuousOn.intervalIntegrable_of_Icc haR ((by fun_prop : ContinuousOn
      (fun u : ℝ => Real.exp ((u-z)^2/(4*t))) (Icc a R)).mul hf)
  have hSI : IntervalIntegrable (fun u => (u-z)^2*f u) volume a R :=
    ContinuousOn.intervalIntegrable_of_Icc haR ((by fun_prop : ContinuousOn
      (fun u : ℝ => (u-z)^2) (Icc a R)).mul hf)
  have hpoint (u : ℝ) : (u-z)^2 ≤ C₀+(4*t/Q)*Real.exp ((u-z)^2/(4*t)) := by
    have hh := Real.add_one_le_exp ((u-z)^2/(4*t)-Real.log Q)
    rw [Real.exp_sub, Real.exp_log hQ] at hh
    calc
      _ = 4*t*(((u-z)^2/(4*t)-Real.log Q)+1)+C₀ := by
        dsimp only [C₀]
        field_simp
        ring
      _ ≤ 4*t*(Real.exp ((u-z)^2/(4*t))/Q)+C₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*t by positivity)) le_rfl
      _ = _ := by ring
  have hMon : (∫ u in a..R, (u-z)^2*f u) ≤ C₀*Z+(4*t/Q)*M := by
    dsimp only [Z, M]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hfI.const_mul C₀) (hMI.const_mul (4*t/Q))]
    apply intervalIntegral.integral_mono_on haR hSI
      ((hfI.const_mul C₀).add (hMI.const_mul (4*t/Q)))
    intro u hu
    have hfu : 0 ≤ f u := mul_nonneg (Real.exp_pos _).le (hp0 u hu)
    convert mul_le_mul_of_nonneg_right (hpoint u) hfu using 1
    ring
  have hM : M ≤ Q*Z := by
    have hh := midpoint_posterior_exp_moment (x := x) haR hell ht p hp hp0 hSlope hUniform
    simpa only [M, Q, Z, f, z, mul_assoc] using hh
  have hlogQ : Real.log Q = Real.log 2+min (t/(2*ell^2)) B := by
    dsimp only [Q]
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
  simp only [mul_assoc]
  change (∫ u in a..R, (u-z)^2*f u) ≤ _
  calc
    _ ≤ C₀*Z+(4*t/Q)*M := hMon
    _ ≤ C₀*Z+(4*t/Q)*(Q*Z) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hM (by positivity))
    _ = 4*t*Real.log Q*Z := by
      dsimp only [C₀]
      field_simp
      ring
    _ = _ := by rw [hlogQ]; dsimp only [Z, f]; ring

end DiffusionLower.CurrentManuscript
