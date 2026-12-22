import DiffusionLower.Revision20261203.PreprocessingGaussianSemigroup
import DiffusionLower.Revision20261203.PreprocessingFreshTest
import SqrtDiffusion.Probability.Hellinger

/-! Exact Hellinger comparison of physical equal-variance Gaussian
shifts, used to turn a uniform wrapped-density envelope into a
dimension-free spatial Lipschitz bound after a positive heat gap. -/

open MeasureTheory InnerProductSpace SqrtDiffusion SqrtDiffusion.Probability Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2300000

variable {m : ℕ}

def physicalShiftGaussian (s : ℝ) (x : Euc m) : Measure (Euc m) :=
  volume.withDensity (fun z => ENNReal.ofReal (gaussianKernel m s (z-x)))

theorem physicalShiftGaussian_probability {s : ℝ} (hs : 0<s) (x : Euc m) :
    IsProbabilityMeasure (physicalShiftGaussian s x) := by
  constructor
  rw [physicalShiftGaussian,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lintegral_gaussian_kernel_eq_one hs x

theorem gaussianKernel_sqrt_midpoint {s : ℝ} (hs : 0<s) (x y z : Euc m) :
    sqrt (gaussianKernel m s (z-x))*sqrt (gaussianKernel m s (z-y)) =
      exp (-‖x-y‖^2/(8*s))*gaussianKernel m s (z-(1/2:ℝ) • (x+y)) := by
  let c := (1/2:ℝ) • (x+y)
  have hPos : 0≤exp (-‖x-y‖^2/(8*s))*gaussianKernel m s (z-c) :=
    mul_nonneg (exp_nonneg _) (gaussianKernel_pos hs _).le
  apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hPos).1
  rw [mul_pow,sq_sqrt (gaussianKernel_pos hs _).le,sq_sqrt (gaussianKernel_pos hs _).le]
  have hSquare : ‖z-x‖^2+‖z-y‖^2=2*‖z-c‖^2+‖x-y‖^2/2 := by
    unfold c
    simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),real_inner_smul_right,inner_add_right]
    rw [mul_pow,norm_add_sq_real]
    ring
  have hExp : -‖z-x‖^2/(2*s)+ -‖z-y‖^2/(2*s) =
      2*(-‖x-y‖^2/(8*s)+ -‖z-c‖^2/(2*s)) := by
    calc
      _ = -(‖z-x‖^2+‖z-y‖^2)/(2*s) := by ring
      _ = _ := by rw [hSquare]; ring
  change gaussianKernel m s (z-x)*gaussianKernel m s (z-y)=
    (exp (-‖x-y‖^2/(8*s))*gaussianKernel m s (z-c))^2
  unfold gaussianKernel
  rw [mul_mul_mul_comm,← exp_add,hExp]
  rw [show 2*(-‖x-y‖^2/(8*s)+ -‖z-c‖^2/(2*s))=
    (-‖x-y‖^2/(8*s)+ -‖z-c‖^2/(2*s))+(-‖x-y‖^2/(8*s)+ -‖z-c‖^2/(2*s)) by ring]
  simp only [exp_add]
  ring

theorem squaredHellinger_physicalShiftGaussian {s : ℝ} (hs : 0<s) (x y : Euc m) :
    let P := physicalShiftGaussian s x
    let Q := physicalShiftGaussian s y
    let _ : IsProbabilityMeasure P := physicalShiftGaussian_probability hs x
    let _ : IsProbabilityMeasure Q := physicalShiftGaussian_probability hs y
    squaredHellinger P Q=2-2*exp (-‖x-y‖^2/(8*s)) := by
  intro P Q hP hQ
  let f := fun z => gaussianKernel m s (z-x)
  let g := fun z => gaussianKernel m s (z-y)
  let k := fun z => gaussianKernel m s (z-(1/2:ℝ) • (x+y))
  have hf : Measurable f := by unfold f gaussianKernel; fun_prop
  have hg : Measurable g := by unfold g gaussianKernel; fun_prop
  have hρP : P ≪ volume := withDensity_absolutelyContinuous _ _
  have hρQ : Q ≪ volume := withDensity_absolutelyContinuous _ _
  have hfN (z : Euc m) : 0≤f z := (gaussianKernel_pos hs _).le
  have hgN (z : Euc m) : 0≤g z := (gaussianKernel_pos hs _).le
  have hfR : (fun z => (P.rnDeriv volume z).toReal) =ᵐ[volume] f := by
    have H := Measure.rnDeriv_withDensity (volume : Measure (Euc m)) hf.ennreal_ofReal
    filter_upwards [H] with z hz
    change (((volume : Measure (Euc m)).withDensity (fun z => ENNReal.ofReal (f z))).rnDeriv volume z)=ENNReal.ofReal (f z) at hz
    rw [show P.rnDeriv volume z=ENNReal.ofReal (f z) from hz,ENNReal.toReal_ofReal (hfN z)]
  have hgR : (fun z => (Q.rnDeriv volume z).toReal) =ᵐ[volume] g := by
    have H := Measure.rnDeriv_withDensity (volume : Measure (Euc m)) hg.ennreal_ofReal
    filter_upwards [H] with z hz
    change (((volume : Measure (Euc m)).withDensity (fun z => ENNReal.ofReal (g z))).rnDeriv volume z)=ENNReal.ofReal (g z) at hz
    rw [show Q.rnDeriv volume z=ENNReal.ofReal (g z) from hz,ENNReal.toReal_ofReal (hgN z)]
  rw [squaredHellinger_eq_integral P Q volume hρP hρQ]
  have hEq : (fun z => (sqrtDensity P volume z-sqrtDensity Q volume z)^2) =ᵐ[volume]
      fun z => f z+g z-2*(exp (-‖x-y‖^2/(8*s))*k z) := by
    filter_upwards [hfR,hgR] with z hF hG
    unfold sqrtDensity
    rw [hF,hG]
    have hI : sqrt (f z)*sqrt (g z)=exp (-‖x-y‖^2/(8*s))*k z :=
      gaussianKernel_sqrt_midpoint hs x y z
    nlinarith only [sq_sqrt (hfN z),sq_sqrt (hgN z),hI]
  rw [integral_congr_ae hEq]
  have hF : Integrable f := Ambiguity.Revised.gaussianKernel_integrable hs x
  have hG : Integrable g := Ambiguity.Revised.gaussianKernel_integrable hs y
  have hK : Integrable k := Ambiguity.Revised.gaussianKernel_integrable hs _
  let E := exp (-‖x-y‖^2/(8*s))
  let A := fun z => f z+g z
  let D := fun z => E*k z
  have hA : Integrable A := hF.add hG
  have hD : Integrable D := hK.const_mul E
  change (∫ z, A z-2*D z)=_
  rw [integral_sub hA (hD.const_mul 2),integral_const_mul]
  unfold A D
  rw [integral_add hF hG,integral_const_mul]
  unfold f g k
  simp only [Ambiguity.Revised.gaussianKernel_integral hs,mul_one]
  ring

/-- Exact scalar Hellinger integral, stated directly for the shifted kernel densities. -/
theorem integral_gaussianKernel_sqrt_shift_sq {s : ℝ} (hs : 0 < s) (x y : Euc m) :
    (∫ z, (sqrt (gaussianKernel m s (z-x)) - sqrt (gaussianKernel m s (z-y)))^2) =
      2 - 2 * exp (-‖x-y‖^2/(8*s)) := by
  let f := fun z => gaussianKernel m s (z-x)
  let g := fun z => gaussianKernel m s (z-y)
  let k := fun z => gaussianKernel m s (z-(1/2:ℝ) • (x+y))
  let e := exp (-‖x-y‖^2/(8*s))
  have hf : Integrable f := Ambiguity.Revised.gaussianKernel_integrable hs x
  have hg : Integrable g := Ambiguity.Revised.gaussianKernel_integrable hs y
  have hk : Integrable k := Ambiguity.Revised.gaussianKernel_integrable hs _
  have hEq (z : Euc m) : (sqrt (f z)-sqrt (g z))^2 = (f z+g z)-2*(e*k z) := by
    have hprod : sqrt (f z)*sqrt (g z) = e*k z := gaussianKernel_sqrt_midpoint hs x y z
    nlinarith only [sq_sqrt (gaussianKernel_pos hs (z-x)).le,
      sq_sqrt (gaussianKernel_pos hs (z-y)).le, hprod]
  change (∫ z, (sqrt (f z)-sqrt (g z))^2) = 2-2*e
  simp_rw [hEq]
  change (∫ z, (f+g) z - 2*(e*k z)) = _
  rw [integral_sub (hf.add hg) ((hk.const_mul e).const_mul 2), integral_const_mul,
    integral_const_mul]
  simp only [Pi.add_apply, integral_add hf hg]
  unfold f g k
  simp only [Ambiguity.Revised.gaussianKernel_integral hs, mul_one]
  ring

/-- Shift sensitivity in real \(L^1\), with no ambient-dimension factor. -/
theorem integral_abs_gaussianKernel_shift_sub_le {s : ℝ} (hs : 0 < s) (x y : Euc m) :
    (∫ z, |gaussianKernel m s (z-x) - gaussianKernel m s (z-y)|) ≤ ‖x-y‖ / sqrt s := by
  let f := fun z => gaussianKernel m s (z-x)
  let g := fun z => gaussianKernel m s (z-y)
  let q := ‖x-y‖ / sqrt s
  by_cases hxy : x = y
  · subst y
    simp
  have hsrt : 0 < sqrt s := sqrt_pos.2 hs
  have hq : 0 < q := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hsrt
  let a := q/4
  have ha : 0 < a := by unfold a; positivity
  let F : Euc m → ℝ := fun z => (sqrt (f z) - sqrt (g z))^2
  have hf : Integrable f := Ambiguity.Revised.gaussianKernel_integrable hs x
  have hg : Integrable g := Ambiguity.Revised.gaussianKernel_integrable hs y
  have hF : Integrable F := by
    have H := (hf.add hg).const_mul 2
    apply H.mono' (by unfold F f g gaussianKernel; fun_prop)
    filter_upwards [] with z
    have h1 := sq_sqrt (gaussianKernel_pos hs (z-x)).le
    have h2 := sq_sqrt (gaussianKernel_pos hs (z-y)).le
    rw [show ‖F z‖ = F z from Real.norm_of_nonneg (sq_nonneg _)]
    change (sqrt (f z)-sqrt (g z))^2 ≤ 2*(f z+g z)
    nlinarith only [h1,h2,sq_nonneg (sqrt (f z)+sqrt (g z))]
  have hPoint (z : Euc m) : |f z-g z| ≤ (2*a)⁻¹*F z+a*(f z+g z) := by
    let u := sqrt (f z)
    let v := sqrt (g z)
    have hu : 0 ≤ u := sqrt_nonneg _
    have hv : 0 ≤ v := sqrt_nonneg _
    have hfu : u^2 = f z := sq_sqrt (gaussianKernel_pos hs (z-x)).le
    have hgv : v^2 = g z := sq_sqrt (gaussianKernel_pos hs (z-y)).le
    have hc : |f z-g z| = |u-v| *(u+v) := by
      rw [← hfu, ← hgv, show u^2-v^2 = (u-v)*(u+v) by ring,
        abs_mul, abs_of_nonneg (add_nonneg hu hv)]
    have hSq : |u-v| ^2 = (u-v)^2 := sq_abs _
    have hYoung : (2*a)* (|u-v| *(u+v)) ≤ F z+ (2*a)*(a*(f z+g z)) := by
      change (2*a)*(|u-v| *(u+v)) ≤ (u-v)^2 + (2*a)*(a*(f z+g z))
      have hNon : 0 ≤ (a*(u-v))^2 := sq_nonneg _
      nlinarith only [sq_nonneg (|u-v| -a*(u+v)),hSq,
        congrArg (fun r => a^2*r) hfu, congrArg (fun r => a^2*r) hgv, hNon]
    rw [hc]
    have hD : |u-v| * (u+v) ≤ (F z+(2*a)*(a*(f z+g z)))/(2*a) :=
      (le_div_iff₀ (show 0 < 2*a by positivity)).2 (by
        rw [mul_comm (|u-v| * (u+v)) (2*a)]
        exact hYoung)
    calc
      _ ≤ (F z+(2*a)*(a*(f z+g z)))/(2*a) := hD
      _ = _ := by field_simp
  have hFint : (∫ z, F z) = 2-2*exp (-‖x-y‖^2/(8*s)) :=
    integral_gaussianKernel_sqrt_shift_sq hs x y
  have hqSq : q^2 = ‖x-y‖^2/s := by
    unfold q
    rw [div_pow,sq_sqrt hs.le]
  have hFle : (∫ z, F z) ≤ q^2/4 := by
    rw [hFint,hqSq]
    have h := add_one_le_exp (-‖x-y‖^2/(8*s))
    rw [show ‖x-y‖^2/s/4 = -(2*(-‖x-y‖^2/(8*s))) by ring]
    linarith
  change (∫ z, |f z-g z|) ≤ q
  refine (integral_mono (hf.sub hg).abs
    ((hF.const_mul (2*a)⁻¹).add ((hf.add hg).const_mul a)) hPoint).trans ?_
  change (∫ z, (2*a)⁻¹*F z+a*(f+g) z) ≤ q
  rw [integral_add (hF.const_mul (2*a)⁻¹) ((hf.add hg).const_mul a), integral_const_mul,
    integral_const_mul]
  simp only [Pi.add_apply, integral_add hf hg]
  have hF₁ : (∫ z, f z) = 1 := Ambiguity.Revised.gaussianKernel_integral hs x
  have hG₁ : (∫ z, g z) = 1 := Ambiguity.Revised.gaussianKernel_integral hs y
  rw [hF₁,hG₁]
  calc
    _ ≤ (2*a)⁻¹*(q^2/4)+a*(1+1) := by
      gcongr
    _ = q := by
      unfold a
      field_simp
      ring

end
end DiffusionLower.Revision20261203
