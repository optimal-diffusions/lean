import DiffusionLower.Cloud.RevisedReference
import SqrtDiffusion.Channel.GaussianNormSquareMGF
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Revised Gaussian cloud: the public ball has mass at least one half

The density of the log radius is larger on the left of log(sqrt d) than
on its reflected right. This proves the precise median estimate used in
Lemma 2.6 by an exact radial change of variables, for every positive d.
-/

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

namespace DiffusionLower.Cloud.Revised
noncomputable section

private def radialDensity (d : ℕ) (r : ℝ) : ℝ := r^(d-1)*Real.exp (-r^2/2)

private theorem radial_upper_half {d : ℕ} (hd : 0 < d)
    (hInt : IntegrableOn (radialDensity d) (Ioi 0)) :
    2*(∫ r in Ioi (Real.sqrt d), radialDensity d r) ≤
      ∫ r in Ioi 0, radialDensity d r := by
  let s := Real.sqrt (d : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hd)
  let T (x : ℝ) := s * Real.exp x
  let F (x : ℝ) := T x * radialDensity d (T x)
  have hTpos (x : ℝ) : 0 < T x := mul_pos hs (Real.exp_pos _)
  have hTD (x : ℝ) : HasDerivAt T (T x) x := by
    dsimp [T]
    exact (Real.hasDerivAt_exp x).const_mul s
  have hTI : Function.Injective T := fun x y hxy =>
    Real.exp_injective ((mul_right_inj' hs.ne').1 hxy)
  have hTall : T '' (univ : Set ℝ) = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      exact hTpos x
    · intro hy
      refine ⟨Real.log (y/s), trivial, ?_⟩
      change s*Real.exp (Real.log (y/s)) = y
      rw [Real.exp_log (div_pos hy hs)]
      field_simp
  have hTposImage : T '' Ioi 0 = Ioi s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change s < s*Real.exp x
      simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.2 hx) hs
    · intro hy
      have hy' : s < y := hy
      have hyr : 1 < y/s := (lt_div_iff₀ hs).2 (by linarith)
      refine ⟨Real.log (y/s), Real.log_pos hyr, ?_⟩
      change s*Real.exp (Real.log (y/s)) = y
      rw [Real.exp_log (zero_lt_one.trans hyr)]
      field_simp
  have hsub : (∫ r in Ioi 0, radialDensity d r) = ∫ x, F x := by
    rw [← hTall]
    simpa only [abs_of_pos (hTpos _), smul_eq_mul, Measure.restrict_univ, F] using
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ => (hTD x).hasDerivWithinAt) hTI.injOn (radialDensity d)
  have hsubTail : (∫ r in Ioi s, radialDensity d r) = ∫ x in Ioi 0, F x := by
    rw [← hTposImage]
    simpa only [abs_of_pos (hTpos _), smul_eq_mul, F] using
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ => (hTD x).hasDerivWithinAt) hTI.injOn (radialDensity d)
  have hF : Integrable F := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
        (fun x _ => (hTD x).hasDerivWithinAt) hTI.injOn (radialDensity d))
    rw [hTall] at h
    simpa only [abs_of_pos (hTpos _), smul_eq_mul, integrableOn_univ, F] using h.mp hInt
  have hs_sq : s^2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hTsq (x : ℝ) : (T x)^2 = (d : ℝ)*Real.exp (2*x) := by
    dsimp [T]
    rw [mul_pow, hs_sq, ← Real.exp_nat_mul]
    rfl
  have hexp (x : ℝ) : F x =
      s^d * Real.exp ((d : ℝ)*x-(d : ℝ)*Real.exp (2*x)/2) := by
    change T x * (T x ^ (d-1) * Real.exp (-(T x)^2/2)) = _
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ d by omega), hTsq]
    change (s*Real.exp x)^d * Real.exp (-((d : ℝ)*Real.exp (2*x))/2) = _
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hreflect (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : F x ≤ F (-x) := by
    have hx' : 0 < x := hx
    have hsh : 2*x ≤ Real.sinh (2*x) := Real.self_le_sinh_iff.2 (by positivity)
    rw [Real.sinh_eq] at hsh
    have hmul := mul_le_mul_of_nonneg_left hsh (show (0 : ℝ) ≤ d by positivity)
    rw [hexp, hexp]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
    apply Real.exp_le_exp.2
    simp only [mul_neg]
    nlinarith only [hmul]
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  have hFneg : Integrable (fun x => F (-x)) := hneg.integrable_comp_of_integrable hF
  have hle : (∫ x in Ioi (0 : ℝ), F x) ≤ ∫ x in Iic (0 : ℝ), F x := by
    have ht := setIntegral_mono_on hF.integrableOn hFneg.integrableOn measurableSet_Ioi hreflect
    rwa [integral_comp_neg_Ioi, neg_zero] at ht
  have hsplit : (∫ x, F x) = (∫ x in Iic (0 : ℝ), F x) + ∫ x in Ioi (0 : ℝ), F x := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hF.integrableOn hF.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  rw [hsub, hsubTail, hsplit]
  linarith

theorem half_le_gaussian_publicBall {d : ℕ} (hd : 0 < d) :
    1/2 ≤ (stdGaussian (Euc d)).real (publicBall d) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let γ := stdGaussian (Euc d)
  let V : Measure (Euc d) := volume
  let s := Real.sqrt (d : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hd)
  let G := SqrtDiffusion.Channel.gaussianConstant (Fin d)
  let W := (d : ℝ) * V.real (Metric.ball 0 1)
  let f (r : ℝ) := Real.exp (-r^2/2)
  have hInt : Integrable (fun x : Euc d => f ‖x‖) V := by
    convert SqrtDiffusion.Channel.integrable_exp_neg_norm_sq (ι:=Fin d) (1/2) (by norm_num) using 1
    ext x
    dsimp [f]
    congr 1
    ring
  have hDim : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  have hIntRad : IntegrableOn (radialDensity d) (Ioi 0) := by
    have h := (integrable_fun_norm_addHaar V (f:=f)).1 hInt
    change IntegrableOn (fun r : ℝ => r^(d-1)*Real.exp (-r^2/2)) (Ioi 0)
    simpa only [hDim, smul_eq_mul, f] using h
  have hwhole : 1 = G * W * ∫ r in Ioi 0, radialDensity d r := by
    have hnorm : (∫ x : Euc d, (1 : ℝ) ∂γ) = 1 := by simp [γ]
    rw [← hnorm, SqrtDiffusion.Channel.integral_stdGaussian_density]
    simp only [mul_one]
    rw [integral_const_mul]
    change G*(∫ x : Euc d, f ‖x‖ ∂V) = _
    rw [integral_fun_norm_addHaar V f]
    simp only [hDim, smul_eq_mul, nsmul_eq_mul, radialDensity, f, W]
    ring
  have htail : γ.real (publicBall d)ᶜ =
      G * W * ∫ r in Ioi s, radialDensity d r := by
    rw [← integral_indicator_one (measurableSet_publicBall d).compl,
      SqrtDiffusion.Channel.integral_stdGaussian_density]
    have hfun : (fun x : Euc d => G*f ‖x‖*((publicBall d)ᶜ).indicator (fun _ => (1 : ℝ)) x) =
        fun x => G*(Ioi s).indicator f ‖x‖ := by
      ext x
      have hx : x ∈ (publicBall d)ᶜ ↔ ‖x‖ ∈ Ioi s := by
        simp [publicBall, s, Metric.mem_closedBall, dist_zero_right]
      by_cases hy : x ∈ (publicBall d)ᶜ <;> simp [hy, ← hx]
    change (∫ x : Euc d, G*f ‖x‖*((publicBall d)ᶜ).indicator (fun _ => (1 : ℝ)) x ∂V) = _
    rw [hfun, integral_const_mul, integral_fun_norm_addHaar V ((Ioi s).indicator f)]
    have hfunR : (fun r : ℝ => r^(d-1)* (Ioi s).indicator f r) =
        (Ioi s).indicator (radialDensity d) := by
      ext r
      by_cases h : r ∈ Ioi s <;> simp [h, radialDensity, f]
    simp only [hDim, smul_eq_mul, nsmul_eq_mul, hfunR,
      setIntegral_indicator measurableSet_Ioi, W]
    rw [Set.inter_eq_right.mpr (Ioi_subset_Ioi hs.le)]
    ring
  have hrad := radial_upper_half hd hIntRad
  have hGW : 0 ≤ G*W := by
    exact mul_nonneg (SqrtDiffusion.Channel.gaussianConstant_pos (ι:=Fin d)).le
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  have htail_le : γ.real (publicBall d)ᶜ ≤ 1/2 := by
    rw [htail]
    have hh := mul_le_mul_of_nonneg_left hrad hGW
    rw [← hwhole] at hh
    linarith
  have hsum := measureReal_add_measureReal_compl (μ := γ) (measurableSet_publicBall d)
  have huniv : γ.real univ = 1 := by simp [γ, Measure.real]
  rw [huniv] at hsum
  linarith

end
end DiffusionLower.Cloud.Revised
