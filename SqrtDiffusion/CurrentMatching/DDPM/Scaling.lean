import SqrtDiffusion.CurrentMatching.DDPM.GaussianPathLaw

/-! Brownian space-time scaling on a finite interval, including zero duration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {c h : ℝ}
local instance ddpmScalingDecidableEq : DecidableEq ι:=Classical.decEq ι

def scalingNode (hc : 0<c) (_hh : 0≤h) (t : Icc (0:ℝ) h) : Icc (0:ℝ) (c*h):=
  ⟨c*t,mul_nonneg hc.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hc.le⟩

theorem continuous_scalingNode (hc : 0<c) (hh : 0≤h) : Continuous (scalingNode hc hh) := by
  apply Continuous.subtype_mk
  exact continuous_const.mul continuous_subtype_val

def scalingPath (hc : 0<c) (hh : 0≤h) (w : VectorPath 0 (c*h) ι) : VectorPath 0 h ι:=
  ⟨fun t => (Real.sqrt c)⁻¹ • w (scalingNode hc hh t),
    (w.continuous.comp (continuous_scalingNode hc hh)).const_smul ((Real.sqrt c)⁻¹)⟩

theorem measurable_scalingPath (hc : 0<c) (hh : 0≤h) : Measurable (scalingPath (ι:=ι) hc hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval (scalingNode hc hh t)).const_smul ((Real.sqrt c)⁻¹)

theorem scalingPath_gaussian (hc : 0<c) (hh : 0≤h) (N : ℕ)
    (times : Fin N → Icc (0:ℝ) h) (coords : Fin N → ι) :
    HasGaussianLaw (fun w : VectorPath 0 (c*h) ι => fun k => scalingPath hc hh w (times k) (coords k))
      (vectorPathLaw (mul_nonneg hc.le hh) ι) := by
  convert (spatialValues_hasGaussianLaw (mul_nonneg hc.le hh) (fun k => scalingNode hc hh (times k)) coords).fun_smul
    ((Real.sqrt c)⁻¹) using 1
  funext w k
  simp [scalingPath,PiLp.smul_apply]

theorem scalingPath_mean (hc : 0<c) (hh : 0≤h) (t : Icc (0:ℝ) h) (i : ι) :
    (∫ w : VectorPath 0 (c*h) ι,scalingPath hc hh w t i ∂vectorPathLaw (mul_nonneg hc.le hh) ι)=0 := by
  simp only [scalingPath,ContinuousMap.coe_mk,PiLp.smul_apply,smul_eq_mul]
  rw [integral_const_mul,spatial_eval_mean,mul_zero]

theorem scalingPath_covariance (hc : 0<c) (hh : 0≤h) (s t : Icc (0:ℝ) h) (i j : ι) :
    cov[fun w : VectorPath 0 (c*h) ι => scalingPath hc hh w s i,
      fun w : VectorPath 0 (c*h) ι => scalingPath hc hh w t j;vectorPathLaw (mul_nonneg hc.le hh) ι]=
      if i=j then min ((s:ℝ)-0) ((t:ℝ)-0) else 0 := by
  simp only [scalingPath,ContinuousMap.coe_mk,PiLp.smul_apply,smul_eq_mul]
  rw [covariance_const_mul_left,covariance_const_mul_right,spatial_eval_covariance]
  simp only [scalingNode,sub_zero]
  by_cases hij : i=j
  · simp only [hij,ite_true]
    rw [← mul_min_of_nonneg (s:ℝ) (t:ℝ) hc.le]
    have hsqrt : Real.sqrt c^2=c:=Real.sq_sqrt hc.le
    have hne : Real.sqrt c≠0:=(Real.sqrt_pos.mpr hc).ne'
    field_simp
    rw [hsqrt]
  · simp only [hij,ite_false,mul_zero]

theorem scalingPath_law (hc : 0<c) (hh : 0≤h) :
    (vectorPathLaw (mul_nonneg hc.le hh) ι).map (scalingPath hc hh)=vectorPathLaw hh ι :=
  map_eq_vectorPathLaw_of_gaussian hh _ (scalingPath hc hh) (measurable_scalingPath hc hh)
    (scalingPath_gaussian hc hh) (scalingPath_mean hc hh) (scalingPath_covariance hc hh)

end SqrtDiffusion.CurrentMatching.DDPM
