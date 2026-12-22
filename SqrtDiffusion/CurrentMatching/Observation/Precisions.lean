import SqrtDiffusion.CurrentMatching.Observation.PosteriorShift
import SqrtDiffusion.Oracle.LocalizationCoupling

/-! The precision parameters and normalization are the literal exponential
parameters used by the standard reverse transition. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Observation
open SqrtDiffusion.Oracle

theorem extraPrecision_nonneg {s u : ℝ} (hsu : s≤u) :
    0≤Real.exp (2*u)-Real.exp (2*s) := by
  apply sub_nonneg.mpr
  exact Real.exp_le_exp.mpr (by linarith)

theorem extraPrecision_ratio (s u : ℝ) :
    (Real.exp (2*u)-Real.exp (2*s))/Real.exp (2*s)=Real.exp (2*(u-s))-1 := by
  rw [sub_div,div_self (Real.exp_pos _).ne',← Real.exp_sub]
  congr 2
  ring

theorem coupledQuery_natural_scale {ι : Type*} [Fintype ι] (s u : ℝ)
    (x y g : EuclideanSpace ℝ ι) :
    Real.exp u • coupledQuery s (Real.exp (2*(u-s))-1) x y g=
      Real.exp s • x+((Real.exp (2*(u-s))-1)*Real.exp (2*s)) • y+
        (Real.sqrt (Real.exp (2*(u-s))-1)*Real.exp s) • g := by
  rw [coupledQuery,estimateQuery,queryScale_exponential,smul_smul]
  have hcoef : Real.exp u*(Real.exp (u-s))⁻¹=Real.exp s := by
    rw [Real.exp_sub]
    field_simp
  rw [hcoef,smul_add,smul_add,smul_smul,smul_smul]
  have he : Real.exp (2*s)=(Real.exp s)^2 := by
    rw [show 2*s=s+s by ring,Real.exp_add,pow_two]
  rw [he]
  module

end SqrtDiffusion.CurrentMatching.Observation
