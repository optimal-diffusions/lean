import DiffusionLower.CurrentManuscript.OccupationCanonicalLiteralTail
import SqrtDiffusion.Algorithm.DigestionNativeTablePredata

/-! The actual fixed occupation coefficient dominates the sharp current G47 constant. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.Count
open Real DiffusionLower.CurrentManuscript SqrtDiffusion.Algorithm.Digestion

theorem occupation_source_tail_constant_bound : occupationSourceTailConstant≤1000000000000 := by
  have he : exp (3:ℝ)≤27 := by
    have hp : exp (3:ℝ)=(exp 1)^3 := by rw [show (3:ℝ)=1+1+1 by norm_num,exp_add,exp_add]; ring
    rw [hp]
    exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 3).trans_eq (by norm_num)
  have hs : sqrt (67108864:ℝ)=8192 := by
    rw [show (67108864:ℝ)=(8192:ℝ)^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ)≤8192)]
  have hEq : occupationSourceTailConstant=393216*(1+10000*exp 3) := by
    unfold occupationSourceTailConstant occupationSourceRateConstant occupationSourceEnergyConstant
    rw [hs]
    field_simp
    ring
  rw [hEq]
  nlinarith only [he]

theorem occupation_source_fixed_CO : 4*occupationSourceTailConstant≤5*nativeOccupationCoefficient := by
  have hh:=occupation_source_tail_constant_bound
  norm_num only [nativeOccupationCoefficient]
  linarith only [hh]

theorem occupation_source_cap_reserve {T ds ell D : ℝ}
    (hT : 1≤T) (hds : 8*T^2≤ds) (hell : T≤ell) (hD : ds≤D) :
    occupationSourceTailConstant*(sqrt (T*(2*T+T)*(ds+2*T))+2*T)≤
      5*nativeOccupationCoefficient*ell*sqrt D := by
  have hT0 : 0≤T:=zero_le_one.trans hT
  have hT2 : T≤T^2 := by nlinarith only [mul_nonneg hT0 (sub_nonneg.mpr hT)]
  have hds0 : 0≤ds := (mul_nonneg (by norm_num) (sq_nonneg T)).trans hds
  have hds1 : 1≤ds := by nlinarith only [hT,hds,hT2]
  have h6 : 6*T≤ds := by linarith only [hT2,hds,hT0]
  have hRoot : sqrt (T*(2*T+T)*(ds+2*T))≤2*T*sqrt ds := by
    apply (sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,sq_sqrt hds0]
    nlinarith only [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr h6)]
  have hOne : 1≤sqrt ds:=one_le_sqrt.2 hds1
  have hExpr : sqrt (T*(2*T+T)*(ds+2*T))+2*T≤4*T*sqrt ds := by
    nlinarith only [hRoot,mul_le_mul_of_nonneg_left hOne hT0]
  have hC : 0≤occupationSourceTailConstant:=occupation_source_tail_constant_pos.le
  calc
    _≤occupationSourceTailConstant*(4*T*sqrt ds):=mul_le_mul_of_nonneg_left hExpr hC
    _=(4*occupationSourceTailConstant)*(T*sqrt ds):=by ring
    _≤(5*nativeOccupationCoefficient)*(ell*sqrt D):=by
      apply mul_le_mul occupation_source_fixed_CO
        (mul_le_mul hell (sqrt_le_sqrt hD) (sqrt_nonneg ds) (hT0.trans hell))
        (mul_nonneg hT0 (sqrt_nonneg ds))
      norm_num [nativeOccupationCoefficient]
    _=_:=by ring

end SqrtDiffusion.CurrentUpper.Count
