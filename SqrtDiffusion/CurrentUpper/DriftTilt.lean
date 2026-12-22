import SqrtDiffusion.CurrentUpper.DriftCalibration
import SqrtDiffusion.Corrector.NovemberReferenceQuery

/-! The actual corrector observation fits the sharp factor-four precision
budget on every source panel, including zero elapsed time. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Corrector.November

theorem referenceTilt_le_four {eta tau h : ℝ} (he0 : 0≤eta) (he1 : eta≤1)
    (ht0 : 0≤tau) (hth : tau≤h) (hh : h≤1/8) :
    0≤referenceTilt eta tau ∧ referenceTilt eta tau≤4*eta*h := by
  let u:=2*eta*tau
  have hu0 : 0≤u:=by dsimp [u]; positivity
  have hut : u≤1/4 := by
    have H:=mul_le_mul_of_nonneg_right he1 ht0
    dsimp [u]
    nlinarith only [H,hth,hh]
  have hex:=Real.exp_bound_div_one_sub_of_interval hu0 (by linarith only [hut] : u<1)
  have hsmall : Real.exp u-1≤2*u := by
    have hd : 0<1-u:=by linarith only [hut]
    have H : 1/(1-u)≤1+2*u := (div_le_iff₀ hd).mpr (by
      nlinarith only [mul_nonneg hu0 (sub_nonneg.mpr hut)])
    linarith only [hex,H]
  constructor
  · unfold referenceTilt
    exact sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hu0)
  · change Real.exp u-1≤4*eta*h
    have H:=mul_le_mul_of_nonneg_left hth (show 0≤4*eta by positivity)
    dsimp [u] at hsmall
    nlinarith only [hsmall,H]

end SqrtDiffusion.CurrentUpper
