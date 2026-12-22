import DiffusionLower.CurrentManuscript.WrappedVisibilityCalibration

/-! The actual visibility bound yields the square-root rate with the current logarithm. -/
noncomputable section
open Real
namespace DiffusionLower.CurrentManuscript
set_option maxHeartbeats 400000

theorem current_wrapped_rate_inversion {α d m L V : ℝ}
    (hα : 0<α) (_hd : 0≤d) (hm : 0<m) (hL : 0<L) (hV : 0<V)
    (hmLower : α*d/128≤m) :
    (sqrt (α/128)/(1200*V))*sqrt (d/L)≤(1/200)/(6*(V*sqrt (L/m))) := by
  have hRoot : sqrt (α/128)*sqrt (d/L)≤sqrt (m/L) := by
    rw [← sqrt_mul (by positivity : 0≤α/128)]
    apply sqrt_le_sqrt
    have hEq : α/128*(d/L)=(α*d/128)/L := by ring
    rw [hEq]
    exact div_le_div_of_nonneg_right hmLower hL.le
  have hInv : sqrt (L/m)*sqrt (m/L)=1 := by
    rw [← sqrt_mul (by positivity : 0≤L/m)]
    have hEq : L/m*(m/L)=1 := by field_simp
    rw [hEq,sqrt_one]
  have hId : (1/200:ℝ)/(6*(V*sqrt (L/m)))=sqrt (m/L)/(1200*V) := by
    apply (div_eq_iff (show 6*(V*sqrt (L/m))≠0 by positivity)).2
    field_simp [hV.ne']
    nlinarith only [hInv]
  rw [hId,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hRoot (by positivity)

end DiffusionLower.CurrentManuscript
