import DiffusionLower.Revision20261203.PreprocessingLabeledRetainedInput
import DiffusionLower.Dense.RevisedFixedParameters

/-! Explicit scalar calibration for the actual marginal-score class.
The cutoff scale gives exactly the advertised loss budget; the
remaining assumptions are only the printed exponential tail terms. -/

open MeasureTheory Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

def labeledModerateK (m : ℕ) (A β esc : ℝ) : ℝ := (m:ℝ)*esc^2/(8*A*β^2)

theorem labeledModerateK_pos {m : ℕ} (hm : 0<m) {A β esc : ℝ}
    (hA : 0<A) (hβ : 0<β) (hesc : 0<esc) : 0<labeledModerateK m A β esc := by
  unfold labeledModerateK
  positivity

theorem labeledModerateK_budget {m : ℕ} (hm : 0<m) {A β esc : ℝ}
    (hA : 0<A) (hβ : 0<β) :
    Dense.Revised.budget m A β (labeledModerateK m A β esc)=esc^2/8 := by
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  unfold labeledModerateK Dense.Revised.budget
  field_simp [hm',hA.ne',hβ.ne']

theorem labeledModerate_early_late_risk {m L r : ℕ}
    (hm : 0<m) {a T A β b esc : ℝ} (hT : 0<T) (hA : 0<A) (hβ : 0<β)
    (hEarly : (r:ℝ)*(((L:ℝ)*exp (-a/(16*T)))^2+(L:ℝ)*exp (-a/(128*T)))+
      4*(m:ℝ)*((L:ℝ)*exp (-a/(128*T)))≤(3/4:ℝ)*esc^2)
    (hLate : (2*((r:ℝ)/(2*T)+2))*(β^2*exp (-b*m/4))≤esc^2) :
    let K := labeledModerateK m A β esc
    let E := Dense.Revised.budget m A β K
    let H := ENNReal.ofReal (β^2*exp (-b*m/4))
    max (labeledEarlyUniformError m L a (sqrt r) T E)
      (2*(ENNReal.ofReal ((sqrt r)^2/(2*T))*H+2*H))≤ENNReal.ofReal (esc^2) := by
  intro K E H
  rw [sq_sqrt (by positivity : 0≤(r:ℝ))]
  apply max_le
  · have hE : E=esc^2/8 := labeledModerateK_budget hm hA hβ
    unfold labeledEarlyUniformError
    rw [sq_sqrt (by positivity : 0≤(r:ℝ)),hE]
    have hR : 0≤(r:ℝ) := by positivity
    have hL : 0≤(L:ℝ)*exp (-a/(128*T)) := by positivity
    rw [← ENNReal.ofReal_add (sq_nonneg _) hL,← ENNReal.ofReal_mul hR,
      ← ENNReal.ofReal_mul (by positivity : 0≤4*(m:ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hEarly]
  · have hR : 0≤(r:ℝ)/(2*T) := by positivity
    have hH : 0≤β^2*exp (-b*m/4) := by positivity
    unfold H
    rw [← show ENNReal.ofReal 2=2 by norm_num,
      ← ENNReal.ofReal_mul hR,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    apply ENNReal.ofReal_le_ofReal
    exact (le_of_eq (by ring)).trans hLate

end
end DiffusionLower.Revision20261203
