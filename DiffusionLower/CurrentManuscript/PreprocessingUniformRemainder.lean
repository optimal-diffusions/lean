import DiffusionLower.CurrentManuscript.PreprocessingAllVariance
import DiffusionLower.Revision20261203.PreprocessingLabeledCalibratedBounds

/-! Uniform routing remainder for arbitrary dense mass and gate budget, before accuracy calibration. -/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem current_labeled_uniform_remainder {m r : ℕ} {β E : ℝ}
    (_hMr : m≤r) (_hRm : r≤m+1) (hβ : 0≤β) (hβ' : β≤1/2) (hE : 0≤E)
    (H : LabeledModerateFiniteBounds m r (1/64) (exp (-labeledAbsRate*(r+m:ℕ))))
    (hσ : exp (-labeledAbsRate*(r+m:ℕ))≤1/64) :
    let Z := ENNReal.ofReal (β^2*exp (-labeledAbsB*m/4))
    max (9*labeledEarlyUniformError m (labeledPublicSize m) ((r:ℝ)/4) (sqrt r) labeledAbsT E)
      (2*(ENNReal.ofReal ((sqrt r)^2/(2*labeledAbsT))*Z+2*Z)) ≤
        ENNReal.ofReal (34*E+exp (-labeledAbsRate*m)) := by
  intro Z
  let σ := exp (-labeledAbsRate*(r+m:ℕ))
  let ω := exp (-labeledAbsRate*m)
  let G := (r:ℝ)*(((labeledPublicSize m:ℝ)*exp (-((r:ℝ)/4)/(16*labeledAbsT)))^2+
    (labeledPublicSize m:ℝ)*exp (-((r:ℝ)/4)/(128*labeledAbsT)))+
    4*(m:ℝ)*((labeledPublicSize m:ℝ)*exp (-((r:ℝ)/4)/(128*labeledAbsT)))
  have hσ0 : 0≤σ := (exp_pos _).le
  have hσω : σ≤ω := by
    apply exp_le_exp.mpr
    have hDim : (m:ℝ)≤((r+m:ℕ):ℝ) := by exact_mod_cast (show m≤r+m by omega)
    nlinarith [labeledAbsRate_pos]
  have hσ2 : σ^2≤σ := by change σ≤1/64 at hσ; nlinarith
  have hG : G≤(3/4:ℝ)*σ^2 := H.early
  have hG9 : 9*G≤ω := by change σ≤1/64 at hσ; nlinarith
  have hT := labeledAbsT_pos
  have hR : 0≤(r:ℝ)/(2*labeledAbsT) := by positivity
  have hLate := H.late
  norm_num only [labeledModerateMass] at hLate
  have hβsq : β^2≤((1:ℝ)/2)^2 := (sq_le_sq₀ hβ (by norm_num)).mpr hβ'
  norm_num at hβsq
  have hLate' : (2*((r:ℝ)/(2*labeledAbsT)+2))*(β^2*exp (-labeledAbsB*m/4))≤σ^2 := by
    apply le_trans _ hLate
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβsq (exp_pos _).le) (by positivity)
  apply max_le
  · unfold labeledEarlyUniformError
    rw [sq_sqrt (Nat.cast_nonneg r)]
    have hR0 : 0≤(r:ℝ) := Nat.cast_nonneg _
    have hL0 : 0≤(labeledPublicSize m:ℝ)*exp (-((r:ℝ)/4)/(128*labeledAbsT)) := by positivity
    rw [← ENNReal.ofReal_add (sq_nonneg _) hL0,← ENNReal.ofReal_mul hR0,
      ← ENNReal.ofReal_mul (by positivity : 0≤4*(m:ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (9:ℝ≥0∞)=ENNReal.ofReal 9 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9)]
    apply ENNReal.ofReal_le_ofReal
    convert (show 9*(G+2*E)≤34*E+ω by linarith) using 1
    dsimp [G]
    ring
  · rw [sq_sqrt (Nat.cast_nonneg r)]
    have hZ : 0≤β^2*exp (-labeledAbsB*m/4) := by positivity
    change 2*(ENNReal.ofReal ((r:ℝ)/(2*labeledAbsT))*ENNReal.ofReal (β^2*exp (-labeledAbsB*m/4))+
      2*ENNReal.ofReal (β^2*exp (-labeledAbsB*m/4)))≤_
    rw [← show ENNReal.ofReal 2=2 by norm_num,
      ← ENNReal.ofReal_mul hR,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    apply ENNReal.ofReal_le_ofReal
    have heq : 2*((r:ℝ)/(2*labeledAbsT)*(β^2*exp (-labeledAbsB*m/4))+
      2*(β^2*exp (-labeledAbsB*m/4)))=
      (2*((r:ℝ)/(2*labeledAbsT)+2))*(β^2*exp (-labeledAbsB*m/4)) := by ring
    rw [heq]
    exact hLate'.trans (by linarith)

end DiffusionLower.CurrentManuscript
