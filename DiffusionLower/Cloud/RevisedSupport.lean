import DiffusionLower.Cloud.RevisedDilation
import DiffusionLower.Cloud.RevisedWords
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Exact support of the revised conditioned reference

The conditioning event is the closed radius-sqrt(d) ball. Positive
Lebesgue density on its interior plus closure gives the entire support,
not only the almost-everywhere containment.
-/

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

namespace DiffusionLower.Cloud.Revised
noncomputable section

theorem gaussian_positive_on_open {d : ℕ} {s : Set (Euc d)}
    (hs : IsOpen s) (hne : s.Nonempty) :
    0 < stdGaussian (Euc d) s := by
  rw [SqrtDiffusion.Channel.stdGaussian_eq_withDensity, withDensity_apply _ hs.measurableSet]
  let f (x : Euc d) : ℝ≥0∞ :=
    ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^Fintype.card (Fin d)*Real.exp (-‖x‖^2/2))
  change 0 < ∫⁻ x in s, f x
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hsup : Function.support f = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    change f x ≠ 0
    have hp : 0 < ((Real.sqrt (2*Real.pi))⁻¹)^Fintype.card (Fin d)*Real.exp (-‖x‖^2/2) :=
      by positivity
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  rw [setLIntegral_pos_iff hf, hsup, Set.univ_inter]
  exact hs.measure_pos volume hne

theorem support_reference {d : ℕ} (hd : 0 < d) : (reference d).support = publicBall d := by
  apply subset_antisymm
  · exact Measure.support_subset_of_isClosed isClosed_closedBall
      (ae_iff.mpr (reference_publicBall_compl d))
  · have hr : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
    have hinside : Metric.ball (0:Euc d) (Real.sqrt d) ⊆ (reference d).support := by
      intro x hx
      rw [Measure.support_eq_forall_isOpen]
      intro s hxs hs
      rw [reference_apply]
      have hinter : 0 < stdGaussian (Euc d) (Metric.ball 0 (Real.sqrt d) ∩ s) :=
        gaussian_positive_on_open (isOpen_ball.inter hs) ⟨x,hx,hxs⟩
      have hmass := hinter.trans_le (measure_mono
        (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall))
      exact pos_iff_ne_zero.2 (mul_ne_zero (by simp [measure_ne_top]) hmass.ne')
    change Metric.closedBall (0:Euc d) (Real.sqrt d) ⊆ (reference d).support
    rw [← closure_ball 0 hr.ne']
    exact closure_minimal hinside Measure.isClosed_support

end
end DiffusionLower.Cloud.Revised
