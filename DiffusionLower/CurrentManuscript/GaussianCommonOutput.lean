import DiffusionLower.CurrentManuscript.GaussianFallback

/-! A common-output contradiction abstracted from the concrete Gaussian input constructors. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DiffusionLower.CurrentManuscript
open SqrtDiffusion.CurrentMatching.GaussianShift

theorem gaussian_shift_one_uniform_obstruction {d : ℕ} (hd : 1 ≤ d) {δ esc : ℝ}
    (v : ℝ≥0) (hv : 0 < v) (hδEq : 2*(v:ℝ)=δ) (P Q : Input d d δ esc)
    (hPtarget : P.target=smoothed (prior hd (Real.sqrt (v:ℝ)) v) δ)
    (hQtarget : Q.target=smoothed (prior hd (-(Real.sqrt (v:ℝ))) v) δ)
    (hsame : P.field=Q.field) {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hPmem : P ∈ S) (hQmem : Q ∈ S)
    (hacc : positiveTVOn A μ S ≤ 1/10) : False := by
  have houtput : positiveOutput A μ P=positiveOutput A μ Q := by
    have ho : P.positiveOracle=Q.positiveOracle := by
      funext q
      change P.field q.val.1 q.val.2=Q.field q.val.1 q.val.2
      rw [hsame]
    unfold positiveOutput
    rw [ho]
  have hp := (positive_tv_le_on A μ S ⟨P,hPmem⟩).trans hacc
  have hq := (positive_tv_le_on A μ S ⟨Q,hQmem⟩).trans hacc
  simp only [hPtarget] at hp
  simp only [hQtarget,← houtput] at hq
  have hh := common_output_linear_bound hd (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ 1 by rfl)
    v hv (positiveOutput A μ P)
  simp only [one_mul,mul_one,hδEq] at hh
  have hl := hh.trans (max_le hp hq)
  exact (not_le_of_gt gaussian_shift_one_common_constant) hl

end DiffusionLower.CurrentManuscript
