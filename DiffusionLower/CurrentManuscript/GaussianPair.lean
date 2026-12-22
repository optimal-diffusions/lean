import DiffusionLower.CurrentManuscript.GaussianCommonOutput
import DiffusionLower.CurrentManuscript.GaussianProjection

/-! Canonical shift-one witnesses, packaged before applying an algorithm risk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DiffusionLower.CurrentManuscript
open SqrtDiffusion.CurrentMatching.GaussianShift

theorem exists_current_gaussian_pair {d : ℕ} (hd : 1 ≤ d) {δ esc C : ℝ}
    (v : ℝ≥0) (hmomentBound : 2*(v:ℝ) ≤ d)
    (hδ : 0 < δ) (hehalf : 1/2 ≤ esc) (hC : 1 ≤ C) :
    ∃ P Q : Input d d δ esc,
      P.field=Q.field ∧ P ∈ allTimeBothScoresClass d d δ esc C ∧
      Q ∈ allTimeBothScoresClass d d δ esc C ∧
      P.target=smoothed (prior hd (Real.sqrt (v:ℝ)) v) δ ∧
      Q.target=smoothed (prior hd (-(Real.sqrt (v:ℝ))) v) δ := by
  let m := Real.sqrt (v:ℝ)
  have he : 0 ≤ esc := by linarith
  have hm : m^2=(v:ℝ) := Real.sq_sqrt v.2
  have he4 : 1 ≤ 4*esc^2 := by nlinarith
  have hbound : m^2 ≤ 4*esc^2*(v:ℝ) := by rw [hm]; exact le_mul_of_one_le_left v.2 he4
  have hneg : (-m)^2 ≤ 4*esc^2*(v:ℝ) := by simpa only [neg_sq] using hbound
  have hmoment : (v:ℝ)+m^2 ≤ d := by rw [hm]; linarith
  have hmomentNeg : (v:ℝ)+(-m)^2 ≤ d := by simpa only [neg_sq] using hmoment
  let P := sharpGaussianInput hd v hδ he hbound hmoment
  let Q := sharpGaussianInput hd v hδ he hneg hmomentNeg
  exact ⟨P,Q,(sharpGaussianInput_field hd v hδ he hbound hmoment).trans
    (sharpGaussianInput_field hd v hδ he hneg hmomentNeg).symm,
    sharpGaussianInput_both hd v hδ he hbound hmoment hC,
    sharpGaussianInput_both hd v hδ he hneg hmomentNeg hC,
    sharpGaussianInput_target hd v hδ he hbound hmoment,
    sharpGaussianInput_target hd v hδ he hneg hmomentNeg⟩

end DiffusionLower.CurrentManuscript
