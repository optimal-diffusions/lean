import DiffusionLower.CurrentManuscript.GaussianFallback

/-! Opaque field projection avoids reducing two large admissibility proof records. -/

noncomputable section
open MeasureTheory
open scoped NNReal

namespace DiffusionLower.CurrentManuscript
open SqrtDiffusion.CurrentMatching.GaussianShift

theorem sharpGaussianInput_field {d : ℕ} (hd : 1 ≤ d) {δ m esc : ℝ} (v : ℝ≥0)
    (hδ : 0 < δ) (he : 0 ≤ esc) (hm : m^2 ≤ 4*esc^2*(v:ℝ))
    (hmom : (v:ℝ)+m^2 ≤ d) :
    (sharpGaussianInput hd v hδ he hm hmom).field=field hd 0 v := rfl

end DiffusionLower.CurrentManuscript
