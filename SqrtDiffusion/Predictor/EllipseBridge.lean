import SqrtDiffusion.Predictor.BernsteinEllipseDef
import SqrtDiffusion.Predictor.BernsteinEllipse

/-!
# Bridge between the two descriptions of the Bernstein ellipse

`BernsteinEllipseDef.lean` describes `E_ρ([a, b])` as the image of the annulus `1 ≤ ‖w‖ ≤ ρ`
under `joukowskiImage a b`; `BernsteinEllipse.lean` as `panelPoint a b '' bernsteinEllipse ρ`.
They are the same set (for every `a, b, ρ`), and likewise for the boundary curves.
-/

noncomputable section

namespace SqrtDiffusion.Predictor

theorem joukowski_eq_joukowskiMap (w : ℂ) : joukowski w = joukowskiMap w := rfl

theorem joukowskiImage_eq_panelPoint (a b : ℝ) (w : ℂ) :
    joukowskiImage a b w = panelPoint a b (joukowski w) := by
  simp only [joukowskiImage, panelPoint, joukowski_eq_joukowskiMap]
  push_cast
  ring

/-- **Bridge.** The closed filled ellipse of `BernsteinEllipseDef` is `panelEllipse`. -/
theorem joukowskiFilledEllipse_eq_panelEllipse (a b ρ : ℝ) :
    joukowskiFilledEllipse a b ρ = panelEllipse a b ρ := by
  ext z
  constructor
  · rintro ⟨w, h1, h2, rfl⟩
    exact ⟨joukowski w, ⟨w, ⟨h1, h2⟩, rfl⟩, (joukowskiImage_eq_panelPoint a b w).symm⟩
  · rintro ⟨_, ⟨w, ⟨h1, h2⟩, rfl⟩, rfl⟩
    exact ⟨w, h1, h2, (joukowskiImage_eq_panelPoint a b w).symm⟩

/-- The boundary curves agree as well. -/
theorem joukowskiEllipse_eq_image_boundary (a b ρ : ℝ) :
    joukowskiEllipse a b ρ = panelPoint a b '' bernsteinEllipseBoundary ρ := by
  ext z
  constructor
  · rintro ⟨w, h, rfl⟩
    exact ⟨joukowski w, ⟨w, h, rfl⟩, (joukowskiImage_eq_panelPoint a b w).symm⟩
  · rintro ⟨_, ⟨w, h, rfl⟩, rfl⟩
    exact ⟨w, h, (joukowskiImage_eq_panelPoint a b w).symm⟩

end SqrtDiffusion.Predictor
