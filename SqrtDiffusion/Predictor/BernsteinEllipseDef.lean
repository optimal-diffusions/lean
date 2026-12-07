import Mathlib.Analysis.Complex.Basic

/-!
# The Joukowski image of a circle: Bernstein ellipses of a real panel

Self-contained definition of the Bernstein ellipse `E_ρ([a, b])` of
`eq:bernstein-ellipse` in the manuscript. The Joukowski map is
`J(w) = (w + w⁻¹) / 2`. The panel `[a, b]` is the affine image
`(a + b) / 2 + (b - a) / 2 * ζ` of `[-1, 1]`, and

* `joukowskiEllipse a b ρ` is the image of the circle `‖w‖ = ρ`
  (the boundary curve of the Bernstein ellipse, with foci `a`, `b`);
* `joukowskiFilledEllipse a b ρ` is the image of the closed annulus
  `1 ≤ ‖w‖ ≤ ρ`, the closed filled ellipse `E_ρ([a, b])` of the manuscript.

Only the Joukowski symmetry `J(w⁻¹) = J(w)` and the inclusion of the real
panel are proved here. The names are deliberately distinct from any
`bernsteinEllipse` of other modules, so that a later bridge lemma identifying
the two descriptions is a one-line `Set.ext`.
-/

noncomputable section

namespace SqrtDiffusion.Predictor

/-- The Joukowski map `w ↦ (w + w⁻¹) / 2`. -/
def joukowskiMap (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- The Joukowski map transported affinely to the real panel `[a, b]`:
`(a + b) / 2 + (b - a) / 2 * J(w)`. -/
def joukowskiImage (a b : ℝ) (w : ℂ) : ℂ :=
  (((a + b) / 2 : ℝ) : ℂ) + (((b - a) / 2 : ℝ) : ℂ) * joukowskiMap w

/-- The boundary curve of the Bernstein ellipse: the image of the circle `‖w‖ = ρ`. -/
def joukowskiEllipse (a b ρ : ℝ) : Set ℂ :=
  {z | ∃ w : ℂ, ‖w‖ = ρ ∧ z = joukowskiImage a b w}

/-- The closed filled Bernstein ellipse `E_ρ([a, b])`: the image of `1 ≤ ‖w‖ ≤ ρ`. -/
def joukowskiFilledEllipse (a b ρ : ℝ) : Set ℂ :=
  {z | ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ ρ ∧ z = joukowskiImage a b w}

@[simp]
theorem joukowskiMap_inv (w : ℂ) : joukowskiMap w⁻¹ = joukowskiMap w := by
  simp [joukowskiMap, add_comm]

@[simp]
theorem joukowskiImage_inv (a b : ℝ) (w : ℂ) :
    joukowskiImage a b w⁻¹ = joukowskiImage a b w := by
  simp [joukowskiImage]

theorem joukowskiEllipse_subset_filled {a b ρ : ℝ} (hρ : 1 ≤ ρ) :
    joukowskiEllipse a b ρ ⊆ joukowskiFilledEllipse a b ρ := by
  rintro z ⟨w, hw, rfl⟩
  exact ⟨w, hw ▸ hρ, hw.le, rfl⟩

theorem joukowskiFilledEllipse_mono {a b ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    joukowskiFilledEllipse a b ρ ⊆ joukowskiFilledEllipse a b ρ' := by
  rintro z ⟨w, h1, h2, rfl⟩
  exact ⟨w, h1, h2.trans h, rfl⟩

/-- A point of the closed annulus `ρ⁻¹ ≤ ‖w‖ ≤ ρ` maps into the filled ellipse; the part
inside the unit circle is reflected by `w ↦ w⁻¹`. -/
theorem joukowskiImage_mem_filled {a b ρ : ℝ} {w : ℂ} (hρ : 1 ≤ ρ) (h1 : ρ⁻¹ ≤ ‖w‖)
    (h2 : ‖w‖ ≤ ρ) : joukowskiImage a b w ∈ joukowskiFilledEllipse a b ρ := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  by_cases h : 1 ≤ ‖w‖
  · exact ⟨w, h, h2, rfl⟩
  · have h := not_le.mp h
    have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (inv_pos.2 hρ0) h1
    refine ⟨w⁻¹, ?_, ?_, (joukowskiImage_inv a b w).symm⟩
    · rw [norm_inv]; exact (one_le_inv₀ hw0).2 h.le
    · rw [norm_inv]
      calc ‖w‖⁻¹ ≤ (ρ⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hρ0) h1
        _ = ρ := inv_inv ρ

/-- The unit circle is mapped onto the real panel: the point `x ∈ [-1, 1]` of the standard
panel corresponds to `w = x + i√(1 - x²)`. -/
theorem joukowskiMap_unit_circle {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ joukowskiMap w = (x : ℂ) := by
  have hs : (0 : ℝ) ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 :=
    Real.mul_self_sqrt hs
  have hn : x * x + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 := by
    rw [hsq]; ring
  have hnorm : ‖(⟨x, Real.sqrt (1 - x ^ 2)⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, hn, Real.sqrt_one]
  refine ⟨⟨x, Real.sqrt (1 - x ^ 2)⟩, hnorm, ?_⟩
  apply Complex.ext
  · simp [joukowskiMap, Complex.inv_re, Complex.normSq_mk, hn]
  · simp [joukowskiMap, Complex.inv_im, Complex.normSq_mk, hn]

/-- The real panel lies in the closed filled ellipse (for every `ρ ≥ 1`). -/
theorem real_mem_joukowskiFilledEllipse {a b ρ t : ℝ} (hab : a < b) (hρ : 1 ≤ ρ)
    (ht : t ∈ Set.Icc a b) : (t : ℂ) ∈ joukowskiFilledEllipse a b ρ := by
  have hba : 0 < b - a := sub_pos.2 hab
  set x : ℝ := (2 * t - a - b) / (b - a) with hxdef
  have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · rw [hxdef, le_div_iff₀ hba]; linarith [ht.1]
    · rw [hxdef, div_le_iff₀ hba]; linarith [ht.2]
  obtain ⟨w, hw, hJ⟩ := joukowskiMap_unit_circle hx
  refine ⟨w, hw.ge, hw.le.trans hρ, ?_⟩
  rw [joukowskiImage, hJ]
  have hne : (b - a : ℝ) ≠ 0 := ne_of_gt hba
  have : ((a + b) / 2 : ℝ) + (b - a) / 2 * x = t := by
    rw [hxdef]; field_simp; ring
  exact_mod_cast this.symm

end SqrtDiffusion.Predictor
