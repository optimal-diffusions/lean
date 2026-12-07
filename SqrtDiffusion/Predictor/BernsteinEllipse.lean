import SqrtDiffusion.Predictor.ChebyshevCoefficients
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Affine Bernstein ellipses

The filled Bernstein ellipse `E_ρ(I)` of a real interval `I = [a, b]` is
`{ (a+b)/2 + (b-a)/2 * ((w + w⁻¹)/2) : w ∈ ℂ, 1 ≤ ‖w‖ ≤ ρ }`
(manuscript `eq:bernstein-ellipse`, Trefethen, *Approximation Theory and
Approximation Practice*, Chapter 8). It is described through the Joukowski map
`w ↦ (w + w⁻¹)/2` and the exact affine panel coordinate of
`SqrtDiffusion.Predictor.panelCoordinate`.

The key identity is `‖J w - 1‖ + ‖J w + 1‖ = ‖w‖ + ‖w‖⁻¹` for the Joukowski map `J`.
It shows that, for `ρ ≥ 1`, the filled ellipse is the set of points whose summed
distance to the foci `±1` is at most `ρ + ρ⁻¹`. Nesting in `ρ`, convexity, closedness
and the inclusion of the real interval then follow from this focal description.
-/

noncomputable section

namespace SqrtDiffusion.Predictor

/-- The Joukowski map `w ↦ (w + w⁻¹)/2`. -/
def joukowski (w : ℂ) : ℂ := (w + w⁻¹) / 2

@[simp]
theorem joukowski_inv (w : ℂ) : joukowski w⁻¹ = joukowski w := by
  simp [joukowski, add_comm]

/-- The filled Bernstein ellipse of `[-1, 1]`: the Joukowski image of the closed annulus
`1 ≤ ‖w‖ ≤ ρ`. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  joukowski '' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ ρ}

/-- The boundary ellipse of `[-1, 1]`: the Joukowski image of the circle `‖w‖ = ρ`. -/
def bernsteinEllipseBoundary (ρ : ℝ) : Set ℂ :=
  joukowski '' {w : ℂ | ‖w‖ = ρ}

/-- The affine map from the standard coordinate to the panel `[a, b]`:
`ζ ↦ (a + b)/2 + (b - a)/2 * ζ` (midpoint plus half-length times `ζ`). -/
def panelPoint (a b : ℝ) (ζ : ℂ) : ℂ := (a + b : ℝ) / 2 + (b - a : ℝ) / 2 * ζ

/-- The complex extension of the standard panel coordinate
`panelCoordinate a b u = 2 (u - a) / (b - a) - 1`. -/
def panelCoordinateC (a b : ℝ) (u : ℂ) : ℂ := 2 * (u - a) / (b - a : ℝ) - 1

theorem panelCoordinateC_panelPoint {a b : ℝ} (hab : a < b) (ζ : ℂ) :
    panelCoordinateC a b (panelPoint a b ζ) = ζ := by
  have hd : ((b - a : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hab).ne'
  unfold panelCoordinateC panelPoint
  push_cast at hd ⊢
  field_simp
  ring

theorem panelPoint_panelCoordinateC {a b : ℝ} (hab : a < b) (u : ℂ) :
    panelPoint a b (panelCoordinateC a b u) = u := by
  have hd : ((b - a : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hab).ne'
  unfold panelCoordinateC panelPoint
  push_cast at hd ⊢
  field_simp
  ring

/-- On real arguments the complex coordinate is the real coordinate of `panelCoordinate`. -/
theorem panelCoordinateC_ofReal (a b u : ℝ) :
    panelCoordinateC a b (u : ℂ) = (panelCoordinate a b u : ℂ) := by
  simp [panelCoordinateC, panelCoordinate]

/-- The filled Bernstein ellipse `E_ρ([a, b])` of the real interval `[a, b]`
(manuscript `eq:bernstein-ellipse`). -/
def panelEllipse (a b ρ : ℝ) : Set ℂ := panelPoint a b '' bernsteinEllipse ρ

theorem mem_panelEllipse_iff {a b : ℝ} (hab : a < b) (ρ : ℝ) (u : ℂ) :
    u ∈ panelEllipse a b ρ ↔ panelCoordinateC a b u ∈ bernsteinEllipse ρ := by
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rwa [panelCoordinateC_panelPoint hab]
  · intro h
    exact ⟨_, h, panelPoint_panelCoordinateC hab u⟩

/-! ### The focal identity -/

/-- `‖J w - 1‖ + ‖J w + 1‖ = ‖w‖ + ‖w‖⁻¹` for every nonzero `w`. -/
theorem norm_joukowski_sub_one_add_norm_add_one {w : ℂ} (hw : w ≠ 0) :
    ‖joukowski w - 1‖ + ‖joukowski w + 1‖ = ‖w‖ + ‖w‖⁻¹ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 : joukowski w - 1 = (w - 1) ^ 2 / (2 * w) := by
    unfold joukowski; field_simp; ring
  have h2 : joukowski w + 1 = (w + 1) ^ 2 / (2 * w) := by
    unfold joukowski; field_simp; ring
  have hpar := parallelogram_law_with_norm ℝ w (1 : ℂ)
  rw [h1, h2, norm_div, norm_div, norm_pow, norm_pow, norm_mul]
  simp only [norm_one, Complex.norm_ofNat] at hpar ⊢
  have : ‖w - 1‖ ^ 2 / (2 * ‖w‖) + ‖w + 1‖ ^ 2 / (2 * ‖w‖) = ‖w‖ + ‖w‖⁻¹ := by
    field_simp
    nlinarith [hpar]
  exact this

/-- Every complex number is the Joukowski image of a point outside the open unit disk. -/
theorem exists_joukowski_preimage (z : ℂ) : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ joukowski w = z := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = z ^ 2 - 1 :=
    ⟨_, Complex.cpow_nat_inv_pow (z ^ 2 - 1) two_ne_zero⟩
  have hprod : (z + s) * (z - s) = 1 := by
    have : (z + s) * (z - s) = z ^ 2 - s ^ 2 := by ring
    rw [this, hs]; ring
  have hne1 : z + s ≠ 0 := fun h => by simp [h] at hprod
  have hne2 : z - s ≠ 0 := fun h => by simp [h] at hprod
  have hinv : (z + s)⁻¹ = z - s := by
    rw [inv_eq_of_mul_eq_one_right hprod]
  have hJ : joukowski (z + s) = z := by
    rw [joukowski, hinv]; ring
  by_cases h : 1 ≤ ‖z + s‖
  · exact ⟨z + s, h, hJ⟩
  · refine ⟨(z + s)⁻¹, ?_, by rw [joukowski_inv, hJ]⟩
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hne1)).mpr (not_le.mp h).le

/-! ### Focal description, nesting, convexity -/

private theorem add_inv_le_add_inv {r ρ : ℝ} (hr : 1 ≤ r) (hrρ : r ≤ ρ) :
    r + r⁻¹ ≤ ρ + ρ⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hρ0 : 0 < ρ := by linarith
  rw [← sub_nonneg]
  have : ρ + ρ⁻¹ - (r + r⁻¹) = (ρ - r) * (r * ρ - 1) / (r * ρ) := by
    field_simp; ring
  rw [this]
  apply div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)

private theorem add_inv_lt_add_inv {r ρ : ℝ} (hρ : 1 ≤ ρ) (hrρ : ρ < r) :
    ρ + ρ⁻¹ < r + r⁻¹ := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  rw [← sub_pos]
  have : r + r⁻¹ - (ρ + ρ⁻¹) = (r - ρ) * (r * ρ - 1) / (r * ρ) := by
    field_simp; ring
  rw [this]
  apply div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)

/-- **Focal description.** For `ρ ≥ 1` the filled ellipse consists of the points whose
summed distance to the foci `±1` is at most `ρ + ρ⁻¹`. -/
theorem mem_bernsteinEllipse_iff {ρ : ℝ} (hρ : 1 ≤ ρ) (z : ℂ) :
    z ∈ bernsteinEllipse ρ ↔ ‖z - 1‖ + ‖z + 1‖ ≤ ρ + ρ⁻¹ := by
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    have hw : w ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [norm_joukowski_sub_one_add_norm_add_one hw]
    exact add_inv_le_add_inv h1 h2
  · intro h
    obtain ⟨w, hw1, rfl⟩ := exists_joukowski_preimage z
    have hw : w ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [norm_joukowski_sub_one_add_norm_add_one hw] at h
    refine ⟨w, ⟨hw1, ?_⟩, rfl⟩
    by_contra hlt
    exact absurd h (not_le.mpr (add_inv_lt_add_inv hρ (not_le.mp hlt)))

theorem bernsteinEllipse_eq_foci {ρ : ℝ} (hρ : 1 ≤ ρ) :
    bernsteinEllipse ρ = {z : ℂ | ‖z - 1‖ + ‖z + 1‖ ≤ ρ + ρ⁻¹} :=
  Set.ext fun z => mem_bernsteinEllipse_iff hρ z

/-- Points of the boundary ellipse have summed focal distance exactly `ρ + ρ⁻¹`. -/
theorem norm_sub_one_add_norm_add_one_of_mem_boundary {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∈ bernsteinEllipseBoundary ρ) : ‖z - 1‖ + ‖z + 1‖ = ρ + ρ⁻¹ := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact hρ)
  rw [norm_joukowski_sub_one_add_norm_add_one hw0, hw]

/-- The boundary ellipse lies in the filled ellipse. -/
theorem bernsteinEllipseBoundary_subset {ρ : ℝ} (hρ : 1 ≤ ρ) :
    bernsteinEllipseBoundary ρ ⊆ bernsteinEllipse ρ := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, ⟨hw.symm ▸ hρ, hw.le⟩, rfl⟩

/-- **Nesting in `ρ`.** -/
theorem bernsteinEllipse_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    bernsteinEllipse ρ ⊆ bernsteinEllipse ρ' :=
  Set.image_mono fun _ hw => ⟨hw.1, hw.2.trans h⟩

theorem panelEllipse_mono (a b : ℝ) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    panelEllipse a b ρ ⊆ panelEllipse a b ρ' :=
  Set.image_mono (bernsteinEllipse_mono h)

private theorem convex_foci (p q : ℂ) (c : ℝ) :
    Convex ℝ {u : ℂ | ‖u - p‖ + ‖u - q‖ ≤ c} := by
  intro x hx y hy s t hs ht hst
  have key : ∀ m : ℂ, ‖s • x + t • y - m‖ ≤ s * ‖x - m‖ + t * ‖y - m‖ := by
    intro m
    have : s • x + t • y - m = s • (x - m) + t • (y - m) := by
      calc s • x + t • y - m = s • x + t • y - (s + t) • m := by rw [hst, one_smul]
        _ = s • (x - m) + t • (y - m) := by simp only [add_smul, smul_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  show ‖s • x + t • y - p‖ + ‖s • x + t • y - q‖ ≤ c
  have hx' : ‖x - p‖ + ‖x - q‖ ≤ c := hx
  have hy' : ‖y - p‖ + ‖y - q‖ ≤ c := hy
  calc ‖s • x + t • y - p‖ + ‖s • x + t • y - q‖
      ≤ (s * ‖x - p‖ + t * ‖y - p‖) + (s * ‖x - q‖ + t * ‖y - q‖) :=
        add_le_add (key p) (key q)
    _ = s * (‖x - p‖ + ‖x - q‖) + t * (‖y - p‖ + ‖y - q‖) := by ring
    _ ≤ s * c + t * c := add_le_add (mul_le_mul_of_nonneg_left hx' hs)
        (mul_le_mul_of_nonneg_left hy' ht)
    _ = c := by rw [← add_mul, hst, one_mul]

/-- **Convexity** of the filled ellipse of `[-1, 1]`. -/
theorem convex_bernsteinEllipse {ρ : ℝ} (hρ : 1 ≤ ρ) : Convex ℝ (bernsteinEllipse ρ) := by
  rw [bernsteinEllipse_eq_foci hρ]
  have := convex_foci (1 : ℂ) (-1 : ℂ) (ρ + ρ⁻¹)
  simpa [sub_neg_eq_add] using this

/-- The filled ellipse of `[-1, 1]` is closed. -/
theorem isClosed_bernsteinEllipse {ρ : ℝ} (hρ : 1 ≤ ρ) : IsClosed (bernsteinEllipse ρ) := by
  rw [bernsteinEllipse_eq_foci hρ]
  exact isClosed_le (by fun_prop) continuous_const

/-- The focal description for the ellipse of `[a, b]`: the foci are the endpoints. -/
theorem mem_panelEllipse_iff_foci {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : 1 ≤ ρ) (u : ℂ) :
    u ∈ panelEllipse a b ρ ↔ ‖u - a‖ + ‖u - b‖ ≤ (b - a) * (ρ + ρ⁻¹) / 2 := by
  have hd : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hdC : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mem_panelEllipse_iff hab, mem_bernsteinEllipse_iff hρ]
  have h1 : panelCoordinateC a b u - 1 = 2 * (u - b) / (b - a : ℝ) := by
    unfold panelCoordinateC; push_cast at hdC ⊢; field_simp; ring
  have h2 : panelCoordinateC a b u + 1 = 2 * (u - a) / (b - a : ℝ) := by
    unfold panelCoordinateC; push_cast at hdC ⊢; field_simp; ring
  rw [h1, h2]
  simp only [norm_div, norm_mul, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg hd.le]
  constructor
  · intro h
    have : 2 * ‖u - b‖ / (b - a) + 2 * ‖u - a‖ / (b - a) ≤ ρ + ρ⁻¹ := h
    rw [← add_div, div_le_iff₀ hd] at this
    nlinarith
  · intro h
    show 2 * ‖u - b‖ / (b - a) + 2 * ‖u - a‖ / (b - a) ≤ ρ + ρ⁻¹
    rw [← add_div, div_le_iff₀ hd]
    nlinarith

theorem panelEllipse_eq_foci {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    panelEllipse a b ρ = {u : ℂ | ‖u - a‖ + ‖u - b‖ ≤ (b - a) * (ρ + ρ⁻¹) / 2} :=
  Set.ext fun u => mem_panelEllipse_iff_foci hab hρ u

/-- **Convexity** of the filled ellipse `E_ρ([a, b])`. -/
theorem convex_panelEllipse {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    Convex ℝ (panelEllipse a b ρ) := by
  rw [panelEllipse_eq_foci hab hρ]
  exact convex_foci (a : ℂ) (b : ℂ) _

/-- The filled ellipse `E_ρ([a, b])` is closed. -/
theorem isClosed_panelEllipse {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    IsClosed (panelEllipse a b ρ) := by
  rw [panelEllipse_eq_foci hab hρ]
  exact isClosed_le (by fun_prop) continuous_const

/-- **The real interval lies in its ellipse**: `[a, b] ⊆ E_ρ([a, b])` for `ρ ≥ 1`. -/
theorem ofReal_mem_panelEllipse {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : 1 ≤ ρ) {u : ℝ}
    (hu : u ∈ Set.Icc a b) : (u : ℂ) ∈ panelEllipse a b ρ := by
  rw [mem_panelEllipse_iff_foci hab hρ]
  have h1 : ‖(u : ℂ) - a‖ = u - a := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]
  have h2 : ‖(u : ℂ) - b‖ = b - u := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hu.2)]
    ring
  rw [h1, h2]
  have hρ0 : 0 < ρ := by linarith
  have : 2 ≤ ρ + ρ⁻¹ := by
    have : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
    have h' : 0 ≤ (ρ - 1) ^ 2 / ρ := by positivity
    linarith
  nlinarith [sub_pos.mpr hab]

/-- The ellipse transported to the standard coordinate `panelCoordinateC`. -/
theorem panelCoordinateC_mem_bernsteinEllipse {a b : ℝ} (hab : a < b) {ρ : ℝ} {u : ℂ}
    (hu : u ∈ panelEllipse a b ρ) : panelCoordinateC a b u ∈ bernsteinEllipse ρ :=
  (mem_panelEllipse_iff hab ρ u).mp hu

end SqrtDiffusion.Predictor
