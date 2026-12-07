import DiffusionLower.SquareRoot.WindowParameters
import DiffusionLower.Dense.Parameters

/-! # Scalar dimension and moderate/degenerate joins

These are purely real inequalities on the literal source floor, logarithmic
scale and sparse count. Actual Main supplies all probabilistic bounds.
-/

open scoped ENNReal
namespace DiffusionLower.SquareRoot
noncomputable section

def globalLogarithmicScale (D esc : ℝ) : ℝ := 1+Real.log (D/esc)

theorem globalLogarithmicScale_ge_one {D esc : ℝ} (hD : 1 ≤ D)
    (hesc : 0 < esc) (hesc1 : esc ≤ 1) : 1 ≤ globalLogarithmicScale D esc := by
  have := Real.log_nonneg ((le_div_iff₀ hesc).mpr (by linarith) : (1 : ℝ) ≤ D/esc)
  unfold globalLogarithmicScale
  linarith

theorem logarithmicScale_le_global {m : ℕ} {D esc : ℝ} (hm : 1 ≤ m)
    (hmD : (m : ℝ) ≤ D) (hesc : 0 < esc) :
    logarithmicScale m esc ≤ globalLogarithmicScale D esc := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  change 1+Real.log ((m : ℝ)/esc) ≤ 1+Real.log (D/esc)
  have hl := Real.log_le_log (div_pos hmpos hesc) (div_le_div_of_nonneg_right hmD hesc.le)
  linarith

theorem dimension_quotient_width_identity {m : ℕ} (hm : 1 ≤ m) {C L : ℝ}
    (hC : 0 < C) (hL : 0 < L) :
    (m : ℝ)/(4*(C*Real.sqrt (m*L))) = Real.sqrt (m/L)/(4*C) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hmpos).ne'
  have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  rw [Real.sqrt_mul hmpos.le, Real.sqrt_div hmpos.le]
  field_simp
  nlinarith [Real.sq_sqrt hmpos.le]

def moderateCountConstant (C : ℝ) : ℝ := Real.sqrt (Dense.dimensionScale/2)/(32*C)
def degenerateSizeBound (κ : ℝ) : ℝ := Real.sqrt (2/(κ*Dense.dimensionScale))

theorem moderateCountConstant_pos {C : ℝ} (hC : 0 < C) : 0 < moderateCountConstant C := by
  unfold moderateCountConstant
  have := Dense.dimensionScale_pos
  positivity

/-- The actual sparse count has the required square-root intrinsic scaling in
the moderate regime; its hypothesis is only a scalar bound on logarithms. -/
theorem moderate_count_comparison {D esc C : ℝ} (hD : Dense.dimensionThreshold ≤ D)
    (hesc : 0 < esc) (hesc1 : esc ≤ 1) (hC : 0 < C) :
    moderateCountConstant C * Real.sqrt (D/globalLogarithmicScale D esc) ≤
      (sizeCount (Dense.localDimension D) (windowWidth (Dense.localDimension D) esc C) : ℝ)/8 := by
  have hm := Dense.localDimension_pos_of_threshold hD
  have hDpos := Dense.dimension_pos_of_threshold hD
  have hmD := Dense.localDimension_le hDpos.le
  have hL := logarithmicScale_ge_one hm hesc hesc1
  have hLg := globalLogarithmicScale_ge_one (D := D) (by linarith [Dense.dimensionThreshold_ge_two]) hesc hesc1
  have hLm := logarithmicScale_le_global hm hmD hesc
  have hmpos : (0 : ℝ) < Dense.localDimension D := by exact_mod_cast (by omega : 0 < Dense.localDimension D)
  have hmlo := Dense.scaled_le_two_localDimension (Dense.dimensionThreshold_spec hD).1
  have hratio : (Dense.dimensionScale/2)*(D/globalLogarithmicScale D esc) ≤
      (Dense.localDimension D : ℝ)/logarithmicScale (Dense.localDimension D) esc := by
    calc
      _ = (Dense.dimensionScale*D/2)/globalLogarithmicScale D esc := by ring
      _ ≤ (Dense.localDimension D : ℝ)/globalLogarithmicScale D esc :=
        div_le_div_of_nonneg_right hmlo (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left hmpos.le (by linarith) hLm
  have hs := Real.sqrt_le_sqrt hratio
  rw [Real.sqrt_mul (div_nonneg Dense.dimensionScale_pos.le (by norm_num))] at hs
  have hk := quotient_lt_sizeCount (Dense.localDimension D)
    (windowWidth (Dense.localDimension D) esc C)
  rw [windowWidth, dimension_quotient_width_identity hm hC (by linarith)] at hk
  unfold moderateCountConstant
  have hdiv := div_le_div_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 32*C)
  have hk' : Real.sqrt ((Dense.localDimension D : ℝ)/logarithmicScale (Dense.localDimension D) esc)/(32*C) <
      (sizeCount (Dense.localDimension D) (windowWidth (Dense.localDimension D) esc C) : ℝ)/8 := by
    have hh := div_lt_div_of_pos_right hk (by norm_num : (0 : ℝ) < 8)
    dsimp only [windowWidth] at hh ⊢
    convert hh using 1
    ring
  calc
    Real.sqrt (Dense.dimensionScale/2)/(32*C) * Real.sqrt (D/globalLogarithmicScale D esc) =
        (Real.sqrt (Dense.dimensionScale/2)*Real.sqrt (D/globalLogarithmicScale D esc))/(32*C) := by ring
    _ ≤ _ := hdiv
    _ ≤ _ := hk'.le

/-- In the complementary regime, the requested square-root term is an
absolute constant and can be supplied by the actual first-query theorem. -/
theorem degenerate_dimension_comparison {D esc κ : ℝ} (hD : Dense.dimensionThreshold ≤ D)
    (hesc : 0 < esc) (hesc1 : esc ≤ 1) (hκ : 0 < κ)
    (hdeg : κ*(Dense.localDimension D : ℝ) < logarithmicScale (Dense.localDimension D) esc) :
    Real.sqrt (D/globalLogarithmicScale D esc) ≤ degenerateSizeBound κ := by
  have hDpos := Dense.dimension_pos_of_threshold hD
  have hm := Dense.localDimension_pos_of_threshold hD
  have hLg := globalLogarithmicScale_ge_one (D := D) (by linarith [Dense.dimensionThreshold_ge_two]) hesc hesc1
  have hLm := logarithmicScale_le_global hm (Dense.localDimension_le hDpos.le) hesc
  have hmlo := Dense.scaled_le_two_localDimension (Dense.dimensionThreshold_spec hD).1
  unfold degenerateSizeBound
  apply Real.sqrt_le_sqrt
  apply (div_le_iff₀ (by linarith : 0 < globalLogarithmicScale D esc)).mpr
  have hmul := mul_le_mul_of_nonneg_left hmlo hκ.le
  calc
    D ≤ (2*globalLogarithmicScale D esc)/(κ*Dense.dimensionScale) :=
      (le_div_iff₀ (mul_pos hκ Dense.dimensionScale_pos)).mpr (by nlinarith)
    _ = _ := by ring

end
end DiffusionLower.SquareRoot
