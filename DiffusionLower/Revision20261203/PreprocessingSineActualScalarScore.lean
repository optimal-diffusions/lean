import DiffusionLower.Revision20261203.PreprocessingSineActualOracle
import DiffusionLower.Revision20261203.PreprocessingSineBridgeTail

/-! Exact scalar score of the native smoothed density ratio, and its
comparison to the one-book low-variance formula. Bounds use the true
posterior bridge masses, not an independent surrogate likelihood. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2300000

variable {r k : ℕ}

def sineBridgeScalarRatio (h t : ℝ) (z : Euc r)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (x : ℝ) : ℝ :=
  1+(1/2:ℝ)*∑ j, physicalBridgeOrthantWeight h t j z*sineNativeValue (w j) (orthantSign (sg j)) t x

theorem sineBridgeScalarRatio_eq_actual {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (y : Euc (r+1)) :
    nativeDensityRatio (stdGaussian (Euc (r+1))) (physicalSinePrior h sg w) t y =
      sineBridgeScalarRatio h t (physicalSineCoordinates y).1 sg w (physicalSineCoordinates y).2 := by
  rw [physicalSine_nativeDensityRatio hh ht]
  simp only [sineBridgeScalarRatio,physicalSineCoordinates,sineNativeValue]

theorem sineBridgeWeight_nonneg (h t : ℝ) (j : Orthant r) (z : Euc r) :
    0≤physicalBridgeOrthantWeight h t j z := integral_nonneg fun _ => orthantMask_nonneg _ _ _

theorem sineNativeValue_abs_le_one {t : ℝ} (ht : 0<t)
    (w x : ℝ) (sg : Bool) : |sineNativeValue w (orthantSign sg) t x|≤1 := by
  have hSig : |orthantSign sg|=1 := by cases sg <;> simp [orthantSign]
  unfold sineNativeValue
  rw [abs_mul,abs_mul,hSig,one_mul,abs_of_pos (exp_pos _)]
  have hD : exp (-(t/(1+t))*w^2/2)≤1 := exp_le_one_iff.2
    (by
      have hh : 0≤(t/(1+t))*w^2 := by positivity
      linarith only [hh])
  exact (mul_le_of_le_one_right (exp_nonneg _) (abs_sin_le_one _)).trans hD

theorem sineBridgeScalarRatio_lower {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (z : Euc r) (sg : Orthant r → Bool) (w : Orthant r → ℝ) (x : ℝ) :
    1/2≤sineBridgeScalarRatio h t z sg w x := by
  have H :
      |∑ j, physicalBridgeOrthantWeight h t j z*sineNativeValue (w j) (orthantSign (sg j)) t x|≤1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun j _ => ?_)).trans (physicalBridgeOrthantWeights_sum_le hh ht z))
    rw [abs_mul,abs_of_nonneg (sineBridgeWeight_nonneg _ _ _ _)]
    exact mul_le_of_le_one_right (sineBridgeWeight_nonneg _ _ _ _) (sineNativeValue_abs_le_one ht _ _ _)
  unfold sineBridgeScalarRatio
  linarith only [(abs_le.1 H).1]

theorem sineNativeValue_hasDerivAt (w sig t x : ℝ) :
    HasDerivAt (sineNativeValue w sig t) (sineNativeSlope w sig t x) x := by
  have h := ((((hasDerivAt_id x).const_mul w).div_const (1+t)).sin).const_mul
    (sig*exp (-(t/(1+t))*w^2/2))
  convert h using 1
  · funext y
    simp [sineNativeValue]
  · unfold sineNativeSlope
    simp only [id_eq]
    ring

theorem native_sine_scalar_score_formula {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (z : Euc r) (sg : Orthant r → Bool) (w : Orthant r → ℝ) (x : ℝ) :
    HasDerivAt (fun y => log (sineBridgeScalarRatio h t z sg w y))
      ((∑ j, physicalBridgeOrthantWeight h t j z*sineNativeSlope (w j) (orthantSign (sg j)) t x)/
        (2+∑ j, physicalBridgeOrthantWeight h t j z*sineNativeValue (w j) (orthantSign (sg j)) t x)) x := by
  let u := fun j : Orthant r => physicalBridgeOrthantWeight h t j z
  let a := fun j : Orthant r => sineNativeValue (w j) (orthantSign (sg j)) t
  let b := fun j : Orthant r => sineNativeSlope (w j) (orthantSign (sg j)) t x
  have hf : HasDerivAt (fun y => ∑ j, u j*a j y) (∑ j, u j*b j) x :=
    HasDerivAt.fun_sum (fun j _ => (sineNativeValue_hasDerivAt (w j) (orthantSign (sg j)) t x).const_mul (u j))
  have h := (((hf.const_mul (1/2:ℝ)).const_add 1).log
    (ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (sineBridgeScalarRatio_lower hh ht z sg w x))))
  convert h using 1
  · rfl
  change (∑ j, u j*b j)/(2+∑ j, u j*a j x) =
    (1/2:ℝ)*(∑ j, u j*b j)/(1+(1/2:ℝ)*∑ j, u j*a j x)
  have hDen : 0<2+∑ j, u j*a j x := by
    have hl := sineBridgeScalarRatio_lower hh ht z sg w x
    change 1/2≤1+(1/2:ℝ)*∑ j, u j*a j x at hl
    linarith
  field_simp [hDen.ne']

end
end DiffusionLower.Revision20261203
