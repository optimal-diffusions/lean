import DiffusionLower.Revision20261203.PreprocessingSineApproxLip
import DiffusionLower.Revision20261203.PreprocessingSineCalibrated

/-! The one-read frequency-gated physical field has absolute spatial
Lipschitz constant 45/t. Both its score-vector comparisons and the
orthant crossings are evaluated on actual original positions. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1100000
variable {r k : ℕ}

theorem sineNativePayload_spatial_uniform
    {h t T L M B : ℝ} (hh : 0<h) (ht : 0<t) (hT : 0<T) (hL : 0≤L)
    (hM : 0≤M) (hB : 0≤B) (hWidth : ((r:ℝ)*L/h)*sqrt (2*T)≤1)
    (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (lo hi : ℝ) (X : SineBooks r k) (z z' : Euc r) (x x' : ℝ) :
    |sineNativePayloadApprox h T lo hi M B X t z x-
      sineNativePayloadApprox h T lo hi M B X t z' x'|≤
      (32/t)*‖z-z'‖+(12/t)*|x-x'| := by
  let U := ((r:ℝ)*L/h)
  let w := fun j : Orthant r => M*B^((X j).2:ℕ)
  let V := fun j : Orthant r => fun y u => sineNativeCorrection h T lo hi t y u j (X j).1 (w j)
  let C := (16/t)*‖z-z'‖+(6/t)*|x-x'|
  have hC : 0≤C := by unfold C; positivity
  by_cases hBad : 2*T≤t
  · have hOff : sineTimeGate T t=0 := by
      unfold sineTimeGate
      apply Dense.cutoff_of_le_one
      have H := (le_div_iff₀ hT).2 hBad
      linarith only [H]
    simp only [sineNativePayloadApprox,ite_eq_left ht,sineNativeCorrection,hOff,zero_mul,sub_self,abs_zero]
    unfold C at hC
    positivity
  have hRt : sqrt t≤sqrt (2*T) := sqrt_le_sqrt (le_of_lt (lt_of_not_ge hBad))
  have hA : U*sqrt t≤1 := (mul_le_mul_of_nonneg_left hRt (by unfold U; positivity)).trans hWidth
  have hCoef : 16*U/((1+t)*sqrt t)≤16/t := by
    have h0 : 0<sqrt t := sqrt_pos.2 ht
    apply (div_le_div_iff₀ (by positivity) ht).2
    have hS := sq_sqrt ht.le
    have hX := mul_le_mul_of_nonneg_right hA h0.le
    have hXt : U*t≤sqrt t := calc
      _ = U*(sqrt t)^2 := by rw [hS]
      _ = U*sqrt t*sqrt t := by ring
      _ ≤ _ := by simpa only [one_mul] using hX
    nlinarith only [hXt,mul_nonneg ht.le h0.le]
  have H (j : Orthant r) : |V j z x-V j z' x'|≤C :=
    (sineNativeCorrection_spatial_lipschitz hh ht hL (by unfold w; positivity) hχ T lo hi j _ z z' x x').trans
      (add_le_add (mul_le_mul_of_nonneg_right hCoef (norm_nonneg _)) le_rfl)
  have hZero (y : Euc r) (u : ℝ) {j : Orthant r} (hj : j≠trueOrthant y) : V j y u=0 := by
    unfold V sineNativeCorrection
    rw [sineWireGate_eq_zero_other hh ht.le y hj]
    ring
  let j := trueOrthant z
  let j' := trueOrthant z'
  change |(if 0<t then V j z x else 0)-(if 0<t then V j' z' x' else 0)|≤_
  rw [ite_eq_left ht,ite_eq_left ht]
  have h2 : |V j z x-V j' z' x'|≤2*C := by
    by_cases hJ : j=j'
    · rw [← hJ]
      exact (H j).trans (by linarith only [hC])
    · have h1 := H j
      have h2 := H j'
      rw [hZero z' x' hJ,sub_zero] at h1
      rw [hZero z x (Ne.symm hJ),zero_sub,abs_neg] at h2
      exact (abs_sub _ _).trans (by linarith only [h1,h2])
  exact h2.trans_eq (by unfold C; ring)

theorem sinePhysicalField_spatial_uniform
    {h t T L M B : ℝ} (hh : 0<h) (ht : 0<t) (hT : 0<T) (hL : 0≤L)
    (hM : 0≤M) (hB : 0≤B) (hWidth : ((r:ℝ)*L/h)*sqrt (2*T)≤1)
    (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (lo hi : ℝ) (X : SineBooks r k) (y y' : Euc (r+1)) :
    ‖sinePhysicalField h T lo hi M B X t y-sinePhysicalField h T lo hi M B X t y'‖≤
      (45/t)*‖y-y'‖ := by
  let a := physicalSineCoordinates y
  let a' := physicalSineCoordinates y'
  let f := fun y : Euc (r+1) =>
    sineNativePayloadApprox h T lo hi M B X t (physicalSineCoordinates y).1 (physicalSineCoordinates y).2
  have he : physicalSineCoordinates (y-y')=(a.1-a'.1,a.2-a'.2) := by
    simpa only [sub_eq_add_neg,neg_one_smul,neg_one_mul] using
      physicalSineCoordinates_add_smul (-1) y y'
  have hSq := physicalSineCoordinates_norm_sq (y-y')
  rw [he] at hSq
  have hz : ‖a.1-a'.1‖≤‖y-y'‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by nlinarith only [hSq,sq_nonneg (a.2-a'.2)])
  have hx : |a.2-a'.2|≤‖y-y'‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
    (by rw [sq_abs]; nlinarith only [hSq,sq_nonneg ‖a.1-a'.1‖])
  have HF : |f y-f y'|≤(44/t)*‖y-y'‖ := by
    refine (sineNativePayload_spatial_uniform hh ht hT hL hM hB hWidth hχ lo hi X a.1 a'.1 a.2 a'.2).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity : 0≤32/t))
      (mul_le_mul_of_nonneg_left hx (by positivity : 0≤12/t))).trans_eq (by ring)
  have hEmb (u : ℝ) : ‖sineScalarEmbed r u‖=|u| := by
    have hemb : physicalSineCoordinates (sineScalarEmbed r u)=(0,u) := by
      unfold physicalSineCoordinates
      rw [sineScalarEmbed_apply,physical_split_score_join]
      change ((0:Euc r),sineOneVector u 0)=(0,u)
      rw [sineOneVector_coord]
    have H := physicalSineCoordinates_norm_sq (sineScalarEmbed r u)
    rw [hemb] at H
    simp only [norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_add] at H
    apply le_antisymm
    · exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).1 (by rw [sq_abs]; exact H.le)
    · exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 (by rw [sq_abs]; exact H.ge)
  let s := -1/(1+t)
  have hs : |s|≤1/t := by
    unfold s
    rw [abs_div,abs_neg,abs_one,abs_of_pos (by positivity : 0<1+t)]
    exact one_div_le_one_div_of_le ht (by linarith)
  have hdec : sinePhysicalField h T lo hi M B X t y-sinePhysicalField h T lo hi M B X t y' =
      s • (y-y')+sineScalarEmbed r (f y-f y') := by
    change (s • y+sineScalarEmbed r (f y))-(s • y'+sineScalarEmbed r (f y'))=_
    rw [smul_sub,map_sub]
    abel
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,hEmb]
  exact (add_le_add (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) HF).trans_eq (by ring)

end
end DiffusionLower.Revision20261203
