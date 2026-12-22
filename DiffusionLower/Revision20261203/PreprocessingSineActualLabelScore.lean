import DiffusionLower.Revision20261203.PreprocessingSineLabelLipschitz
import DiffusionLower.Revision20261203.PreprocessingSineLateScalar

/-! Bound the missing label derivative of the actual native log density
ratio using its true Gaussian-bridge weights; the number of orthants
does not enter. Low- and high-variance estimates have the precise
scale used by the manuscript. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000
variable {r : ℕ}

theorem abs_log_sub_of_half_lower {x y : ℝ} (hx : 1/2≤x) (hy : 1/2≤y) :
    |log x-log y|≤2*|x-y| := by
  change ‖log x-log y‖≤(2:ℝ)*‖x-y‖
  refine (convex_Ici (1/2:ℝ)).norm_image_sub_le_of_norm_deriv_le (fun z hz => ?_)
    (fun z hz => ?_) hy hx
  · exact (hasDerivAt_log (by linarith only [show 1/2≤z from hz])).differentiableAt
  · rw [(hasDerivAt_log (by linarith only [show 1/2≤z from hz])).deriv,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (by linarith only [show 1/2≤z from hz]))]
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (by linarith only [show 1/2≤z from hz])).2 (by linarith only [show 1/2≤z from hz])

theorem native_sine_actual_label_fderiv_bound {h t L R : ℝ}
    (hh : 0<h) (ht : 0<t) (hL : 0≤L) (hR : 0≤R)
    (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (x : ℝ)
    (hw : ∀ j, |sineNativeValue (w j) (orthantSign (sg j)) t x|≤R) (z : Euc r) :
    ‖fderiv ℝ (fun p => log (sineBridgeScalarRatio h t p sg w x)) z‖≤
      2*((r:ℝ)*L/h)*R/(1+t) := by
  let F : Euc r → ℝ := fun p => sineBridgeScalarRatio h t p sg w x
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [] with p
  change |log (F p)-log (F z)|≤_
  refine (abs_log_sub_of_half_lower (sineBridgeScalarRatio_lower hh ht p sg w x)
    (sineBridgeScalarRatio_lower hh ht z sg w x)).trans ?_
  have hl := actual_sine_bridge_weighted_label_bound hh ht hL hR hχ
    (fun j => sineNativeValue (w j) (orthantSign (sg j)) t x) hw p z
  unfold sineBridgeScalarRatio
  rw [show (1+(1/2:ℝ)*∑ j, physicalBridgeOrthantWeight h t j p*sineNativeValue (w j) (orthantSign (sg j)) t x)-
      (1+(1/2:ℝ)*∑ j, physicalBridgeOrthantWeight h t j z*sineNativeValue (w j) (orthantSign (sg j)) t x)=
    (1/2:ℝ)*((∑ j, physicalBridgeOrthantWeight h t j p*sineNativeValue (w j) (orthantSign (sg j)) t x)-
      (∑ j, physicalBridgeOrthantWeight h t j z*sineNativeValue (w j) (orthantSign (sg j)) t x)) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have h := mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤2*(1/2))
  convert h using 1 <;> ring

theorem native_sine_actual_label_normalized_early {h t T L : ℝ}
    (hh : 0<h) (ht : 0<t) (hL : 0≤L) (htT : t≤T)
    (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (x : ℝ) (z : Euc r) :
    sqrt t*‖fderiv ℝ (fun p => log (sineBridgeScalarRatio h t p sg w x)) z‖≤
      2*((r:ℝ)*L/h)*sqrt T := by
  have H := native_sine_actual_label_fderiv_bound hh ht hL zero_le_one hχ sg w x
    (fun i => sineNativeValue_abs_le_one ht _ _ _) z
  have hC : 0≤2*((r:ℝ)*L/h) := by positivity
  refine (mul_le_mul_of_nonneg_left H (sqrt_nonneg t)).trans ?_
  rw [mul_one,show sqrt t*(2*((r:ℝ)*L/h)/(1+t))=2*((r:ℝ)*L/h)*(sqrt t/(1+t)) by ring]
  exact mul_le_mul_of_nonneg_left
    ((div_le_self (sqrt_nonneg _) (by linarith only [ht])).trans (sqrt_le_sqrt htT)) hC

theorem native_sine_actual_label_normalized_late {h t T L M : ℝ}
    (hh : 0<h) (hT : 0<T) (hT1 : T≤1) (hTt : T≤t) (hL : 0≤L) (hM : 0≤M)
    (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (hw : ∀ j, M≤w j) (x : ℝ) (z : Euc r) :
    sqrt t*‖fderiv ℝ (fun p => log (sineBridgeScalarRatio h t p sg w x)) z‖≤
      2*((r:ℝ)*L/h)*exp (-T*M^2/4) := by
  have ht := hT.trans_le hTt
  let E := exp (-T*M^2/4)
  have hS : T/2≤t/(1+t) := by
    have h := mul_le_mul_of_nonneg_right hT1 ht.le
    apply (le_div_iff₀ (by positivity : 0<1+t)).2
    nlinarith only [h,hTt]
  have hE (j : Orthant r) : |sineNativeValue (w j) (orthantSign (sg j)) t x|≤E := by
    have hSig : |orthantSign (sg j)|=1 := by cases sg j <;> simp [orthantSign]
    unfold sineNativeValue
    rw [abs_mul,abs_mul,hSig,one_mul,abs_of_nonneg (exp_nonneg _)]
    apply (mul_le_of_le_one_right (exp_nonneg _) (abs_sin_le_one _)).trans
    apply exp_le_exp.2
    have H := mul_le_mul hS ((sq_le_sq₀ hM (hM.trans (hw j))).2 (hw j)) (sq_nonneg M)
      (by positivity : 0≤t/(1+t))
    linarith only [H]
  have H := native_sine_actual_label_fderiv_bound hh ht hL (exp_nonneg _) hχ sg w x hE z
  have hC : 0≤2*((r:ℝ)*L/h)*E := by unfold E; positivity
  refine (mul_le_mul_of_nonneg_left H (sqrt_nonneg t)).trans ?_
  rw [show sqrt t*(2*((r:ℝ)*L/h)*E/(1+t))=2*((r:ℝ)*L/h)*E*(sqrt t/(1+t)) by ring]
  apply mul_le_of_le_one_right hC
  apply (div_le_one (by positivity)).2
  have H₀ := sq_sqrt ht.le
  nlinarith only [H₀,sq_nonneg (sqrt t-1/2)]
end
end DiffusionLower.Revision20261203
