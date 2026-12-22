import DiffusionLower.CurrentManuscript.DenseSmallTime
import DiffusionLower.Dense.RevisedFixedParameters
import DiffusionLower.Dense.RevisedVisibility

/-! Absolute dimension calibration for the current dense construction.
The outer loss constant remains arbitrary above its fixed threshold. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace DiffusionLower.CurrentManuscript
open Dense.Revised

def currentDenseLossConstant : ℝ := meanLossConstant * cloudRatio^2

def currentDenseReplacementConstant : ℝ := 24*cloudRatio

theorem dense_cloudCount_le_quarter (d : ℕ) :
    (cloudCount κ d : ℝ) ≤ (d:ℝ)/4 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogLower : 1/2 < Real.log 2 := by
    have hh := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (1/2:ℝ) ≠ 1)
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.log_inv] at hh
    linarith
  have hκ : κ ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)
    unfold κ Cloud.Revised.falseHitRate
    linarith
  apply (cloudCount_upper kappa_pos.le d).trans
  apply (div_le_iff₀ (show 0 < 4*Real.log 2 by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_right hκ (show (0:ℝ) ≤ d by positivity)
  nlinarith

theorem exists_current_dense_dimension_threshold :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      8*Real.log 2 ≤ κ*(d:ℝ) ∧
      16*(24*cloudRatio)^2*(d:ℝ)^2 ≤ A₀^2*Real.exp (κ*(d:ℝ)/16) ∧
      128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ 1 := by
  obtain ⟨r, _, hr⟩ := exists_dense_dimension_threshold
  let a := 3*Real.log 2/16
  have ha : 0 < a := by dsimp only [a]; positivity
  have hh := (isLittleO_pow_exp_pos_mul_atTop 2 ha).bound (by norm_num : (0:ℝ) < 1/128)
  obtain ⟨q, hq⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hh)
  refine ⟨max 4 (max r q), le_max_left _ _, fun d hd => ?_⟩
  have hdr : r ≤ d := (le_max_left r q).trans ((le_max_right 4 _).trans hd)
  have hdq : q ≤ d := (le_max_right r q).trans ((le_max_right 4 _).trans hd)
  obtain ⟨hD, _, hsize⟩ := hr d hdr
  refine ⟨hD, hsize, ?_⟩
  have hs : (d:ℝ)^2 ≤ (1/128:ℝ)*Real.exp (a*d) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (d:ℝ)),
      abs_of_pos (Real.exp_pos _)] using hq d hdq
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : Real.exp (Real.log 2*(-3*(d:ℝ)/16)) = (Real.exp (a*d))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    dsimp only [a]
    ring
  rw [he, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr (by linarith)

theorem dense_mean_loss_calibrated {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ)) {β K t : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hK : 1 ≤ K) (ht : 0 < t) :
    (∫ C : Book d (cloudCount κ d), loss C β K t ∂bookLaw d (cloudCount κ d)) ≤
      currentDenseLossConstant*β^2*K/d := by
  have hM := cloudCount_pos kappa_pos hD
  have hMR : (0:ℝ) < cloudCount κ d := by exact_mod_cast hM
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hratio := dim_div_cloudCount_le kappa_pos hD
  have hs := (sq_le_sq₀ (by positivity) cloudRatio_pos.le).mpr hratio
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ meanLossConstant*β^2*K/d by
    positivity [meanLossConstant_pos])
  apply (mean_loss_le (M := cloudCount κ d) hd hβ hβ' hK ht).trans
  calc
    _ = (meanLossConstant*β^2*K/d) * ((d:ℝ)/(cloudCount κ d))^2 := by
      field_simp
    _ ≤ _ := hh
    _ = _ := by unfold currentDenseLossConstant; ring

theorem dense_replacement_calibrated {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ)) (C : Book d (cloudCount κ d))
    (ij : WordIndex (cloudCount κ d)) (y : Cloud.Revised.Word d) {β K t : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hK : 0 < K) (ht : 0 < t) :
    |loss (Function.update C ij y) β K t - loss C β K t| ≤
      currentDenseReplacementConstant*β/(Dense.cloudSize (cloudCount κ d) ij.1 : ℝ) := by
  have hM := cloudCount_pos kappa_pos hD
  have hh := mul_le_mul_of_nonneg_left (dim_div_cloudCount_le kappa_pos hD)
    (show (0:ℝ) ≤ 24 by norm_num)
  have hs := abs_loss_update_sub_le hd hM C ij y hβ hβ' hK ht
  simp only [one_mul] at hs
  apply hs.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hβ
  simpa only [currentDenseReplacementConstant, cloudRatio, mul_div_assoc] using hh

theorem dense_variance_calibrated {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ)) {β K t : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hK : 0 < K) (ht : 0 < t) :
    variance (fun C : Book d (cloudCount κ d) => loss C β K t) (bookLaw d (cloudCount κ d)) ≤
      currentDenseReplacementConstant^2*β^2/(2:ℝ)^(cloudCount κ d) := by
  apply (variance_loss_le hd (cloudCount_pos kappa_pos hD) hβ hβ' hK ht).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg β)
  apply (sq_le_sq₀ (by positivity) (by dsimp only [currentDenseReplacementConstant]; positivity [cloudRatio_pos])).mpr
  simpa only [currentDenseReplacementConstant, cloudRatio, mul_div_assoc] using
    mul_le_mul_of_nonneg_left (dim_div_cloudCount_le kappa_pos hD) (show (0:ℝ) ≤ 24 by norm_num)

theorem dense_gate_calibrated {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hsize : 16*(24*cloudRatio)^2*(d:ℝ)^2 ≤ A₀^2*Real.exp (κ*(d:ℝ)/16))
    {β K t A : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K)
    (ht : 0 < t) (hA : A₀ ≤ A) :
    bookLaw d (cloudCount κ d) {C | budget d A β K/2 < loss C β K t} ≤
      ENNReal.ofReal (1/K^2) := by
  have hAp : 0 < A := A₀_pos.trans_le hA
  apply loss_gate_event_le hd (cloudCount_pos kappa_pos hD) hβ hβ' hK ht hAp
    ((mean_budget_choice hD).trans hA)
  apply (variance_size_of_threshold hD hsize hβ0).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg β)
  exact (sq_le_sq₀ A₀_pos.le hAp.le).mpr hA

theorem one_le_dense_loss_threshold : 1 ≤ A₀ := by
  unfold A₀
  have hh : 0 ≤ 4*meanLossConstant*cloudRatio^2 := by positivity [meanLossConstant_pos]
  linarith

theorem dense_visibility_calibrated {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hsize : 16*(24*cloudRatio)^2*(d:ℝ)^2 ≤ A₀^2*Real.exp (κ*(d:ℝ)/16))
    {β K t A : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K)
    (ht : 0 < t) (hA : A₀ ≤ A) (x : Euc d) :
    bookLaw d (cloudCount κ d) {C | (t,x) ∈ revealingSet C β K (budget d A β K)} ≤
      ENNReal.ofReal (3/K) := by
  apply revealingSet_visibility hd (cloudCount_pos kappa_pos hD) hβ hβ' hK ht
    (A₀_pos.trans_le hA) ((mean_budget_choice hD).trans hA)
  apply (variance_size_of_threshold hD hsize hβ0).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg β)
  exact (sq_le_sq₀ A₀_pos.le (A₀_pos.trans_le hA).le).mpr hA

theorem dense_energy_calibrated {d : ℕ} (hd : 4 ≤ d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hdecay : 128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ 1)
    (C : Book d (cloudCount κ d)) {β K A : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K)
    (hA : A₀ ≤ A) :
    ∀ t, 0 < t → t * (∫ x,
      ‖oracle C β K (budget d A β K) t x - exactScore (prior C β) t x‖^2
      ∂smoothed (prior C β) t) ≤ 17*A*β^2*K/d := by
  have he := dense_oracle_energy_allTime hd (cloudCount_pos kappa_pos hD)
    (dense_cloudCount_le_quarter d) C hβ hβ' hβ0 hK (A₀_pos.trans_le hA)
    (hdecay.trans (one_le_dense_loss_threshold.trans hA))
  intro t ht
  exact (he t ht).trans_eq (by unfold budget; ring)

end DiffusionLower.CurrentManuscript
