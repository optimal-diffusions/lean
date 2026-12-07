import DiffusionLower.Dense.RevisedDimension
import DiffusionLower.Dense.RevisedMeanLoss
import DiffusionLower.Dense.RevisedCalibration
import DiffusionLower.Cloud.RevisedRecognitionGaussian

/-!
# One absolute dense family and its uniform exponential remainder

Every threshold depends on fixed absolute constants, never on the score
tolerance, the requested accuracy, or the terminal variance.
-/

open Filter
open scoped Topology

namespace DiffusionLower.Dense.Revised
noncomputable section

open Cloud.Revised (falseHitRate falseHitRate_pos)

def κ : ℝ := falseHitRate/2

theorem kappa_pos : 0 < κ := div_pos falseHitRate_pos (by norm_num)

theorem kappa_lt_falseHitRate : κ < falseHitRate := by
  unfold κ
  linarith [falseHitRate_pos]

def tailRate : ℝ := min (κ/32) (min (1/20) (falseHitRate-κ))

theorem tailRate_pos : 0 < tailRate := by
  exact lt_min (div_pos kappa_pos (by norm_num))
    (lt_min (by norm_num) (sub_pos.mpr kappa_lt_falseHitRate))

def tail (d : ℕ) : ℝ := 2*Real.exp (-tailRate*d)

theorem tail_pos (d : ℕ) : 0 < tail d := by unfold tail; positivity

theorem tail_le_small {d : ℕ} (h : Real.log 128 ≤ tailRate*(d:ℝ)) : tail d ≤ 1/64 := by
  unfold tail
  have hcap := Real.exp_le_exp.2 (show -tailRate*(d:ℝ) ≤ -Real.log 128 by linarith)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<128)] at hcap
  linarith

theorem false_hit_le_tail (d : ℕ) : 2*Real.exp (-(falseHitRate-κ)*(d:ℝ)) ≤ tail d := by
  unfold tail
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have h : tailRate ≤ falseHitRate-κ := (min_le_right _ _).trans (min_le_right _ _)
  nlinarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ d by positivity)]

theorem miss_le_tail (d : ℕ) : Real.exp (-(d:ℝ)/20) ≤ tail d := by
  have h : tailRate ≤ 1/20 := (min_le_right _ _).trans (min_le_left _ _)
  have he : Real.exp (-(d:ℝ)/20) ≤ Real.exp (-tailRate*(d:ℝ)) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ d by positivity)]
  exact he.trans (by unfold tail; nlinarith [Real.exp_pos (-tailRate*(d:ℝ))])

theorem cutoff_mass_le_tail {d : ℕ} (h : 8*Real.log 2 ≤ κ*(d:ℝ)) :
    (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ tail d := by
  apply (minimum_mass_le_exp kappa_pos h).trans
  have hR : tailRate ≤ κ/32 := min_le_left _ _
  have he : Real.exp (-(κ*(d:ℝ))/32) ≤ Real.exp (-tailRate*(d:ℝ)) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_right hR (show (0:ℝ) ≤ d by positivity)]
  exact he.trans (by unfold tail; nlinarith [Real.exp_pos (-tailRate*(d:ℝ))])

def cloudRatio : ℝ := 8*Real.log 2/κ

theorem cloudRatio_pos : 0 < cloudRatio := by
  exact div_pos (by positivity) kappa_pos

def A₀ : ℝ := 4*meanLossConstant*cloudRatio^2+1

theorem A₀_pos : 0 < A₀ := by
  unfold A₀
  positivity [meanLossConstant_pos]

theorem mean_budget_choice {d : ℕ} (h : 8*Real.log 2 ≤ κ*(d:ℝ)) :
    4*meanLossConstant*((d:ℝ)/(cloudCount κ d:ℝ))^2 ≤ A₀ := by
  have hR := dim_div_cloudCount_le kappa_pos h
  have hs := (sq_le_sq₀ (by positivity : (0:ℝ) ≤ (d:ℝ)/(cloudCount κ d:ℝ)) cloudRatio_pos.le).2 hR
  exact (mul_le_mul_of_nonneg_left hs (by have hh := meanLossConstant_pos; positivity)).trans
    (by dsimp [A₀]; linarith)

private theorem mass_sq_pow_le {β : ℝ} {M : ℕ}
    (hβ : (2:ℝ)^(-(M:ℝ)/4) ≤ β) :
    (2:ℝ)^((M:ℝ)/2) ≤ β^2*(2:ℝ)^M := by
  have hp : 0 ≤ (2:ℝ)^(-(M:ℝ)/4) := by positivity
  have hs := (sq_le_sq₀ hp (hp.trans hβ)).2 hβ
  calc
    _ = ((2:ℝ)^(-(M:ℝ)/4))^2*(2:ℝ)^M := by
      conv_rhs => rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_natCast (2:ℝ) M, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

theorem exists_dense_dimension_threshold :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      8*Real.log 2 ≤ κ*(d:ℝ) ∧ Real.log 128 ≤ tailRate*(d:ℝ) ∧
      16*(24*cloudRatio)^2*(d:ℝ)^2 ≤ A₀^2*Real.exp (κ*(d:ℝ)/16) := by
  let C := 16*(24*cloudRatio)^2
  have hC : 0 < C := by dsimp [C]; have hh := cloudRatio_pos; positivity
  have hb : 0 < κ/16 := div_pos kappa_pos (by norm_num)
  have he := (isLittleO_pow_exp_pos_mul_atTop 2 hb).bound (div_pos (sq_pos_of_pos A₀_pos) hC)
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually he
  obtain ⟨q, hq⟩ := Filter.eventually_atTop.mp hn
  obtain ⟨k,hk⟩ := exists_nat_ge (8*Real.log 2/κ)
  obtain ⟨r,hr⟩ := exists_nat_ge (Real.log 128/tailRate)
  let d₀ := max 1 (max q (max k r))
  refine ⟨d₀, le_max_left _ _, fun d hd => ?_⟩
  have hdq : q ≤ d := ((le_max_left q (max k r)).trans (le_max_right 1 _)).trans hd
  have hdk : k ≤ d := ((le_max_left k r).trans ((le_max_right q _).trans (le_max_right 1 _))).trans hd
  have hdr : r ≤ d := ((le_max_right k r).trans ((le_max_right q _).trans (le_max_right 1 _))).trans hd
  have hk' : (k:ℝ) ≤ (d:ℝ) := by exact_mod_cast hdk
  have hr' : (r:ℝ) ≤ (d:ℝ) := by exact_mod_cast hdr
  have hka := (div_le_iff₀ kappa_pos).1 (hk.trans hk')
  have hra := (div_le_iff₀ tailRate_pos).1 (hr.trans hr')
  refine ⟨by simpa only [mul_comm] using hka, by simpa only [mul_comm] using hra, ?_⟩
  have hs : (d:ℝ)^2 ≤ A₀^2/C * Real.exp (κ*(d:ℝ)/16) := by
    have hh := hq d hdq
    have harg : κ/16*(d:ℝ) = κ*(d:ℝ)/16 := by ring
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (d:ℝ)),
      abs_of_pos (Real.exp_pos _), harg] using hh
  have hh := mul_le_mul_of_nonneg_left hs hC.le
  change C * (d:ℝ)^2 ≤ _
  calc
    _ ≤ C * (A₀^2 / C * Real.exp (κ*(d:ℝ)/16)) := hh
    _ = _ := by field_simp

theorem variance_size_of_threshold {d : ℕ} {β : ℝ}
    (hd : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hsize : 16*(24*cloudRatio)^2*(d:ℝ)^2 ≤ A₀^2*Real.exp (κ*(d:ℝ)/16))
    (hβ : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) :
    16*(24*(d:ℝ)/(cloudCount κ d:ℝ))^2*(d:ℝ)^2 ≤
      A₀^2*β^2*(2:ℝ)^(cloudCount κ d) := by
  let M := cloudCount κ d
  have hR := dim_div_cloudCount_le kappa_pos hd
  have hmul := mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 24)
  have hs := (sq_le_sq₀ (by positivity : (0:ℝ) ≤ 24*((d:ℝ)/(M:ℝ)))
    (by have hh := cloudRatio_pos; positivity : (0:ℝ) ≤ 24*cloudRatio)).2 hmul
  have he : Real.exp (κ*(d:ℝ)/16) ≤ (2:ℝ)^((M:ℝ)/2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.2
    have hh := (div_le_iff₀ (by positivity : 0 < 8*Real.log 2)).1 (cloudCount_lower kappa_pos hd)
    change κ*(d:ℝ) ≤ (M:ℝ)*(8*Real.log 2) at hh
    nlinarith only [hh]
  calc
    _ ≤ 16*(24*cloudRatio)^2*(d:ℝ)^2 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 16))
        (sq_nonneg (d:ℝ))
      simpa only [← mul_div_assoc] using h
    _ ≤ _ := hsize
    _ ≤ A₀^2*(2:ℝ)^((M:ℝ)/2) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mass_sq_pow_le hβ) (sq_nonneg A₀)

end
end DiffusionLower.Dense.Revised
