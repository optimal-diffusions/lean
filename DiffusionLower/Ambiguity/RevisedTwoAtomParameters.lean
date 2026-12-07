import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Literal (5.1)–(5.3) scales, with a comfortably small absolute beta cap. -/

noncomputable section
namespace DiffusionLower.Ambiguity.Revised

def targetRarity (d : ℕ) (δ eps : ℝ) : ℝ :=
  Real.log (d/(Real.sqrt δ*eps))

def betaCap : ℝ := Real.exp (-1024)

def radius (d : ℕ) (β : ℝ) : ℝ := Real.sqrt (d/β)

def anchor (d : ℕ) (β : ℝ) : ℝ := radius d β/2

def oddsLog (β : ℝ) : ℝ := Real.log ((1-β)/β)

def relativeWidth (β : ℝ) : ℝ := (32*oddsLog β)⁻¹

def blendTime (d : ℕ) (β : ℝ) : ℝ := (anchor d β)^2/(128*oddsLog β)

def countReal (d : ℕ) (β δ : ℝ) : ℝ :=
  relativeWidth β * anchor d β/(8*Real.sqrt δ)

def atomCount (d : ℕ) (β δ : ℝ) : ℕ := ⌊countReal d β δ⌋₊

def atomLocation (d : ℕ) (β δ : ℝ) (j : Fin (atomCount d β δ)) : ℝ :=
  anchor d β+8*((j:ℕ)+1)*Real.sqrt δ

theorem betaCap_pos : 0 < betaCap := Real.exp_pos _

theorem betaCap_le_quarter : betaCap ≤ 1/4 := by
  rw [betaCap,Real.exp_neg]
  conv_rhs => rw [one_div]
  apply inv_anti₀ (by norm_num)
  linarith [Real.add_one_le_exp (1024:ℝ)]

theorem oddsLog_ge_one {β : ℝ} (hβ : 0 < β) (hβcap : β ≤ betaCap) :
    1 ≤ oddsLog β := by
  have hb := hβcap.trans betaCap_le_quarter
  change 1 ≤ Real.log ((1-β)/β)
  apply (Real.le_log_iff_exp_le (div_pos (by linarith) hβ)).2
  have hb3 : (3:ℝ) ≤ (1-β)/β := (le_div_iff₀ hβ).2 (by linarith)
  exact ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286:ℝ) < 3)).le.trans hb3)

theorem relativeWidth_bounds {β : ℝ} (hβ : 0 < β) (hβcap : β ≤ betaCap) :
    0 < relativeWidth β ∧ relativeWidth β ≤ 1/32 := by
  have hℓ := oddsLog_ge_one hβ hβcap
  unfold relativeWidth
  exact ⟨by positivity,by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)⟩

theorem blendTime_pos {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (hβcap : β ≤ betaCap) : 0 < blendTime d β := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hℓ := oddsLog_ge_one hβ hβcap
  unfold blendTime anchor radius
  positivity

theorem radius_sq {d : ℕ} {β : ℝ} (hβ : 0 < β) : (radius d β)^2 = (d:ℝ)/β :=
  Real.sq_sqrt (by positivity)

theorem blendTime_eq_relative (d : ℕ) (β : ℝ) :
    blendTime d β = relativeWidth β * (anchor d β)^2 / 4 := by
  unfold blendTime relativeWidth
  ring

theorem location_in_window {d : ℕ} (hd : 0 < d) {β δ : ℝ} (hβ : 0 < β)
    (hβcap : β ≤ betaCap) (hδ : 0 < δ) (j : Fin (atomCount d β δ)) :
    atomLocation d β δ j ∈ Set.Icc (anchor d β) ((1+relativeWidth β)*anchor d β) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hr := (relativeWidth_bounds hβ hβcap).1
  have hA : 0 < anchor d β := by unfold anchor radius; positivity
  have hcnt : 0 ≤ countReal d β δ := by unfold countReal; positivity
  have hJNat : (j:ℕ)+1 ≤ atomCount d β δ := j.isLt
  have hJ : (j:ℝ)+1 ≤ countReal d β δ := by
    have hj : (j:ℝ)+1 ≤ (atomCount d β δ:ℝ) := by exact_mod_cast hJNat
    exact hj.trans (Nat.floor_le hcnt)
  change (j:ℝ)+1 ≤ (relativeWidth β*anchor d β)/(8*Real.sqrt δ) at hJ
  have hh := (le_div_iff₀ (show 0 < 8*Real.sqrt δ by positivity)).mp hJ
  refine ⟨?_,?_⟩
  · unfold atomLocation
    exact le_add_of_nonneg_right (by positivity)
  · unfold atomLocation
    nlinarith only [hh]

theorem location_secondMoment {d : ℕ} (hd : 0 < d) {β a : ℝ}
    (hβ : 0 < β) (hβcap : β ≤ betaCap)
    (ha : a ∈ Set.Icc (anchor d β) ((1+relativeWidth β)*anchor d β)) :
    β*a^2 ≤ d := by
  have hR : 0 ≤ radius d β := by unfold radius; positivity
  have hA : 0 ≤ anchor d β := by unfold anchor; positivity
  have ha0 : 0 ≤ a := hA.trans ha.1
  have hrr := (relativeWidth_bounds hβ hβcap).2
  have hb : a ≤ radius d β := by
    have h := ha.2.trans (mul_le_mul_of_nonneg_right
      (show (1:ℝ)+relativeWidth β ≤ 2 by linarith) hA)
    unfold anchor at h
    linarith only [h]
  apply (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha0 hR).2 hb) hβ.le).trans
  rw [radius_sq hβ, mul_comm β, div_mul_cancel₀ _ hβ.ne']

/-- The factor beta log²(odds) in the global regularity is absolutely bounded. -/
theorem beta_oddsLog_sq_le_four {β : ℝ} (hβ : 0 < β) (hβcap : β ≤ betaCap) :
    β*oddsLog β^2 ≤ 4 := by
  let r := Real.log β⁻¹
  have h1 : 0 ≤ oddsLog β := le_trans (by norm_num) (oddsLog_ge_one hβ hβcap)
  have h2 : oddsLog β ≤ r := by
    unfold oddsLog
    apply Real.log_le_log
    · have hb := hβcap.trans betaCap_le_quarter
      exact div_pos (by linarith) hβ
    · rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hβ.le
  have rnon : 0 ≤ r := h1.trans h2
  have hL : (r/2)^2 ≤ Real.exp r := by
    have h := (Real.add_one_le_exp (r/2))
    calc
      _ ≤ Real.exp (r/2)^2 :=
        (sq_le_sq₀ (by positivity) (Real.exp_nonneg _)).2 (by linarith)
      _ = _ := by rw [← Real.exp_nat_mul (r/2) 2]; norm_num; ring_nf
  have hRe : Real.exp r = β⁻¹ := Real.exp_log (inv_pos.mpr hβ)
  refine (mul_le_mul_of_nonneg_left ((sq_le_sq₀ h1 rnon).2 h2) hβ.le).trans ?_
  have h := mul_le_mul_of_nonneg_left hL hβ.le
  rw [hRe,mul_inv_cancel₀ hβ.ne'] at h
  nlinarith only [h]

end DiffusionLower.Ambiguity.Revised
