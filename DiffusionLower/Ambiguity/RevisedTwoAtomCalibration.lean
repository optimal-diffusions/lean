import DiffusionLower.Ambiguity.RevisedTwoAtomParameters

/-! Uniform quantitative calibration of the exact floor and Gaussian tail. -/

noncomputable section
namespace DiffusionLower.Ambiguity.Revised

def packingRarity (d : ℕ) (β δ : ℝ) : ℝ := Real.log (d/(β*δ))

theorem packingRarity_ge_log_inv {d : ℕ} (hd : 0 < d) {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log β⁻¹ ≤ packingRarity d β δ := by
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h := div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num)
    (mul_pos hβ hδ) (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ1 hβ.le)
  unfold packingRarity
  apply Real.log_le_log (inv_pos.mpr hβ)
  rw [inv_eq_one_div]
  exact h.trans (div_le_div_of_nonneg_right hdR (by positivity))

theorem packingRarity_ge_large {d : ℕ} (hd : 0 < d) {β δ : ℝ}
    (hβ : 0 < β) (hβcap : β ≤ betaCap) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1024 ≤ packingRarity d β δ := by
  apply le_trans _ (packingRarity_ge_log_inv hd hβ hδ hδ1)
  have h := Real.log_le_log hβ hβcap
  rw [betaCap,Real.log_exp] at h
  rw [Real.log_inv]
  linarith

theorem oddsLog_le_packingRarity {d : ℕ} (hd : 0 < d) {β δ : ℝ}
    (hβ : 0 < β) (hβcap : β ≤ betaCap) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    oddsLog β ≤ packingRarity d β δ := by
  refine le_trans ?_ (packingRarity_ge_log_inv hd hβ hδ hδ1)
  unfold oddsLog
  have hb := hβcap.trans betaCap_le_quarter
  apply Real.log_le_log (div_pos (by linarith) hβ)
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hβ.le

private theorem exp_quarter_ge_1024 {L : ℝ} (hL : 1024 ≤ L) :
    1024*L ≤ Real.exp (L/4) := by
  have hL0 : 0 ≤ L := by linarith
  have hSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) hL 2
  have hCub := mul_le_mul_of_nonneg_right hSq hL0
  have hExp := Real.pow_div_factorial_le_exp (x:=L/4) (by positivity) 3
  norm_num at hCub hExp
  nlinarith only [hCub,hExp,hL0]

theorem packing_positive_and_log_bound {d : ℕ} (hd : 0 < d) {β δ : ℝ}
    (hβ : 0 < β) (hβcap : β ≤ betaCap) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < atomCount d β δ ∧ packingRarity d β δ/4 ≤ Real.log (atomCount d β δ) := by
  let L := packingRarity d β δ
  let w := oddsLog β
  have hL : 1024 ≤ L := packingRarity_ge_large hd hβ hβcap hδ hδ1
  have hL0 : 0 ≤ L := by linarith
  have hw : 1 ≤ w := oddsLog_ge_one hβ hβcap
  have hwL : w ≤ L := oddsLog_le_packingRarity hd hβ hβcap hδ hδ1
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hE : Real.exp L = (d:ℝ)/(β*δ) := Real.exp_log (by positivity)
  have hHalf : Real.exp (L/2) = radius d β/(Real.sqrt δ) := by
    have h1 : Real.exp (L/2)^2 = (d:ℝ)/(β*δ) := by
      rw [← Real.exp_nat_mul (L/2) 2]
      norm_num
      rwa [show 2*(L/2)=L by ring]
    have h2 : (radius d β/Real.sqrt δ)^2 = (d:ℝ)/(β*δ) := by
      rw [div_pow,radius_sq hβ,Real.sq_sqrt hδ.le,div_div]
    have hr : 0 ≤ radius d β / Real.sqrt δ := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply (sq_eq_sq₀ (Real.exp_nonneg _) hr).mp
    exact h1.trans h2.symm
  have hCount : countReal d β δ = Real.exp (L/2)/(512*w) := by
    rw [hHalf]
    unfold countReal relativeWidth anchor
    dsimp [w]
    ring
  have hQu := exp_quarter_ge_1024 hL
  have hQ : 1 ≤ Real.exp (L/4) := Real.one_le_exp (div_nonneg hL0 (by norm_num))
  have hTerm : 2*Real.exp (L/4) ≤ countReal d β δ := by
    rw [hCount,le_div_iff₀ (by linarith : 0 < 512*w)]
    have h := mul_le_mul_of_nonneg_left (show 1024*w ≤ Real.exp (L/4) by linarith)
      (Real.exp_nonneg (L/4))
    have e : Real.exp (L/4)*Real.exp (L/4) = Real.exp (L/2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e] at h
    linarith only [h]
  have hFloor : countReal d β δ < (atomCount d β δ : ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hLower : Real.exp (L/4) ≤ (atomCount d β δ : ℝ) := by linarith
  have hN0 : 0 < (atomCount d β δ : ℝ) := (Real.exp_pos _).trans_le hLower
  refine ⟨by exact_mod_cast hN0,?_⟩
  have hh := Real.log_le_log (Real.exp_pos _) hLower
  rwa [Real.log_exp] at hh

theorem packing_separation_and_tail {d : ℕ} (hd : 0 < d) {β δ : ℝ}
    (hβ : 0 < β) (hβcap : β ≤ betaCap) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    12*Real.sqrt δ ≤ radius d β ∧ Real.exp (-((radius d β)^2)/(32*δ)) ≤ β := by
  let L := packingRarity d β δ
  have hL : 1024 ≤ L := packingRarity_ge_large hd hβ hβcap hδ hδ1
  have hL0 : 0 ≤ L := by linarith
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hE : Real.exp L = (d:ℝ)/(β*δ) := Real.exp_log (by positivity)
  have hExp := Real.pow_div_factorial_le_exp L hL0 2
  norm_num at hExp
  have hLX : 32*L ≤ Real.exp L := by
    have h := mul_le_mul_of_nonneg_right hL hL0
    nlinarith only [h,hExp,hL0]
  have hX : (144:ℝ) ≤ (d:ℝ)/(β*δ) := by rw [← hE]; linarith
  constructor
  · apply (sq_le_sq₀ (by positivity) (by unfold radius; positivity)).1
    rw [mul_pow,Real.sq_sqrt hδ.le,radius_sq hβ]
    have h := (le_div_iff₀ (mul_pos hβ hδ)).1 hX
    apply (le_div_iff₀ hβ).2
    nlinarith only [h]
  · have hD : (radius d β)^2/(32*δ) = Real.exp L/32 := by
      rw [radius_sq hβ,hE,div_div,div_div]
      ring
    rw [neg_div, hD]
    have hh : -(Real.exp L/32) ≤ Real.log β := by
      have hLog := packingRarity_ge_log_inv hd hβ hδ hδ1
      rw [Real.log_inv] at hLog
      change -Real.log β ≤ L at hLog
      linarith
    exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log hβ)

end DiffusionLower.Ambiguity.Revised
