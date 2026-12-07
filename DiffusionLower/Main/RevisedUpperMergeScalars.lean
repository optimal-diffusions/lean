import DiffusionLower.Main.RevisedRemainder

/-! Numeric two-regime merge: an adaptive sampler with any fixed polylog
score gate and a KL backup at the feasibility gate. -/

open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section

def legacyMergeExponent (p t : ℝ) : ℝ := max t (2*p+3)

def legacyMergeConstant (g cA cB : ℝ) : ℝ := max cA (cB*(g⁻¹^2+1))

theorem legacy_two_regime_bound {q : ℝ≥0∞} {D L eps esc g p t cA cB : ℝ}
    (hD : 1 ≤ D) (hL : 1 ≤ L) (he : 0 < eps) (hsc : 0 ≤ esc)
    (hg : 0 < g) (hp : 0 ≤ p) (hA : 0 ≤ cA) (hB : 0 ≤ cB)
    (hAdaptive : esc ≤ g*eps/L^p →
      q ≤ ENNReal.ofReal (cA*L^t*max (Real.sqrt D) (D*esc^2/eps^2)))
    (hBackup : q ≤ ENNReal.ofReal (cB*(D+L)*L^2)) :
    q ≤ ENNReal.ofReal
      (legacyMergeConstant g cA cB*L^(legacyMergeExponent p t)*
        max (Real.sqrt D) (D*esc^2/eps^2)) := by
  let X := max (Real.sqrt D) (D*esc^2/eps^2)
  let P := legacyMergeExponent p t
  let C := legacyMergeConstant g cA cB
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsL : 0 < L^p := Real.rpow_pos_of_pos hL0 _
  have hX1 : 1 ≤ X := by
    apply le_max_of_le_left
    exact (Real.le_sqrt (by norm_num) (zero_le_one.trans hD)).2 (by norm_num; exact hD)
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  by_cases hsmall : esc ≤ g*eps/L^p
  · apply (hAdaptive hsmall).trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _))
      (Real.rpow_nonneg hL0.le _) hC) hX0
  · apply hBackup.trans
    apply ENNReal.ofReal_le_ofReal
    have hLarge := (div_lt_iff₀ hsL).1 (lt_of_not_ge hsmall)
    have hsq := (sq_le_sq₀ (mul_nonneg hg.le he.le) (mul_nonneg hsc hsL.le)).2 hLarge.le
    rw [mul_pow,mul_pow] at hsq
    have hID : D ≤ g⁻¹^2*L^(2*p)*(D*esc^2/eps^2) := by
      have hr : L^(2*p)=(L^p)^2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL0.le]
        congr 1
        norm_num
        ring
      rw [hr,inv_pow]
      have hgg := sq_pos_of_pos hg
      have hee := sq_pos_of_pos he
      field_simp [hgg.ne',hee.ne']
      have h := mul_le_mul_of_nonneg_right hsq (zero_le_one.trans hD)
      nlinarith
    have hx : D*esc^2/eps^2 ≤ X := le_max_right _ _
    have hD' : D ≤ g⁻¹^2*L^(P-2)*X := by
      have hP : 2*p ≤ P-2 := by
        have h := le_max_right t (2*p+3)
        change 2*p+3 ≤ P at h
        linarith
      apply hID.trans
      have hpow := Real.rpow_le_rpow_of_exponent_le hL hP
      have hc := mul_le_mul_of_nonneg_left hpow (sq_nonneg g⁻¹)
      exact mul_le_mul hc hx (by positivity [zero_le_one.trans hD]) (by positivity)
    have hL' : L ≤ L^(P-2)*X := by
      have hP : 1 ≤ P-2 := by
        have h := le_max_right t (2*p+3)
        change 2*p+3 ≤ P at h
        linarith
      have hpow := Real.rpow_le_rpow_of_exponent_le hL hP
      rw [Real.rpow_one] at hpow
      exact hpow.trans (le_mul_of_one_le_right (Real.rpow_nonneg hL0.le _) hX1)
    have hsum : D+L ≤ (g⁻¹^2+1)*L^(P-2)*X := by
      apply (add_le_add hD' hL').trans_eq
      ring
    calc
      cB*(D+L)*L^2 ≤ cB*((g⁻¹^2+1)*L^(P-2)*X)*L^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hB) (sq_nonneg L)
      _ = cB*(g⁻¹^2+1)*L^P*X := by
        have hpow : L^(P-2)*L^2 = L^P := by
          rw [← Real.rpow_natCast _ 2,← Real.rpow_add hL0]
          congr 1
          norm_num
        rw [← hpow]
        ring
      _ ≤ C*L^P*X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg hL0.le _)) hX0

theorem paperAccuracyLog_ge_one {d : ℕ} (hd : 1 ≤ d) {δ eps : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 < eps) (he' : eps ≤ 1/16) :
    1 ≤ paperAccuracyLog d δ eps := by
  have hh : (16:ℝ) ≤ eps⁻¹ := by
    rw [← one_div,le_div_iff₀ he]
    linarith
  have h := Real.log_le_log (Real.exp_pos (1:ℝ))
    ((Real.exp_one_lt_three.le.trans (by norm_num : (3:ℝ)≤16)).trans hh)
  rw [Real.log_exp] at h
  exact h.trans (log_inv_eps_le_accuracyLog hd hδ hδ' he)

theorem shifted_accuracy_log_le {d : ℕ} (hd : 1 ≤ d) {δ eps : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 < eps) (he' : eps ≤ 1/16) :
    1 + Real.log (2*d/(Real.sqrt δ*eps)) ≤ 3*paperAccuracyLog d δ eps := by
  have hh := paperAccuracyLog_ge_one hd hδ hδ' he he'
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0 < d from hd)
  have hpos : 0 < (d:ℝ)/(Real.sqrt δ*eps) :=
    div_pos hd0 (mul_pos (Real.sqrt_pos.2 hδ) he)
  rw [mul_div_assoc,Real.log_mul (by norm_num) hpos.ne']
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  unfold paperAccuracyLog at hh ⊢
  linarith

theorem gate_transfer_by_sqrt {L L' c eps esc : ℝ} (_hL : 0 < L) (hL' : 0 < L')
    (hc : 0 ≤ c) (he : 0 ≤ eps) (hcomp : L' ≤ 3*L)
    (hgate : esc ≤ (c/Real.sqrt 3)*eps/Real.sqrt L) :
    esc ≤ c*eps/Real.sqrt L' := by
  apply hgate.trans
  have heq : (c/Real.sqrt 3)*eps/Real.sqrt L = c*eps/(Real.sqrt 3*Real.sqrt L) := by
    rw [div_mul_eq_mul_div,div_div]
  have hs := Real.sqrt_le_sqrt hcomp
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at hs
  rw [heq]
  exact div_le_div_of_nonneg_left (mul_nonneg hc he) (Real.sqrt_pos.2 hL') hs

end
end DiffusionLower.RevisedPadding
