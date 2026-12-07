import DiffusionLower.Main.RevisedRemainder

/-! Scalar matching and robustness comparisons for the revised tradeoff. -/
open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section

theorem matching_factor {D L Lsc X a : ℝ}
    (_hD : 0 ≤ D) (hL : 1 ≤ L) (hsc : 0 < Lsc) (ha : 0 ≤ a)
    (hmatch : min D Lsc ≤ L^a) :
    max (Real.sqrt D) X ≤
      L^(a/2) * max 1 (max (Real.sqrt (D/Lsc)) X) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hpow : 1 ≤ L^(a/2) := Real.one_le_rpow hL (div_nonneg ha (by norm_num))
  have hP0 : 0 ≤ L^(a/2) := zero_le_one.trans hpow
  have hR : 1 ≤ max 1 (max (Real.sqrt (D/Lsc)) X) := le_max_left _ _
  have hN : 0 ≤ max 1 (max (Real.sqrt (D/Lsc)) X) := zero_le_one.trans hR
  apply max_le
  · have h := Real.sqrt_le_sqrt hmatch
    have he : Real.sqrt (L^a) = L^(a/2) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hL0.le]
      congr 1
      ring
    rw [he] at h
    rcases le_total D Lsc with hDs | hDs
    · rw [min_eq_left hDs] at h
      exact h.trans (le_mul_of_one_le_right hP0 hR)
    · rw [min_eq_right hDs] at h
      calc
        _ = Real.sqrt Lsc * Real.sqrt (D/Lsc) := by
          rw [← Real.sqrt_mul hsc.le]
          congr 1
          field_simp
        _ ≤ _ := mul_le_mul h ((le_max_left _ X).trans (le_max_right 1 _))
          (Real.sqrt_nonneg _) hP0
  · calc
      X ≤ max 1 (max (Real.sqrt (D/Lsc)) X) :=
        (le_max_right _ _).trans (le_max_right _ _)
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hN

theorem robustness_product {q : ℝ≥0∞} {D B c c₀ eps : ℝ}
    (hB : 0 < B) (hε : 0 < eps)
    (hq : ENNReal.ofReal (c * (D*(c₀*eps/B)^2/eps^2)) ≤ q) :
    ENNReal.ofReal (c*c₀^2*D) ≤ q*ENNReal.ofReal (B^2) := by
  have h := mul_le_mul' hq (le_refl (ENNReal.ofReal (B^2)))
  rw [← ENNReal.ofReal_mul' (sq_nonneg B)] at h
  convert h using 2
  field_simp

theorem robustness_amplification {d : ℕ} {δ eps c₀ B K : ℝ}
    (he : 0 < eps) (hB : 0 < B) (hK : 0 < K)
    (hL : 0 < paperAccuracyLog d δ eps)
    (hscore : (c₀*eps/B)^2 ≤ K*eps^2/paperAccuracyLog d δ eps) :
    (c₀^2/K)*paperAccuracyLog d δ eps ≤ B^2 := by
  have he2 : 0 < eps^2 := sq_pos_of_pos he
  have hB2 : 0 < B^2 := sq_pos_of_pos hB
  have h1 : ((c₀^2*eps^2)/B^2) ≤ K*eps^2/paperAccuracyLog d δ eps := by
    simpa only [div_pow,mul_pow] using hscore
  have h2 := (div_le_div_iff₀ hB2 hL).1 h1
  have h3 : c₀^2*paperAccuracyLog d δ eps ≤ K*B^2 := by
    apply (le_of_mul_le_mul_right _ he2)
    convert h2 using 1 <;> ring
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hK).2 (by simpa only [mul_comm] using h3)

end
end DiffusionLower.RevisedPadding
