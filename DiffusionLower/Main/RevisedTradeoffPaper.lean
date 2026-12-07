import DiffusionLower.Main.RevisedIntrinsicPaper
import DiffusionLower.Main.RevisedOptimalUpper
import DiffusionLower.Main.RevisedTradeoffScalars

/-! Revised Corollary 6.2 on the literal positive-query optimum. -/
open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.RevisedPadding
noncomputable section

theorem positive_query_tradeoff_paper :
    ∃ d₀ : ℕ, ∃ cLower cGate CUpper eps₀ ell : ℝ,
      2 ≤ d₀ ∧ 0 < cLower ∧ 0 < cGate ∧ 0 < CUpper ∧ 0 < eps₀ ∧ 0 < ell ∧
      ∀ (d : ℕ) (D δ esc eps : ℝ), (d₀:ℝ) ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 < esc → 0 < eps → eps ≤ eps₀ →
        esc ≤ cGate*eps/Real.sqrt (paperAccuracyLog d δ eps) →
        let S : Set (Input d D δ esc) := Set.univ
        ENNReal.ofReal (cLower*max 1 (max (windowTerm D esc) (D*esc^2/eps^2))) ≤
          positiveForwardOptimalCount.{0} S eps ∧
        positiveForwardOptimalCount.{0} S eps ≤ ENNReal.ofReal
          (CUpper*(paperAccuracyLog d δ eps)^ell*max (Real.sqrt D) (D*esc^2/eps^2)) := by
  obtain ⟨d₁,K,C,η,c,hD₁,hK,hC,hη,hc,hq⟩ := intrinsic_forward_paper.{0}
  obtain ⟨g,B,p,ε₁,hg,hB,hp,hε₁,hup⟩ := positive_forward_optimal_upper_paper
  let d₀ := max 2 d₁
  let g₀ := min g 1
  let eps₀ := min (1/16) (min η ε₁)
  refine ⟨d₀,c,g₀,B,eps₀,p,le_max_left _ _,hc,lt_min hg zero_lt_one,hB,
    lt_min (by norm_num) (lt_min hη hε₁),hp,?_⟩
  intro d D δ esc eps hD hDd hδ hδ' he heps heps' hgate S
  have hsmall : eps ≤ 1/16 := heps'.trans (min_le_left _ _)
  have hD2 : 2 ≤ D := by
    have h : (2:ℝ) ≤ (d₀:ℝ) := by
      exact_mod_cast (show 2 ≤ d₀ from le_max_left _ _)
    exact h.trans hD
  have hD1 : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2).trans hD2
  have hdR : (1:ℝ) ≤ d := hD1.trans hDd
  have hh : 1 ≤ d := by exact_mod_cast hdR
  have hL := paperAccuracyLog_ge_one hh hδ hδ' heps hsmall
  have hsL : 1 ≤ Real.sqrt (paperAccuracyLog d δ eps) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have he1 : esc ≤ 1 := by
    apply hgate.trans
    apply (div_le_iff₀ (zero_lt_one.trans_le hsL)).2
    rw [one_mul]
    have hnum : g₀*eps ≤ eps := by
      exact (mul_le_mul_of_nonneg_right (min_le_right g (1:ℝ)) heps.le).trans_eq (one_mul _)
    exact hnum.trans (hsmall.trans ((show (1:ℝ)/16≤1 by norm_num).trans hsL))
  constructor
  · apply le_positiveForwardOptimalCount
    intro Ω _ A μ _ hterm hKL
    have hD' : (d₁:ℝ) ≤ D := (Nat.cast_le.mpr (le_max_right _ _)).trans hD
    exact (hq d D δ esc eps hD1 hDd hδ hδ' he.le he1 heps
      (heps'.trans ((min_le_right _ _).trans (min_le_left _ _))) Ω A μ S
      (Set.subset_univ _) hterm hKL).2 hD'
  · apply hup d D δ esc eps hD2 hDd hδ hδ' he.le heps
      (heps'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact hgate.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) heps.le) (zero_le_one.trans hsL))

end
end DiffusionLower.RevisedPadding
