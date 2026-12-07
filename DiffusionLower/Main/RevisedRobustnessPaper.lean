import DiffusionLower.Main.RevisedIntrinsicPaper
import DiffusionLower.Main.RevisedTradeoffScalars

/-! Section 6.3's necessary price of robustness, with an actual sampler. -/
open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.RevisedPadding
noncomputable section

universe u

theorem robustness_paper :
    ∃ d₀ : ℕ, ∃ CScore CLip eps₀ cQuery : ℝ,
      1 ≤ d₀ ∧ 0 < CScore ∧ 1 ≤ CLip ∧ 0 < eps₀ ∧ 0 < cQuery ∧
      ∀ (d : ℕ) (D δ eps B C₀ : ℝ), (d₀:ℝ) ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 < eps → eps ≤ eps₀ → 0 < B → 1 ≤ C₀ →
        let c₀ := (Real.sqrt (2*C₀))⁻¹
        let esc := c₀*eps/B
        esc ≤ 1 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc)),
          intrinsicApproxScoreClass d D δ esc CLip ⊆ S → positiveTerminatesOn A μ S →
          positiveForwardKLOn A μ S ≤ ENNReal.ofReal (C₀*((c₀*eps)^2 + (B*esc)^2)) →
          ENNReal.ofReal (cQuery*c₀^2*D) ≤ positiveCountOn A μ S*ENNReal.ofReal (B^2) ∧
          (c₀^2/CScore)*paperAccuracyLog d δ eps ≤ B^2 := by
  obtain ⟨d₀,K,C,ε₀,c,hD₀,hK,hC,hε₀,hc,hLower⟩ := intrinsic_forward_paper
  refine ⟨d₀,K,C,min ε₀ (1/16),c,hD₀,hK,hC,lt_min hε₀ (by norm_num),hc,?_⟩
  intro d D δ eps B C₀ hDD hDd hδ hδ' he he' hB hC₀ c₀ esc hes Ω _ A μ _ S hS hTerm hRisk
  have hD₀' : (1:ℝ) ≤ (d₀:ℝ) := by exact_mod_cast hD₀
  have hD : 1 ≤ D := hD₀'.trans hDD
  have hC00 : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hcp : 0 < c₀ := inv_pos.mpr (Real.sqrt_pos.2 (mul_pos (by norm_num) hC00))
  have hx : B*esc = c₀*eps := by
    change B*(c₀*eps/B) = _
    field_simp
  have heq : C₀*((c₀*eps)^2 + (B*esc)^2) = eps^2 := by
    rw [hx,mul_pow]
    change C₀*(((Real.sqrt (2*C₀))⁻¹)^2*eps^2+
      ((Real.sqrt (2*C₀))⁻¹)^2*eps^2) = eps^2
    rw [inv_pow,Real.sq_sqrt (mul_nonneg (by norm_num) hC00.le)]
    field_simp
    ring
  rw [heq] at hRisk
  have hesc : 0 ≤ esc := div_nonneg (mul_nonneg hcp.le he.le) hB.le
  obtain ⟨hFeasible,hQuery⟩ := hLower d D δ esc eps hD hDd hδ hδ' hesc hes he (he'.trans (min_le_left _ _)) Ω A μ S hS hTerm hRisk
  have hQ := hQuery hDD
  have hq : ENNReal.ofReal (c*(D*(c₀*eps/B)^2/eps^2)) ≤ positiveCountOn A μ S :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((le_max_right (windowTerm D esc) _).trans (le_max_right 1 _)) hc.le)).trans hQ
  have hd' : (1:ℝ) ≤ d := hD.trans hDd
  have hd : 1 ≤ d := by exact_mod_cast hd'
  have hL : 0 < paperAccuracyLog d δ eps := by
    refine (Real.log_pos (show (1:ℝ) < eps⁻¹ from ?_)).trans_le
      (log_inv_eps_le_accuracyLog hd hδ hδ' he)
    rw [← one_div,lt_div_iff₀ he]
    have h16 : eps ≤ 1/16 := he'.trans (min_le_right _ _)
    linarith
  exact ⟨robustness_product hB he hq, robustness_amplification he hB hK hL hFeasible⟩

end
end DiffusionLower.RevisedPadding
