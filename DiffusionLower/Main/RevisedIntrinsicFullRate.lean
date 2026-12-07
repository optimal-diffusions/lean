import DiffusionLower.Main.RevisedIntrinsicQuery
import DiffusionLower.Main.RevisedRemainder
import DiffusionLower.Main.RevisedGaussianNecessity

/-! Remainder-free intrinsic query rates in the ranges of Theorem 6.1. -/
open MeasureTheory
open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section

theorem remove_rate {q : ℝ≥0∞} {F C W R X : ℝ} (hF : 1 ≤ F) (hC : 0 < C)
    (hx : X ≤ F*max 1 R)
    (hq : ENNReal.ofReal (C*max 1 (max W R)) ≤ q) :
    ENNReal.ofReal ((C/F)*max 1 (max W X)) ≤ q := by
  let t := max 1 (max W R)
  have ht : 1 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hft : t ≤ F*t := by
    have h := mul_le_mul_of_nonneg_right hF ht0
    simpa only [one_mul] using h
  have hr : max 1 R ≤ t := max_le ht ((le_max_right W R).trans (le_max_right 1 _))
  have hw : W ≤ t := (le_max_left W R).trans (le_max_right 1 _)
  have hc : max 1 (max W X) ≤ F*t := by
    apply max_le (ht.trans hft)
    exact max_le (hw.trans hft)
      (hx.trans (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hF)))
  apply (ENNReal.ofReal_le_ofReal ?_).trans hq
  apply (mul_le_mul_of_nonneg_left hc (div_nonneg hC.le (zero_le_one.trans hF))).trans_eq
  ring_nf
  field_simp [show F ≠ 0 by linarith]
  rfl

theorem undamped_mass_lt_two {D esc eps : ℝ} (hD : 0 ≤ D) (he : 0 < eps)
    (ht : intrinsicTail D ≤ eps^2) :
    D*esc^2/eps^2 ≤ 2*max 1 (massTerm D esc eps) := by
  have hp := sq_pos_of_pos he
  have hb : eps^2+intrinsicTail D ≤ 2*eps^2 := by linarith
  have hB : 0 < eps^2+intrinsicTail D := add_pos hp (intrinsicTail_pos _)
  have hu : D*esc^2/eps^2 ≤ 2*massTerm D esc eps := by
    unfold massTerm
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hp hB).2
    have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg hD (sq_nonneg esc))
    nlinarith
  exact hu.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

universe u

theorem intrinsic_query_both_kl_polynomial (a : ℝ) :
    ∃ D₀ C : ℝ, 1 ≤ D₀ ∧ 1 ≤ C ∧
      ∀ (d : ℕ) (D δ esc eps : ℝ), D₀ ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → D^(-a) ≤ esc → 0 < eps → eps ≤ 1/16 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := intrinsicBothScoresClass d D δ esc C
          positiveTerminatesOn A μ S →
          (positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) ∨
            positiveReverseKLOn A μ S ≤ ENNReal.ofReal (eps^2)) →
          ENNReal.ofReal ((intrinsicQueryConstant/2)*max 1
            (max (windowTerm D esc) (D*esc^2/eps^2))) ≤ positiveCountOn A μ S := by
  obtain ⟨d₀,C,hC,hd₀,hQ⟩ := intrinsic_query_both_kl
  obtain ⟨R,hR,hpoly⟩ := exists_poly_remainder_absorption a gaussianFeasibilityConstant
    gaussianFeasibilityConstant_pos
  have hdm : (1:ℝ) ≤ (d₀:ℝ) := by exact_mod_cast hd₀
  refine ⟨max d₀ R,C,hdm.trans (le_max_left _ _),hC,?_⟩
  intro d D δ esc eps hD hDd hδ hδ' he he' hepoly hp hp' Ω _ A μ _ S hterm hKL
  have hd : 0 < d := by
    have hdd : (1:ℝ) ≤ d := ((hdm.trans (le_max_left _ _)).trans hD).trans hDd
    exact_mod_cast hdd
  have hDmin : 1 ≤ D := (hR.trans (le_max_right _ _)).trans hD
  have hfeas := gaussian_score_necessity hd hδ hδ' hDmin hC ⟨he,he'⟩ hp.le A μ hKL
  have hTail := hpoly D esc eps ((le_max_right _ _).trans hD) hepoly hfeas
  have hQueryReal := hQ d D δ esc eps ((le_max_left _ _).trans hD) hDd hδ hδ'
    he he' hp hp' Ω A μ hterm hKL
  exact remove_rate (by norm_num : (1:ℝ) ≤ 2) intrinsicQueryConstant_pos
    (undamped_mass_lt_two ((by norm_num : (0:ℝ) ≤ 1).trans hDmin) hp hTail) hQueryReal

end
end DiffusionLower.RevisedPadding
