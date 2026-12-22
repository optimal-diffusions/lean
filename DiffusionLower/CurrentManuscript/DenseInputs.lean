import DiffusionLower.CurrentManuscript.DenseKnownSize
import DiffusionLower.CurrentManuscript.Inputs

/-! Literal dense inputs with the current all-positive-time score promise. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript
open Dense.Revised

def boundedL2Input {d : ℕ} (hd : 1 ≤ d) {esc : ℝ}
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν] (s : Field d)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt d) (hMeas : Measurable s.onQueries)
    (hRisk : ∀ t, 0 < t → ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (‖s t x-exactScore ν t x‖^2) ∂smoothed ν t) ≤
        ENNReal.ofReal (esc^2)) : Input d d 1 esc where
  prior := ν
  field := s
  prior_ok := {
    isProbability := inferInstance
    second_moment := by
      have hsq : ∀ᵐ y ∂ν, ‖y‖^2 ≤ (d:ℝ) := by
        filter_upwards [hν] with y hy
        simpa only [Real.sq_sqrt (Nat.cast_nonneg d)] using
          (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hy
      calc
        _ ≤ ∫⁻ _ : Euc d, ENNReal.ofReal (d:ℝ) ∂ν :=
          lintegral_mono_ae (hsq.mono fun _ h => ENNReal.ofReal_le_ofReal h)
        _ = _ := by simp
    intrinsic := SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd _ _ }
  field_ok := ⟨hMeas, fun t ht => hRisk t (by linarith)⟩

theorem dense_allTime_scoreRisk {d : ℕ} (hd : 4 ≤ d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hdecay : 128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ 1)
    (C : Book d (cloudCount κ d)) {β K A esc : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K)
    (hA : A₀ ≤ A) (hScore : 17*A*β^2*K/d ≤ esc^2) :
    ∀ t, 0 < t → ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal
        (‖oracle C β K (budget d A β K) t x-exactScore (prior C β) t x‖^2)
        ∂smoothed (prior C β) t) ≤ ENNReal.ofReal (esc^2) := by
  intro t ht
  rw [Cloud.Revised.normalized_lintegral_error_eq _ _ ht.le
    (integrable_oracle_error (by omega) (cloudCount_pos kappa_pos hD) C
      hβ.le hβ' (zero_lt_one.trans_le hK) ht _)]
  exact ENNReal.ofReal_le_ofReal
    ((dense_energy_calibrated hd hD hdecay C hβ hβ' hβ0 hK hA t ht).trans hScore)

def currentDenseInput {d : ℕ} (hd : 4 ≤ d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hdecay : 128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ 1)
    (C : Book d (cloudCount κ d)) {β K A esc : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K)
    (hA : A₀ ≤ A) (hScore : 17*A*β^2*K/d ≤ esc^2) : Input d d 1 esc := by
  let := isProbabilityMeasure_prior (by omega) (cloudCount_pos kappa_pos hD) C hβ.le (by linarith)
  exact boundedL2Input (by omega) (prior C β) (oracle C β K (budget d A β K))
    (ae_norm_prior_le C β)
    ((measurable_oracle (by omega) (cloudCount_pos kappa_pos hD) hβ.le hβ' K
      (budget d A β K)).comp (measurable_const.prodMk measurable_id))
    (dense_allTime_scoreRisk hd hD hdecay C hβ hβ' hβ0 hK hA hScore)

theorem currentDenseInput_allTime {d : ℕ} (hd : 4 ≤ d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hdecay : 128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ 1)
    (C : Book d (cloudCount κ d)) {β K A esc : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K)
    (hA : A₀ ≤ A) (hScore : 17*A*β^2*K/d ≤ esc^2) :
    AllTimeScoreError (currentDenseInput hd hD hdecay C hβ hβ' hβ0 hK hA hScore) :=
  dense_allTime_scoreRisk hd hD hdecay C hβ hβ' hβ0 hK hA hScore

def currentDenseSpatialConstant : ℝ := 5+correctionDerivativeConstant

theorem currentDenseInput_both {d : ℕ} (hd : 4 ≤ d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hdecay : 128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ 1)
    (C : Book d (cloudCount κ d)) {β K A esc L : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K)
    (hA : A₀ ≤ A) (hScore : 17*A*β^2*K/d ≤ esc^2)
    (hL : currentDenseSpatialConstant ≤ L) :
    currentDenseInput hd hD hdecay C hβ hβ' hβ0 hK hA hScore ∈
      allTimeBothScoresClass d d 1 esc L := by
  refine ⟨currentDenseInput_allTime hd hD hdecay C hβ hβ' hβ0 hK hA hScore, ?_⟩
  intro t ht x y
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hpos := correctionDerivativeConstant_pos
  have hL1 : 1 ≤ L := by unfold currentDenseSpatialConstant at hL; linarith
  have hb (b : ℝ) (hbc : b ≤ L) :
      t⁻¹+b*d/t^2 ≤ L*((d:ℝ)/t+(d:ℝ)*1/t^2) := by
    have h1 : t⁻¹ ≤ L*d/t := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) ht.le
    have h2 : b*d/t^2 ≤ L*d/t^2 := by gcongr
    calc
      _ ≤ L*d/t+L*d/t^2 := add_le_add h1 h2
      _ = _ := by ring
  let := isProbabilityMeasure_prior (by omega) (cloudCount_pos kappa_pos hD) C hβ.le (by linarith)
  have htrue := norm_sub_exactPhysicalScore_le (prior C β) (Real.sqrt_nonneg _) ht
    (ae_norm_prior_le C β) x y
  rw [Real.sq_sqrt (Nat.cast_nonneg d)] at htrue
  have happrox := norm_sub_oracle_le (by omega) (cloudCount_pos kappa_pos hD) C
    hβ.le hβ' (zero_lt_one.trans_le hK) ht (budget d A β K) x y
  constructor
  · exact htrue.trans (mul_le_mul_of_nonneg_right
      (hb 4 (by unfold currentDenseSpatialConstant at hL; linarith)) (norm_nonneg _))
  · exact happrox.trans (mul_le_mul_of_nonneg_right
      (hb (4+correctionDerivativeConstant) (by unfold currentDenseSpatialConstant at hL; linarith))
      (norm_nonneg _))

end DiffusionLower.CurrentManuscript
