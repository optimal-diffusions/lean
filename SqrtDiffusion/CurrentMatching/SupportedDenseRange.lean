import SqrtDiffusion.CurrentMatching.SupportedDense

/-! The remainder-free dense query rate above the exponentially small
accuracy regime, before the separate necessary-accuracy argument. -/

noncomputable section
open MeasureTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript
open Dense.Revised

universe u
set_option maxHeartbeats 1600000

theorem supported_dense_unit_query_above_exponential :
    ∃ d₀ : ℕ, ∃ c c₀ L : ℝ, 4 ≤ d₀ ∧ 0 < c ∧ 0 < c₀ ∧ 4 ≤ L ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (esc eps : ℝ), 0 ≤ esc →
        Real.exp (-c₀*d) < eps → eps ≤ 1/10 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (Alg : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d 1 esc)),
          (allTimeBothScoresClass d d 1 esc L ∩ {I | RevisedPadding.fitsBall I}) ⊆ S → positiveTerminatesOn Alg μ S →
          positiveSquaredHellingerOn Alg μ S ≤ eps^2 →
          ENNReal.ofReal (c*((d:ℝ)*esc^2/eps^2)) ≤ positiveCountOn Alg μ S := by
  obtain ⟨r, hr4, hr⟩ := exists_current_dense_dimension_threshold
  have hcMiss : 0 < recognitionMissRate := by
    have hs : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hs)) (by norm_num)
  let R := max (2/recognitionMissRate) (2*Real.log 2/κ)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  let d₀ := max r n
  let c := 1/(100000*A₀)
  let c₀ := κ/128
  let L := max 4 currentDenseSpatialConstant
  have hc : 0 < c := by dsimp only [c]; positivity [A₀_pos]
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity [kappa_pos]
  refine ⟨d₀, c, c₀, L, hr4.trans (le_max_left _ _), hc, hc₀, le_max_left _ _, ?_⟩
  intro d hd esc eps he heps heps1 Ω _ Alg μ _ S hClass hTerm hAcc
  have hdr : r ≤ d := (le_max_left r n).trans hd
  have hnd : n ≤ d := (le_max_right r n).trans hd
  have hd4 : 4 ≤ d := hr4.trans hdr
  have hdp : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdp
  have hRd : R ≤ (d:ℝ) := hn.trans (Nat.cast_le.mpr hnd)
  obtain ⟨hD, hsize, hdecay⟩ := hr d hdr
  have hε : 0 < eps := (Real.exp_pos _).trans heps
  have hε2 : 0 < eps^2 := sq_pos_of_pos hε
  have hεsq : eps^2 ≤ 1/100 := by nlinarith
  let β := 16*eps^2
  let K := (d:ℝ)*esc^2/(17*A₀*β^2)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hβ' : β ≤ 1/2 := by dsimp only [β]; linarith
  have hβe : Real.exp (-2*c₀*d) ≤ eps^2 := by
    have hh := (sq_le_sq₀ (Real.exp_pos _).le hε.le).mpr heps.le
    have heq : (Real.exp (-c₀*d))^2 = Real.exp (-2*c₀*d) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rwa [heq] at hh
  have hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β := by
    apply (minimum_mass_le_exp kappa_pos hD).trans
    have he' : Real.exp (-(κ*(d:ℝ))/32) ≤ Real.exp (-2*c₀*d) := by
      apply Real.exp_le_exp.mpr
      dsimp only [c₀]
      nlinarith [kappa_pos]
    exact he'.trans (hβe.trans (by dsimp only [β]; nlinarith))
  have hmiss : Real.exp (-recognitionMissRate*d) ≤ 1/2 := by
    have hdim : 2 ≤ recognitionMissRate*d :=
      (div_le_iff₀ hcMiss).mp ((le_max_left _ _).trans hRd) |>.trans_eq (by ring)
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/2)]
    have hh := Real.add_one_le_exp (recognitionMissRate*d)
    norm_num
    linarith
  have hhit : 2*Real.exp (-(Cloud.Revised.falseHitRate-κ)*d) ≤ β/16 := by
    have hk : Cloud.Revised.falseHitRate-κ = κ := by unfold κ; ring
    have hdim : 2*Real.log 2 ≤ κ*d :=
      (div_le_iff₀ kappa_pos).mp ((le_max_right _ _).trans hRd) |>.trans_eq (by ring)
    have hsmall : 2*Real.exp (-κ*d) ≤ Real.exp (-2*c₀*d) := by
      have heq : 2*Real.exp (-κ*d) = Real.exp (Real.log 2-κ*d) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2), neg_mul, Real.exp_neg]
        ring
      rw [heq]
      apply Real.exp_le_exp.mpr
      dsimp only [c₀]
      nlinarith [kappa_pos, Real.log_pos (by norm_num : (1:ℝ) < 2)]
    rw [hk]
    exact (hsmall.trans hβe).trans_eq (by dsimp only [β]; ring)
  have hfirst : ENNReal.ofReal (1/4) ≤ positiveCountOn Alg μ S := by
    apply constant_query_hellinger_ball hdp (by exact_mod_cast (show 1 ≤ d by omega))
      (by norm_num : (0:ℝ) < 1) (by norm_num) he (by dsimp only [L]; linarith [le_max_left (4:ℝ) currentDenseSpatialConstant])
      Alg μ S hClass hTerm
    exact hAcc.trans (by norm_num; linarith)
  by_cases hK : 1 ≤ K
  · have hscore : 17*A₀*β^2*K/d ≤ esc^2 := by
      dsimp only [K]
      field_simp [A₀_pos.ne']
      rfl
    have hcharge := supported_dense_unit_query_charge hd4 hD hsize hdecay hβ hβ' hβ0 hK
      le_rfl he hscore le_rfl hmiss hhit (show eps^2 < β/8 by dsimp only [β]; nlinarith)
      Alg μ S hClass hTerm hAcc
    apply (ENNReal.ofReal_le_ofReal (show c*((d:ℝ)*esc^2/eps^2) ≤ β*K/100 from ?_)).trans hcharge
    have hid : β*K/100 = (1/(27200*A₀))*((d:ℝ)*esc^2/eps^2) := by
      dsimp only [K, β]
      field_simp [A₀_pos.ne']
      ring
    rw [hid]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [c]
    apply one_div_le_one_div_of_le (by positivity [A₀_pos])
    nlinarith [A₀_pos]
  · apply (ENNReal.ofReal_le_ofReal (show c*((d:ℝ)*esc^2/eps^2) ≤ 1/4 from ?_)).trans hfirst
    have hKlt : (d:ℝ)*esc^2 < 17*A₀*β^2 := by
      have hp : 0 < 17*A₀*β^2 := by positivity [A₀_pos]
      exact (div_lt_one hp).mp (lt_of_not_ge hK)
    dsimp only [β] at hKlt
    dsimp only [c]
    rw [one_div, ← div_eq_inv_mul]
    apply (div_le_iff₀ (show 0 < 100000*A₀ by positivity [A₀_pos])).mpr
    have hratio : (d:ℝ)*esc^2/eps^2 ≤ 4352*A₀ := by
      apply (div_le_iff₀ hε2).mpr
      have hfour : eps^4 ≤ eps^2 := by nlinarith
      have hs := mul_le_mul_of_nonneg_left hfour (show 0 ≤ 4352*A₀ by positivity [A₀_pos])
      nlinarith only [hKlt, hs]
    nlinarith [A₀_pos]

end DiffusionLower.CurrentManuscript
