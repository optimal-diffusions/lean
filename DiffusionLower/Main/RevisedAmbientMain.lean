import DiffusionLower.Main.RevisedIntrinsicForward

/-! Theorem 1.1: exact ambient inverse-polynomial rate and either KL order. -/
open MeasureTheory
open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section

theorem ambient_window_comparison {d : ℕ} (hd : 2 ≤ d) {a esc : ℝ}
    (ha : 0 < a) (he : 0 < esc) (he1 : esc ≤ 1) (hp : (d:ℝ)^(-a) ≤ esc) :
    Real.sqrt ((d:ℝ)/Real.log d) ≤ Real.sqrt (1+a) * max 1 (windowTerm d esc) := by
  have hL := SquareRoot.Revised.scale_pos hd he he1
  have hU := SquareRoot.Revised.scale_poly_upper (show 0 < d by omega) he hp
  have hdR : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0:ℝ) ≤ d := zero_le_one.trans hdR.le
  have hLog : 0 < Real.log (d:ℝ) := Real.log_pos hdR
  have hb : 0 ≤ 1+a := by positivity
  have h := Real.sqrt_le_sqrt (show (d:ℝ)/Real.log d ≤
      (1+a)*((d:ℝ)/SquareRoot.Revised.scale d esc) from by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hLog hL).2
    have hh := mul_le_mul_of_nonneg_left hU hd0
    nlinarith)
  rw [Real.sqrt_mul hb] at h
  rw [windowTerm,ite_eq_left he]
  exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _))

universe u

/-- Holds on the literal both-scores class itself and on the entire
admissible class, with no restriction on querying below delta. -/
theorem ambient_main_either_kl (a : ℝ) (ha : 0 < a) :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 2 ≤ d₀ ∧ 0 < c ∧ 1 ≤ C ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 →
      (d:ℝ)^(-a) ≤ esc → esc ≤ 1 → 0 < eps → eps ≤ 1/16 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
      revisedBothScoresClass d d δ esc C ⊆ S → positiveTerminatesOn A μ S →
      (positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) ∨
        positiveReverseKLOn A μ S ≤ ENNReal.ofReal (eps^2)) →
      ENNReal.ofReal (c*max (Real.sqrt ((d:ℝ)/Real.log d)) ((d:ℝ)*esc^2/eps^2))
        ≤ positiveCountOn A μ S := by
  obtain ⟨D₀,C,_,hC,hpoly⟩ := intrinsic_query_both_kl_polynomial a
  obtain ⟨n,hn⟩ := exists_nat_ge D₀
  let d₀ := max 2 (n:ℕ)
  let F := Real.sqrt (1+a)
  have hF : 1 ≤ F := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ 1+a)).2 (by nlinarith)
  let c := (intrinsicQueryConstant/2)/F
  have hc : 0 < c := div_pos (div_pos intrinsicQueryConstant_pos (by norm_num)) (zero_lt_one.trans_le hF)
  refine ⟨d₀,c,C,le_max_left _ _,hc,hC,?_⟩
  intro d δ esc eps hd hδ hδ' hp he' heps heps' Ω _ A μ _ S hS hterm hKL
  have hnd : n ≤ d := (le_max_right _ _).trans hd
  have hD : D₀ ≤ (d:ℝ) := hn.trans (Nat.cast_le.mpr hnd)
  have hd2 : 2 ≤ d := (le_max_left _ _).trans hd
  have hdR : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : 0 < esc := (Real.rpow_pos_of_pos hdR _).trans_le hp
  let T := intrinsicBothScoresClass d (d:ℝ) δ esc C
  have hTS : T ⊆ S := hS
  have hT := term_mono A μ hTS hterm
  have hK := hKL.imp (fun h => (forward_mono A μ hTS).trans h) (fun h => (reverse_mono A μ hTS).trans h)
  have hQ := (hpoly d d δ esc eps hD le_rfl hδ hδ' he.le he' hp heps heps' Ω A μ hT hK).trans
    (count_mono A μ hTS)
  have hW := ambient_window_comparison hd2 ha he he' hp
  rw [max_comm (windowTerm d esc)] at hQ
  have hR := remove_rate hF (div_pos intrinsicQueryConstant_pos (by norm_num)) hW hQ
  rw [max_comm ((d:ℝ)*esc^2/eps^2)] at hR
  apply (ENNReal.ofReal_le_ofReal ?_).trans hR
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le

end
end DiffusionLower.RevisedPadding
