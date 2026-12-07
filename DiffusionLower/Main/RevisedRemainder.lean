import DiffusionLower.Main.RevisedIntrinsicScalars

/-! Exact exponential-remainder absorption, kept separate from oracle proofs. -/

open Filter
open scoped Topology
namespace DiffusionLower.RevisedPadding
noncomputable section

def paperAccuracyLog (d : ℕ) (δ eps : ℝ) : ℝ := Real.log (d/(Real.sqrt δ*eps))

theorem log_inv_eps_le_accuracyLog {d : ℕ} (hd : 1 ≤ d) {δ eps : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 < eps) :
    Real.log eps⁻¹ ≤ paperAccuracyLog d δ eps := by
  have hδs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hδs' : Real.sqrt δ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ'
  have hc : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold paperAccuracyLog
  apply Real.log_le_log (inv_pos.mpr he)
  apply (le_div_iff₀ (mul_pos hδs he)).2
  rw [← mul_assoc, mul_comm eps⁻¹ (Real.sqrt δ),mul_assoc,inv_mul_cancel₀ he.ne',mul_one]
  exact hδs'.trans hc

theorem dimension_le_log_of_small {d : ℕ} (hd : 1 ≤ d) {δ eps D : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 < eps) (he' : eps ≤ 1/16)
    (hsmall : eps^2 ≤ intrinsicTail D) :
    D ≤ (6/Dense.Revised.tailRate)*paperAccuracyLog d δ eps := by
  have hL := log_inv_eps_le_accuracyLog hd hδ hδ' he
  have hl2 : Real.log 2 ≤ paperAccuracyLog d δ eps := by
    apply (Real.log_le_log (by norm_num : (0:ℝ)<2) ?_).trans hL
    rw [← one_div,le_div_iff₀ he]
    linarith
  have hsmall' := Real.log_le_log (sq_pos_of_pos he) hsmall
  unfold intrinsicTail at hsmall'
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos _).ne',
    Real.log_exp] at hsmall'
  rw [Real.log_inv] at hL
  have h := Dense.Revised.tailRate_pos
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ h).2
  norm_num at hsmall'
  linarith

theorem massTerm_remove_of_feasible {d : ℕ} (hd : 1 ≤ d) {δ eps D esc K : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 < eps) (he' : eps ≤ 1/16) (hD : 0 ≤ D)
    (hK : 0 < K) (hscore : esc^2 ≤ K*eps^2/paperAccuracyLog d δ eps) :
    D*esc^2/eps^2 ≤ max 2 (6*K/Dense.Revised.tailRate)* max 1 (massTerm D esc eps) := by
  have hp : 0 < eps^2 := sq_pos_of_pos he
  have hQ : 1 ≤ max 1 (massTerm D esc eps) := le_max_left _ _
  have hC : 0 ≤ max 2 (6*K/Dense.Revised.tailRate) := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)
  by_cases hs : intrinsicTail D ≤ eps^2
  · have hb : eps^2+intrinsicTail D ≤ 2*eps^2 := by linarith
    have hB : 0 < eps^2+intrinsicTail D := add_pos hp (intrinsicTail_pos _)
    have hu : D*esc^2/eps^2 ≤ 2*massTerm D esc eps := by
      unfold massTerm
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hp hB).2
      have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg hD (sq_nonneg esc))
      nlinarith
    exact hu.trans (mul_le_mul (le_max_left _ _) (le_max_right _ _)
      (div_nonneg (mul_nonneg hD (sq_nonneg esc)) hB.le) hC)
  · have hDlog := dimension_le_log_of_small hd hδ hδ' he he' (le_of_not_ge hs)
    have hL : 0 < paperAccuracyLog d δ eps := by
      refine (Real.log_pos (show (1:ℝ) < eps⁻¹ from ?_)).trans_le
        (log_inv_eps_le_accuracyLog hd hδ hδ' he)
      rw [← one_div,lt_div_iff₀ he]
      linarith
    have hE : esc^2*paperAccuracyLog d δ eps ≤ K*eps^2 := (le_div_iff₀ hL).1 hscore
    have hr : D*esc^2/eps^2 ≤ 6*K/Dense.Revised.tailRate := by
      have h1 := mul_le_mul_of_nonneg_right hDlog (sq_nonneg esc)
      have h2 := mul_le_mul_of_nonneg_left hE
        (div_nonneg (by norm_num : (0:ℝ) ≤ 6) Dense.Revised.tailRate_pos.le)
      apply (div_le_iff₀ hp).2
      calc
        _ ≤ (6/Dense.Revised.tailRate*paperAccuracyLog d δ eps)*esc^2 := h1
        _ ≤ (6*K/Dense.Revised.tailRate)*eps^2 := by
          calc
            _ = (6/Dense.Revised.tailRate)*(esc^2*paperAccuracyLog d δ eps) := by ring
            _ ≤ (6/Dense.Revised.tailRate)*(K*eps^2) := h2
            _ = _ := by ring
    apply hr.trans
    exact le_mul_of_one_le_right (by positivity [Dense.Revised.tailRate_pos]) hQ |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hQ))

/-- Any fixed polynomial lower bound on the score tolerance absorbs the
remainder when even the weak two-Gaussian score-identifiability bound holds. -/
theorem exists_poly_remainder_absorption (a K : ℝ) (hK : 0 < K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ D esc eps : ℝ, R ≤ D →
      D^(-a) ≤ esc → esc^2 ≤ K*eps^2 → intrinsicTail D ≤ eps^2 := by
  let r := Dense.Revised.tailRate/2
  have hr : 0 < r := div_pos Dense.Revised.tailRate_pos (by norm_num)
  have hK2 : 0 < 2*K := mul_pos (by norm_num) hK
  have h := (isLittleO_exp_neg_mul_rpow_atTop hr (-2*a)).bound (inv_pos.mpr hK2)
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp h
  refine ⟨max R 1,le_max_right _ _,?_⟩
  intro D esc eps hD hp hsc
  have hD0 : 0 < D := zero_lt_one.trans_le ((le_max_right _ _).trans hD)
  have hD' := (le_max_left _ _).trans hD
  have hs := hR D hD'
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hD0.le _)] at hs
  have hmul := mul_le_mul_of_nonneg_left hs hK2.le
  rw [← mul_assoc,mul_inv_cancel₀ hK2.ne',one_mul] at hmul
  have hsqeq : D^(-2*a) = (D^(-a))^2 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hD0.le]
    congr 1
    norm_num
    ring
  rw [hsqeq] at hmul
  have hbare : K * intrinsicTail D ≤ (D^(-a))^2 := by
    unfold intrinsicTail
    have heq : -Dense.Revised.tailRate*D/2 = -r*D := by dsimp [r]; ring
    rw [heq]
    linarith
  have h0 := Real.rpow_nonneg hD0.le (-a)
  have hsquare := (sq_le_sq₀ h0 (h0.trans hp)).2 hp
  exact le_of_mul_le_mul_left (hbare.trans (hsquare.trans hsc)) hK

end
end DiffusionLower.RevisedPadding
