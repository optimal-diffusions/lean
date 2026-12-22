import DiffusionLower.Revision20261203.PreprocessingLabeledDenseTest
import DiffusionLower.Revision20261203.PreprocessingDenseRate

/-! Quantitative target side of (3.17) with the actual masked event.
The full positive target mass stays linear in the as-yet-unseen fraction. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

theorem actual_dense_labeled_unseen_mass_real [DecidableEq I] (c : I → Euc r)
    (books : I → Dense.Revised.Book m M) (seen : Finset I)
    (hm : 0<m) (hM : 1≤M) {a β : ℝ} (ha : 0<a) (hb : 0≤β) (hb' : β≤1)
    (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hLabel : (Fintype.card I:ℝ)*Real.exp (-a/32)≤1/4)
    (hPayload : Real.exp (-(m:ℝ)/20)≤1/4) :
    (β/2)*(1-(seen.card:ℝ)/Fintype.card I)≤
      (smoothed (ambientLabeledDensePrior c books β) 1).real
        (denseUnseenTest c books (Finset.univ \ seen)) := by
  let ν := fun i => Dense.Revised.prior (books i) β
  let _ : IsProbabilityMeasure (ambientLabeledDensePrior c books β) :=
    ambientLabeledPrior_probability c ν
      (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb hb')
  let _ := isProbabilityMeasure_smoothed (ambientLabeledDensePrior c books β) 1
  let U : Finset I := Finset.univ \ seen
  let α := (Fintype.card I:ℝ)*Real.exp (-a/32)
  let f := Real.exp (-(m:ℝ)/20)
  have hβF : 0≤(1-f)*β := mul_nonneg (by linarith only [show f≤1/4 from hPayload]) hb
  have hL : (1/4:ℝ≥0∞)≥ENNReal.ofReal α := by
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4),
      ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hLabel
  have HH : (3/4:ℝ≥0∞)≤1-ENNReal.ofReal α := by
    have hQ : ENNReal.ofReal (1/4:ℝ)=(1/4:ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
      norm_num
    have hP : ENNReal.ofReal (3/4:ℝ)=(3/4:ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
      norm_num
    have H0 : (3/4:ℝ≥0∞)≤1-(1/4:ℝ≥0∞) := by
      rw [← hP,← hQ,← ENNReal.ofReal_one,← ENNReal.ofReal_sub (1:ℝ) (by norm_num : 0≤(1/4:ℝ))]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact H0.trans (tsub_le_tsub_left hL _)
  have H := actual_dense_labeled_test_target_mass c books U hm hM ha hb hb' hSep
  have H' : ((Fintype.card I:ℝ≥0∞)⁻¹ * U.card)*
      ((3/4:ℝ≥0∞)*ENNReal.ofReal ((1-f)*β))≤
      smoothed (ambientLabeledDensePrior c books β) 1 (denseUnseenTest c books U) :=
    (mul_le_mul' le_rfl (mul_le_mul' HH le_rfl)).trans H
  have hR := ENNReal.toReal_mono (measure_ne_top _ _) H'
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hβF] at hR
  have hN : (Fintype.card I:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne'
  have hS : seen ⊆ Finset.univ := Finset.subset_univ seen
  have he : (Fintype.card I:ℝ)⁻¹*(U.card:ℝ)=1-(seen.card:ℝ)/Fintype.card I := by
    have hc := Finset.card_sdiff_add_card_eq_card hS
    rw [Finset.card_univ] at hc
    have Hc : (U.card:ℝ)+(seen.card:ℝ)=Fintype.card I := by exact_mod_cast hc
    field_simp [hN]
    linarith only [Hc]
  apply le_trans ?_ hR
  rw [← he,mul_comm (β/2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤(Fintype.card I:ℝ)⁻¹*(U.card:ℝ))
  have Hf := mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤1-f by
    linarith only [show f≤1/4 from hPayload]) hb
  linarith only [Hf,hb]

omit [Fintype I] [Nonempty I] in
theorem dense_calibrated_rate_from_paid_count {u β K m esc c₀ c₁ : ℝ} {q : ℝ≥0∞}
    (hu : 0<u) (hK : 0<K) (hc₀ : 0<c₀) (hc₁ : 0<c₁)
    (hbEq : β=c₀*u) (hKEq : K=c₁*m*esc^2/β^2)
    (hq : ENNReal.ofReal ((β/2)/(48*(6/K)))≤q) :
      ENNReal.ofReal ((c₁/(576*c₀))*m*esc^2/u)≤q := by
  have hEq : (β/2)/(48*(6/K))=(c₁/(576*c₀))*m*esc^2/u := by
    calc
      _ = β*K/576 := by field_simp [hK.ne']; ring
      _ = _ := by
        rw [hKEq]
        have hc₀0 := hc₀.ne'
        rw [hbEq] at *
        field_simp [hc₀0,hu.ne']
  rwa [← hEq]

end
end DiffusionLower.Revision20261203
