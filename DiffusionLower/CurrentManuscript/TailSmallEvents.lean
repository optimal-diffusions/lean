import DiffusionLower.CurrentManuscript.TailMixtureEvents

/-! Explicit threshold calibration for the small-tail regime of the current construction. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

private theorem log_sixtyfour_mul_le {u : ℝ} (hu : 64 ≤ u) : Real.log (64*u) ≤ u/4 := by
  have hu0 : 0 < u := by linarith
  have hh := Real.log_le_sub_one_of_pos (show 0 < u/64 by positivity)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h64 : Real.log (64:ℝ) ≤ 6 := by
    rw [show (64:ℝ)=(2:ℝ)^6 by norm_num,Real.log_pow]
    norm_num at h2 ⊢
    linarith
  rw [Real.log_div hu0.ne' (by norm_num)] at hh
  rw [Real.log_mul (by norm_num : (64:ℝ) ≠ 0) hu0.ne']
  linarith

theorem current_tail_small_threshold_bounds {δ R β : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 < β)
    (hβsmall : β ≤ Real.exp (-64))
    (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) :
    let v := 8*Real.sqrt δ*Real.log (1/β)
    (scalarObservation (tailCoreLaw (Real.sqrt δ/4) R (Real.sqrt δ/8)) δ).real (Ici v) ≤ β^2 ∧
      (1:ℝ)/4 ≤ (scalarObservation (tailReciprocalLaw (Real.sqrt δ/4) R) δ).real (Ici v) := by
  let s := Real.sqrt δ
  let a := s/4
  let u := Real.log (1/β)
  let J := Real.log (R/a)
  let v := 8*s*u
  have hs : 0 < s := Real.sqrt_pos.mpr hδ
  have ha : 0 < a := by dsimp [a]; positivity
  have hu64 : 64 ≤ u := by
    have hh := Real.log_le_log hβ hβsmall
    rw [Real.log_exp] at hh
    dsimp [u]
    rw [one_div,Real.log_inv]
    linarith
  have hu : 0 < u := by linarith
  have huJ : u ≤ 2*J := by simpa only [u,one_div,Real.log_inv] using hspan
  have hJ : 0 < J := by linarith
  have hv : 0 < v := by dsimp [v]; positivity
  have hvEq : 2*v/a=64*u := by dsimp [v,a]; field_simp; ring
  have hvlog : Real.log (2*v/a) ≤ J/2 := by
    rw [hvEq]
    exact (log_sixtyfour_mul_le hu64).trans (by linarith)
  have hvR : 2*v ≤ R := by
    have hR : 0 < R := ha.trans haR
    have hh : Real.log (2*v/a) ≤ Real.log (R/a) := hvlog.trans (by dsimp [J]; linarith)
    exact (div_le_div_iff_of_pos_right ha).mp ((Real.log_le_log_iff (by positivity) (div_pos hR ha)).mp hh)
  have ha2v : a ≤ 2*v := by dsimp [a,v]; nlinarith [mul_pos hs hu]
  have hmass : (1:ℝ)/2 ≤ Real.log (R/(2*v))/J := by
    apply (le_div_iff₀ hJ).mpr
    have he : Real.log (R/(2*v))=J-Real.log (2*v/a) := by
      dsimp [J]
      rw [Real.log_div (ha.trans haR).ne' (by positivity),
        Real.log_div (ha.trans haR).ne' ha.ne',Real.log_div (by positivity : (2*v) ≠ 0) ha.ne']
      ring
    rw [he]
    linarith
  have hnoise : Real.exp (-(v/s)^2/2) ≤ 1/2 := by
    have hvOver : v/s=8*u := by dsimp [v]; field_simp
    have hv2 : 2 ≤ v/s := by rw [hvOver]; linarith
    calc
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ 1/2 := by
        rw [Real.exp_neg,one_div]
        exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ)<2)).mpr (by linarith [Real.add_one_le_exp 1])
  constructor
  · have hh := scalarObservation_physical_core_tail (v := v) hδ haR
    apply hh.trans
    have hβEq : β^2=Real.exp (-2*u) := by
      dsimp [u]
      rw [one_div,Real.log_inv]
      rw [show -2*(-Real.log β)=Real.log β+Real.log β by ring,
        Real.exp_add,Real.exp_log hβ,pow_two]
    rw [hβEq]
    have harg : 9-4*v/s=9-32*u := by dsimp [v]; field_simp; ring
    rw [harg]
    calc
      _ ≤ Real.exp 1*Real.exp (9-32*u) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
      _ = Real.exp (10-32*u) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hh := scalarObservation_tail_lower ha haR hδ hv.le ha2v hvR
    apply le_trans _ hh
    have hp := mul_le_mul hmass (show (1:ℝ)/2 ≤ 1-Real.exp (-(v/s)^2/2) by linarith)
      (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ Real.log (R/(2*v))/J)
    norm_num at hp ⊢
    exact hp

end DiffusionLower.CurrentManuscript
