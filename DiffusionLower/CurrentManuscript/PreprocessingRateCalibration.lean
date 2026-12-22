import DiffusionLower.CurrentManuscript.PreprocessingDimensions
import DiffusionLower.CurrentManuscript.PreprocessingFiniteLower

/-! Parameter calibration for the current dense preprocessing rate. -/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised

def currentPreprocessingRate : ℝ := labeledAbsRate/4

theorem currentPreprocessingRate_pos : 0<currentPreprocessingRate := by
  unfold currentPreprocessingRate
  positivity [labeledAbsRate_pos]

theorem currentPreprocessingRate_le_one : currentPreprocessingRate≤1 := by
  have ht := labeledAbsRate_time
  have hT := labeledAbsT_ge_one
  have hdiv : 1/(1024*labeledAbsT)≤1 := by
    apply (div_le_iff₀ (by positivity [labeledAbsT_pos])).mpr
    linarith
  unfold currentPreprocessingRate
  linarith [ht.trans hdiv]

theorem current_preprocessing_moderate_calibration :
    ∃ m₀ : ℕ, 128≤m₀ ∧ ∀ m≥m₀, ∀ r : ℕ, m≤r → r≤m+1 →
      ∀ u esc : ℝ, exp (-currentPreprocessingRate*(r+m:ℕ))≤u → u≤1/64 →
        exp (-(2*currentPreprocessingRate)*(r+m:ℕ))≤esc^2 →
      LabeledModerateFiniteBounds m r u (esc/8) ∧
      8*log 2≤κ*(m:ℝ) ∧
      128*(m:ℝ)^2*(2:ℝ)^(-3*(m:ℝ)/16)≤1 ∧
      (2:ℝ)^(-(cloudCount κ m:ℝ)/4)≤labeledModerateMass u := by
  obtain ⟨p,hp,hpSpec⟩ := current_preprocessing_dimension_threshold
  obtain ⟨q,_hq,hqSpec⟩ := labeled_large_dimension_uniform
  refine ⟨max p q,hp.trans (le_max_left _ _),?_⟩
  intro m hm r hMr hRm u esc hu hu1 hes
  have hpM : p≤m := (le_max_left _ _).trans hm
  have hqM : q≤m := (le_max_right _ _).trans hm
  obtain ⟨_H,hσ,hD,hsize,hdecay,_hTail⟩ := hpSpec m hpM r hMr hRm
  obtain ⟨_,_,hLog,hPoly⟩ := hqSpec m hqM
  have hmpos : 0<m := by have hh := hp.trans hpM; omega
  have hdim : 0≤((r+m:ℕ):ℝ) := Nat.cast_nonneg _
  have hc : 0<labeledAbsRate := labeledAbsRate_pos
  have hu' : exp (-labeledAbsRate*(r+m:ℕ))≤u := by
    apply le_trans (exp_le_exp.mpr ?_) hu
    unfold currentPreprocessingRate
    nlinarith
  have heq : exp (-(2*labeledAbsRate)*(r+m:ℕ))=(exp (-labeledAbsRate*(r+m:ℕ)))^2 := by
    rw [pow_two,← exp_add]
    congr 1
    ring
  have heMid : exp (-labeledAbsRate*(r+m:ℕ))≤exp (-(2*currentPreprocessingRate)*(r+m:ℕ)) := by
    apply exp_le_exp.mpr
    unfold currentPreprocessingRate
    nlinarith
  have hsc : exp (-(2*labeledAbsRate)*(r+m:ℕ))≤(esc/8)^2 := by
    rw [heq]
    have hσ0 := exp_pos (-labeledAbsRate*(r+m:ℕ))
    have hσsq := mul_le_mul_of_nonneg_right hσ hσ0.le
    have hE := heMid.trans hes
    nlinarith
  have hD3 : ((r+m:ℕ):ℝ)≤3*(m:ℝ) := by exact_mod_cast (show r+m≤3*m by omega)
  have hβ : (2:ℝ)^(-(cloudCount κ m:ℝ)/4)≤labeledModerateMass u := by
    apply (minimum_mass_le_exp kappa_pos hD).trans
    have hh : exp (-(κ*(m:ℝ))/32)≤exp (-currentPreprocessingRate*(r+m:ℕ)) := by
      apply exp_le_exp.mpr
      have hbook := labeledAbsRate_book
      have hcD := mul_le_mul_of_nonneg_left hD3 currentPreprocessingRate_pos.le
      unfold currentPreprocessingRate at hcD
      unfold currentPreprocessingRate
      have hb := mul_le_mul_of_nonneg_right hbook (Nat.cast_nonneg (α:=ℝ) m)
      nlinarith
    have hu0 := (exp_pos _).trans_le hu
    exact (hh.trans hu).trans (by unfold labeledModerateMass; linarith)
  exact ⟨labeled_moderate_finite_bounds_from_large_dimensions hmpos hMr hRm hD hsize hLog hPoly hu' hu1 hsc,
    hD,hdecay,hβ⟩

theorem current_preprocessing_small_calibrated_signal {m r : ℕ} (hRm : r≤m+1) (hm : 1≤m)
    {u esc : ℝ} (hu : 0<u) (hu1 : u≤1/64) (hK : calibratedModerateK m u (esc/8)<1) :
    ((r+m:ℕ):ℝ)*esc^2/u≤24576*A₀ := by
  have hh := calibratedModerateK_small_signal_bound hu hu1 hK
  have hD : ((r+m:ℕ):ℝ)≤3*(m:ℝ) := by exact_mod_cast (show r+m≤3*m by omega)
  have hmul := mul_le_mul_of_nonneg_right hD (div_nonneg (sq_nonneg esc) hu.le)
  have hscaled := (div_le_iff₀ hu).mp hh
  apply (div_le_iff₀ hu).mpr
  have hmul' := (div_le_iff₀ hu).mp (show ((r+m:ℕ):ℝ)*esc^2/u≤3*((m:ℝ)*esc^2/u) by
    convert hmul using 1 <;> ring)
  nlinarith

theorem current_preprocessing_small_score {D u esc : ℝ} (hD : 0≤D)
    (hu : exp (-currentPreprocessingRate*D)≤u)
    (hes : esc^2≤exp (-(2*currentPreprocessingRate)*D)) :
    D*esc^2/u≤1/currentPreprocessingRate := by
  have hc := currentPreprocessingRate_pos
  have hu0 := (exp_pos _).trans_le hu
  have hcancel : exp (currentPreprocessingRate*D)*exp (-currentPreprocessingRate*D)=1 := by
    rw [← exp_add]
    simp
  have hsq : exp (-(2*currentPreprocessingRate)*D)=exp (-currentPreprocessingRate*D)^2 := by
    rw [pow_two,← exp_add]
    congr 1
    ring
  have hE : currentPreprocessingRate*D*exp (-currentPreprocessingRate*D)≤1 := by
    have hh := mul_le_mul_of_nonneg_right (le_trans (by linarith : currentPreprocessingRate*D≤currentPreprocessingRate*D+1)
      (add_one_le_exp (currentPreprocessingRate*D))) (exp_nonneg (-currentPreprocessingRate*D))
    simpa only [hcancel] using hh
  apply (div_le_iff₀ hu0).mpr
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ hc).mpr
  have hmain := mul_le_mul_of_nonneg_left hes (mul_nonneg hc.le hD)
  rw [hsq] at hmain
  have he2 := mul_le_mul_of_nonneg_right hE (exp_nonneg (-currentPreprocessingRate*D))
  nlinarith

end DiffusionLower.CurrentManuscript
