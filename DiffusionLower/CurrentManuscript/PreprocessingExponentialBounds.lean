import DiffusionLower.CurrentManuscript.PreprocessingDimensions

/-! One fixed exponential remainder controls label failure, payload failure, and blind output hits. -/

noncomputable section
open MeasureTheory Real Set
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised

def currentPreprocessingTailRate : ℝ := labeledAbsRate/10

theorem currentPreprocessingTailRate_pos : 0<currentPreprocessingTailRate := by
  unfold currentPreprocessingTailRate
  positivity [labeledAbsRate_pos]

theorem current_preprocessing_exponential_bounds {m r : ℕ} (hm : 1≤m) (_hMr : m≤r) (hRm : r≤m+1)
    (H : LabeledModerateFiniteBounds m r (1/64) (exp (-labeledAbsRate*(r+m:ℕ))))
    (hσ : exp (-labeledAbsRate*(r+m:ℕ))≤1/64) :
    let ω := exp (-currentPreprocessingTailRate*m)
    (labeledPublicSize m:ℝ)*exp (-((r:ℝ)/4)/32)+exp (-(m:ℝ)/20)≤ω ∧
      4*exp (-(Cloud.Revised.falseHitRate-κ)*m)≤ω ∧ ω≤1 := by
  intro ω
  have hc := labeledAbsRate_pos
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg _
  have hD : ((r+m:ℕ):ℝ)≤3*m := by exact_mod_cast (show r+m≤3*m by omega)
  norm_num only [Nat.cast_add] at hD
  have hcm : 2*log (2:ℝ)≤labeledAbsRate*m := by
    have hh := log_le_log (exp_pos _) hσ
    rw [log_exp,one_div,log_inv,show (64:ℝ)=(2:ℝ)^6 by norm_num,log_pow] at hh
    norm_num at hh
    nlinarith
  have hT := labeledAbsT_ge_one
  have hT0 := labeledAbsT_pos
  have hrate : labeledAbsRate≤1/20 := by
    have hh := labeledAbsRate_time
    have hInv : 1/(1024*labeledAbsT)≤(1:ℝ)/1024 := by
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1024)
      nlinarith
    linarith
  have hk : 2*labeledAbsRate≤κ := by linarith [labeledAbsRate_book]
  have hlog2 := log_pos (by norm_num : (1:ℝ)<2)
  let Q := (labeledPublicSize m:ℝ)*exp (-((r:ℝ)/4)/(128*labeledAbsT))
  let α := (labeledPublicSize m:ℝ)*exp (-((r:ℝ)/4)/32)
  have hαQ : α≤Q := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  have hQ : Q≤(exp (-labeledAbsRate*(r+m:ℕ)))^2 := by
    have hh := H.early
    have hp : 0≤(r:ℝ)*(((labeledPublicSize m:ℝ)*exp (-((r:ℝ)/4)/(16*labeledAbsT)))^2+Q) := by positivity
    have hQ0 : 0≤Q := by dsimp [Q]; positivity
    change (r:ℝ)*(((labeledPublicSize m:ℝ)*exp (-((r:ℝ)/4)/(16*labeledAbsT)))^2+Q)+4*(m:ℝ)*Q≤_ at hh
    nlinarith
  have hα : α≤exp (-labeledAbsRate*m) := by
    apply (hαQ.trans hQ).trans
    have hσ0 : 0≤exp (-labeledAbsRate*(r+m:ℕ)) := (exp_pos _).le
    have hsquare : (exp (-labeledAbsRate*(r+m:ℕ)))^2≤exp (-labeledAbsRate*(r+m:ℕ)) := by nlinarith
    apply hsquare.trans
    apply exp_le_exp.mpr
    have hh : (m:ℝ)≤((r+m:ℕ):ℝ) := by exact_mod_cast (show m≤r+m by omega)
    nlinarith
  have hf : exp (-(m:ℝ)/20)≤exp (-labeledAbsRate*m) := exp_le_exp.mpr (by nlinarith)
  have hTwo : 2*exp (-labeledAbsRate*m)≤ω := by
    rw [show (2:ℝ)=exp (log 2) by rw [exp_log (by norm_num : (0:ℝ)<2)],← exp_add]
    apply exp_le_exp.mpr
    dsimp [ω,currentPreprocessingTailRate]
    nlinarith
  have hSum : α+exp (-(m:ℝ)/20)≤ω := by linarith [add_le_add hα hf]
  refine ⟨hSum,?_,exp_le_one_iff.mpr (by nlinarith [currentPreprocessingTailRate_pos])⟩
  have hκ : Cloud.Revised.falseHitRate-κ=κ := by unfold κ; ring
  rw [hκ]
  have hFour : (4:ℝ)≤exp (labeledAbsRate*m) := by
    have hh := exp_le_exp.mpr hcm
    have heq : exp (2*log (2:ℝ))=4 := by
      calc
        _ = (exp (log (2:ℝ)))^2 := by simpa only [Nat.cast_ofNat] using exp_nat_mul (log (2:ℝ)) 2
        _ = 4 := by rw [exp_log (by norm_num : (0:ℝ)<2)]; norm_num
    rwa [heq] at hh
  calc
    _ ≤ exp (labeledAbsRate*m)*exp (-κ*m) := mul_le_mul_of_nonneg_right hFour (exp_pos _).le
    _ = exp (labeledAbsRate*m+-κ*m) := (exp_add _ _).symm
    _ ≤ ω := by
      apply exp_le_exp.mpr
      dsimp [ω,currentPreprocessingTailRate]
      nlinarith

end DiffusionLower.CurrentManuscript
