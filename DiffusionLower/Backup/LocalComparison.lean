import DiffusionLower.Backup.LocalScoreError
import DiffusionLower.Backup.PhysicalApproxKernel
import DiffusionLower.Backup.IdealClippingMajorant

/-! # Actual conditional comparison for the measurable approximate score
L3 of the independently reviewed local-majorant contract, released on
2026-10-17. All score-value tests remain bounded until their true reverse
conditional error has been proved integrable. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup
variable {d : ℕ}

theorem approxCenter_sub_idealCenter (π : Measure (Euc d)) (f : Query d → Euc d)
    (t delta : ℝ) (y : Euc d) :
    approxCenter f t delta y-idealCenter π t delta y = delta • physicalScoreError π f (t+delta) y := by
  unfold approxCenter idealCenter physicalScoreError
  module

theorem center_shift_sq_div_variance (π : Measure (Euc d)) (f : Query d → Euc d)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    ‖approxCenter f t delta y-idealCenter π t delta y‖^2/reverseVariance t delta =
      (delta*(t+delta)/t)*‖physicalScoreError π f (t+delta) y‖^2 := by
  rw [approxCenter_sub_idealCenter,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  unfold reverseVariance
  field_simp

theorem integral_scoreValueTest_reverse_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d)
    (hR : reverseScoreError π f t delta y ≠ ∞) :
    (∫ x, scoreValueTest π f t delta 1 y x ∂reverseKernel π t delta y) ≤
      6*reverseVariance t delta*(∫ x, ‖physicalScoreError π f t x‖^2 ∂reverseKernel π t delta y)+
      6*reverseVariance t delta*(t+delta)^2/t^2*‖physicalScoreError π f (t+delta) y‖^2 := by
  let := reverseKernel_isMarkov π ht hd
  have hRi := reverseScoreError_integrable π hπ hf ht y hR
  have hm := measurable_scoreValueTest_fixed π hπ hf ht hd 1 y
  have hi : Integrable (scoreValueTest π f t delta 1 y) (reverseKernel π t delta y) :=
    integrable_of_abs_bounded _ hm (fun x => by
      rw [abs_of_nonneg (scoreValueTest_bounds π f ht hd 1 y x).1]
      exact (scoreValueTest_bounds π f ht hd 1 y x).2)
  have hbig := (hRi.const_mul (6*reverseVariance t delta)).add
    (integrable_const (6*reverseVariance t delta*(t+delta)^2/t^2*‖physicalScoreError π f (t+delta) y‖^2))
  have hh := integral_mono hi hbig (fun x => min_le_right _ _)
  simp only [Pi.add_apply] at hh
  simpa only [integral_add (hRi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] using hh

/-- The actual potential discrepancy under the original ideal clipped row. -/
theorem integral_physicalApproxPotential_diff_sq_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d)
    (hR : reverseScoreError π f t delta y ≠ ∞)
    (hKL : klDiv (reverseKernel π t delta y) (idealClippedKernel π t delta 1 y) ≠ ∞) :
    (∫ x, (physicalApproxPotential f t delta 1 y x-idealClippedPotential π t delta 1 y x)^2
      ∂idealClippedKernel π t delta 1 y) ≤
      16*(‖approxCenter f t delta y-idealCenter π t delta y‖^2/reverseVariance t delta)+
      24*Real.exp 4*reverseVariance t delta*
        (∫ x, ‖physicalScoreError π f t x‖^2 ∂reverseKernel π t delta y)+
      24*Real.exp 4*reverseVariance t delta*(t+delta)^2/t^2*‖physicalScoreError π f (t+delta) y‖^2+
      16*Real.exp 4*(klDiv (reverseKernel π t delta y) (idealClippedKernel π t delta 1 y)).toReal := by
  let ν := idealClippedKernel π t delta 1 y
  let ρ := reverseKernel π t delta y
  let h0 := idealClippedPotential π t delta 1 y
  let hm := approxPotential f t delta 1 y (idealCenter π t delta y)
  let h1 := physicalApproxPotential f t delta 1 y
  let := idealClippedKernel_isMarkov π hπ ht hd (by norm_num : (0:ℝ) ≤ 1)
  let := reverseKernel_isMarkov π ht hd
  have hh0 : Measurable h0 := (measurable_idealClippedPotential π hπ ht hd 1).comp
    (show Measurable (fun x : Euc d => (y,x)) from measurable_const.prodMk measurable_id)
  have hhm : Measurable hm := (measurable_approxPotential hf t delta 1).comp
    (show Measurable (fun x : Euc d => (y,(idealCenter π t delta y,x))) by fun_prop)
  have hh1 : Measurable h1 := (measurable_physicalApproxPotential hf t delta 1).comp
    (show Measurable (fun x : Euc d => (y,x)) from measurable_const.prodMk measurable_id)
  have hb0 : ∀ x, |h0 x| ≤ 1 := idealClippedPotential_bound π ht (by norm_num) y
  have hbm : ∀ x, |hm x| ≤ 1 := approxPotential_abs_le hf t delta (by norm_num) y (idealCenter π t delta y)
  have hb1 : ∀ x, |h1 x| ≤ 1 := physicalApproxPotential_bound hf t delta (by norm_num) y
  have hsqi (a b : Euc d → ℝ) (ha : Measurable a) (hb : Measurable b)
      (hba : ∀ x, |a x| ≤ 1) (hbb : ∀ x, |b x| ≤ 1) :
      Integrable (fun x => (a x-b x)^2) ν :=
    integrable_of_abs_bounded ν ((ha.sub hb).pow_const 2) (B := 4) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hab := (abs_sub (a x) (b x)).trans (add_le_add (hba x) (hbb x))
      have hs := mul_self_le_mul_self (abs_nonneg (a x-b x)) (show |a x-b x| ≤ 2 by linarith)
      simpa only [← sq,sq_abs,show (2:ℝ)^2=4 by norm_num] using hs)
  have htriangle : (∫ x, (h1 x-h0 x)^2 ∂ν) ≤
      2*(∫ x, (h1 x-hm x)^2 ∂ν)+2*(∫ x, (hm x-h0 x)^2 ∂ν) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((hsqi h1 hm hh1 hhm hb1 hbm).const_mul 2) ((hsqi hm h0 hhm hh0 hbm hb0).const_mul 2)]
    apply integral_mono (hsqi h1 h0 hh1 hh0 hb1 hb0)
      (((hsqi h1 hm hh1 hhm hb1 hbm).const_mul 2).add ((hsqi hm h0 hhm hh0 hbm hb0).const_mul 2))
    intro x
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (h1 x-2*hm x+h0 x)]
  have hcenter : (∫ x, (h1 x-hm x)^2 ∂ν) ≤
      8*(‖approxCenter f t delta y-idealCenter π t delta y‖^2/reverseVariance t delta) := by
    have hp (x : Euc d) := approxPotential_center_change hf ht hd (by norm_num : (0:ℝ) ≤ 1)
      y x (idealCenter π t delta y) (approxCenter f t delta y)
    simp only [one_pow,mul_one,sq_abs] at hp
    have hh := integral_mono (hsqi h1 hm hh1 hhm hb1 hbm)
      (integrable_const (8*(‖approxCenter f t delta y-idealCenter π t delta y‖^2/reverseVariance t delta)))
      (fun x => by simpa only [h1,hm,physicalApproxPotential,mul_div_assoc] using hp x)
    simpa only [integral_const,probReal_univ,one_smul] using hh
  have hscore := approxPotential_score_value_le π hπ hf ht hd (by norm_num : (0:ℝ) ≤ 1) y
  have hg := measurable_scoreValueTest_fixed π hπ hf ht hd 1 y
  have htransfer := integral_bounded_test_le_reverse_kl ν ρ hg (by norm_num : (0:ℝ) ≤ 4)
    (fun x => (scoreValueTest_bounds π f ht hd 1 y x).1)
    (fun x => by simpa using (scoreValueTest_bounds π f ht hd 1 y x).2) hKL
  have htrue := integral_scoreValueTest_reverse_le π hπ hf ht hd y hR
  simp only [mul_one] at hscore
  change (∫ x, (hm x-h0 x)^2 ∂ν) ≤ Real.exp 4*(∫ x, scoreValueTest π f t delta 1 y x ∂ν) at hscore
  change (∫ x, (h1 x-h0 x)^2 ∂ν) ≤ _
  have hpositive := (Real.exp_pos (4:ℝ)).le
  change (∫ x, scoreValueTest π f t delta 1 y x ∂ρ) ≤ _ at htrue
  calc
    _ ≤ _ := htriangle
    _ ≤ 2*(8*(‖approxCenter f t delta y-idealCenter π t delta y‖^2/reverseVariance t delta))+
        2*(Real.exp 4*(2*(6*reverseVariance t delta*
          (∫ x, ‖physicalScoreError π f t x‖^2 ∂ρ)+
          6*reverseVariance t delta*(t+delta)^2/t^2*‖physicalScoreError π f (t+delta) y‖^2)+
          8*(klDiv ρ ν).toReal)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hcenter (by norm_num))
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hscore.trans (mul_le_mul_of_nonneg_left
        (htransfer.trans (by linarith)) hpositive)
    _ = _ := by ring

/-- Conditional KL comparison with explicit ideal and score coefficients. -/
theorem physicalApproxKernel_kl_le_of_ideal_bound (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d)
    (hR : reverseScoreError π f t delta y ≠ ∞) {J : ℝ} (hJ : 0 ≤ J)
    (hKL : klDiv (reverseKernel π t delta y) (idealClippedKernel π t delta 1 y) ≤ ENNReal.ofReal J) :
    klDiv (reverseKernel π t delta y) (physicalApproxKernel f t delta 1 y) ≤
      ENNReal.ofReal ((4+32*Real.exp 6)*J+
        48*Real.exp 6*reverseVariance t delta*
          (∫ x, ‖physicalScoreError π f t x‖^2 ∂reverseKernel π t delta y)+
        (48*Real.exp 6*reverseVariance t delta*(t+delta)^2/t^2+
          (32*Real.exp 2+Real.exp 4)*delta*(t+delta)/t)*‖physicalScoreError π f (t+delta) y‖^2) := by
  let := reverseKernel_isMarkov π ht hd
  let := idealClippedKernel_isMarkov π hπ ht hd (by norm_num : (0:ℝ) ≤ 1)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hreal : (klDiv (reverseKernel π t delta y) (idealClippedKernel π t delta 1 y)).toReal ≤ J := by
    simpa only [ENNReal.toReal_ofReal hJ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL
  have hs := integral_physicalApproxPotential_diff_sq_le π hπ hf ht hd y hR hfin
  have hcmp := klDiv_gaussian_bounded_tilts (reverseKernel π t delta y)
    (idealCenter π t delta y) (approxCenter f t delta y) (reverseVariance_pos ht hd)
    (by norm_num : (0:ℝ) ≤ 1)
    (h0 := idealClippedPotential π t delta 1 y) (h1 := physicalApproxPotential f t delta 1 y)
    ((measurable_idealClippedPotential π hπ ht hd 1).comp
      (show Measurable (fun x : Euc d => (y,x)) from measurable_const.prodMk measurable_id))
    ((measurable_physicalApproxPotential hf t delta 1).comp
      (show Measurable (fun x : Euc d => (y,x)) from measurable_const.prodMk measurable_id))
    (idealClippedPotential_bound π ht (by norm_num) y)
    (physicalApproxPotential_bound hf t delta (by norm_num) y)
  rw [← idealClippedKernel_apply π hπ ht hd 1 y,← physicalApproxKernel_apply hf ht hd 1 y] at hcmp
  simp only [mul_one] at hcmp
  have he : Real.exp 2*Real.exp 4=Real.exp 6 := by rw [← Real.exp_add]; norm_num
  have hshift := center_shift_sq_div_variance π f ht hd y
  have hv := (reverseVariance_pos ht hd).le
  have hRi : 0 ≤ ∫ x, ‖physicalScoreError π f t x‖^2 ∂reverseKernel π t delta y := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ _ := hcmp
    _ ≤ 4*ENNReal.ofReal J+ENNReal.ofReal (2*Real.exp 2*
        (16*(‖approxCenter f t delta y-idealCenter π t delta y‖^2/reverseVariance t delta)+
          24*Real.exp 4*reverseVariance t delta*(∫ x, ‖physicalScoreError π f t x‖^2 ∂reverseKernel π t delta y)+
          24*Real.exp 4*reverseVariance t delta*(t+delta)^2/t^2*‖physicalScoreError π f (t+delta) y‖^2+
          16*Real.exp 4*J))+
        ENNReal.ofReal (Real.exp 4*‖approxCenter f t delta y-idealCenter π t delta y‖^2/reverseVariance t delta) := by
      gcongr
      exact hs.trans (by gcongr)
    _ = _ := by
      rw [show (4 : ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [show Real.exp 4*‖approxCenter f t delta y-idealCenter π t delta y‖^2/reverseVariance t delta=
        Real.exp 4*(‖approxCenter f t delta y-idealCenter π t delta y‖^2/reverseVariance t delta) by ring,hshift]
      have he' : Real.exp 6=Real.exp 2*Real.exp 4 := he.symm
      rw [he']
      ring

end DiffusionLower.Backup
