import DiffusionLower.CurrentManuscript.TailPairModerate
import DiffusionLower.CurrentManuscript.GaussianEstimatorClass
import DiffusionLower.CurrentManuscript.TailAccuracyCalibration

/-! A uniform logarithmic obstruction for any common-field output rule. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

theorem necessary_accuracy_pair_tv_log_constant {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ esc)
    (hC : 129 ≤ C) (hε : ε ≤ 1/10)
    (S : Set (Input d d δ esc)) (hClass : allTimeEstimatorClass d d δ esc C ⊆ S)
    (hG : PairTVGuarantee S ε) :
    esc^2*Real.log (Real.exp 1*(d:ℝ)/δ) ≤ 50 := by
  let J := Real.log (Real.sqrt (d:ℝ)/(Real.sqrt δ/4))
  let L := Real.log (Real.exp 1*(d:ℝ)/δ)
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hD : 0 ≤ Real.log ((d:ℝ)/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hL : 0 < L := by rw [show L=1+Real.log ((d:ℝ)/δ) from log_physical_tv_scale hd0 hδ]; linarith
  have hLJ : L ≤ 2*J := by
    have hh := currentTailSpan_eq hd0 hδ (by norm_num : (0:ℝ)<1/4)
    have hlog : Real.log ((1:ℝ)/4)=-2*Real.log 2 := by
      rw [one_div,Real.log_inv,show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
      norm_num
    have he : J=(1/2)*Real.log ((d:ℝ)/δ)+2*Real.log 2 := by
      simp only [currentTailSpan,currentTailRadius,show 4*((1:ℝ)/4)=1 by norm_num,div_one] at hh
      rw [hlog] at hh
      change J=_ at hh
      linarith
    rw [show L=1+Real.log ((d:ℝ)/δ) from log_physical_tv_scale hd0 hδ,he]
    linarith [Real.log_two_gt_d9]
  by_cases hJ : 100 ≤ J
  · have hs : Real.sqrt δ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ'
    have hdS : (1:ℝ) ≤ Real.sqrt d := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdR
    have haR : Real.sqrt δ/4 < Real.sqrt d := by linarith
    have hEsc := necessary_accuracy_pair_moderate_log hd hδ hδ' haR le_rfl hJ hC hε S hClass hG
    have hJ0 : 0 < J := by linarith
    have hratio : L/(4*J) ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 4*J)).mpr (by linarith)
    calc
      _ ≤ (5/(4*J))*L := mul_le_mul_of_nonneg_right hEsc.le hL.le
      _ = 5*(L/(4*J)) := by ring
      _ ≤ 5*(1/2) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ ≤ 50 := by norm_num
  · have hEsc := necessary_accuracy_pair_constant hd hδ hδ' (by linarith : 1 ≤ C) hε S hClass hG
    have hEsq : esc^2 ≤ 1/4 := by nlinarith
    have hL200 : L ≤ 200 := by linarith
    exact (mul_le_mul_of_nonneg_right hEsq hL.le).trans (by nlinarith)

end DiffusionLower.CurrentManuscript
