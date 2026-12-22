import DiffusionLower.CurrentManuscript.TailPairUniformLog
import DiffusionLower.CurrentManuscript.TailPairAccuracySmall
import DiffusionLower.CurrentManuscript.CommonFieldAlgorithms

/-! Full-range necessary accuracy, including arbitrary functions of the complete score field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

def currentNecessaryTVConstant : ℝ :=
  10240/currentTailSmallWeight+50/currentTailAccuracyThreshold^2

def currentNecessaryHellingerConstant : ℝ :=
  81920+50*(1-Real.log currentTailAccuracyThreshold)/currentTailAccuracyThreshold^2

theorem currentTailAccuracyThreshold_le_one : currentTailAccuracyThreshold ≤ 1 := by
  unfold currentTailAccuracyThreshold
  linarith [currentTailSmallWeight_le_one]

theorem currentNecessaryTVConstant_pos : 0 < currentNecessaryTVConstant := by
  unfold currentNecessaryTVConstant
  positivity [currentTailSmallWeight_pos, currentTailAccuracyThreshold_pos]

theorem currentNecessaryHellingerConstant_pos : 0 < currentNecessaryHellingerConstant := by
  have hlog := Real.log_nonpos currentTailAccuracyThreshold_pos.le currentTailAccuracyThreshold_le_one
  have hA : 0 ≤ 1-Real.log currentTailAccuracyThreshold := by linarith
  unfold currentNecessaryHellingerConstant
  have hn : 0 ≤ 50*(1-Real.log currentTailAccuracyThreshold)/currentTailAccuracyThreshold^2 := by positivity
  linarith

private theorem constant_scaled_accuracy {a T ε : ℝ} (ha : 0 ≤ a) (hT : 0 < T) (hε : T ≤ ε) :
    a ≤ (a/T^2)*ε^2 := by
  have hsq : T^2 ≤ ε^2 := pow_le_pow_left₀ hT.le hε 2
  have hh := mul_le_mul_of_nonneg_left hsq (div_nonneg ha (sq_nonneg T))
  have heq : (a/T^2)*T^2=a := div_mul_cancel₀ a (sq_pos_of_pos hT).ne'
  rwa [heq] at hh

theorem necessary_accuracy_pair_tv {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ esc) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hC : 129 ≤ C) (S : Set (Input d d δ esc))
    (hClass : allTimeEstimatorClass d d δ esc C ⊆ S) (hG : PairTVGuarantee S ε) :
    esc^2*Real.log (Real.exp 1*(d:ℝ)/δ) ≤ currentNecessaryTVConstant*ε^2 := by
  by_cases hs : ε ≤ currentTailAccuracyThreshold
  · have hb := necessary_accuracy_pair_tv_small hd hδ hδ' hε hs hC S hClass hG
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
    unfold currentNecessaryTVConstant
    have hn : 0 ≤ 50/currentTailAccuracyThreshold^2 := by positivity
    linarith
  · have hb := necessary_accuracy_pair_tv_log_constant hd hδ hδ' he hC hε' S hClass hG
    have hc := constant_scaled_accuracy (by norm_num : (0:ℝ) ≤ 50) currentTailAccuracyThreshold_pos (le_of_not_ge hs)
    apply hb.trans (hc.trans _)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
    unfold currentNecessaryTVConstant
    have hn : 0 ≤ 10240/currentTailSmallWeight := by positivity [currentTailSmallWeight_pos]
    linarith

theorem necessary_accuracy_pair_hellinger {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ esc) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hC : 129 ≤ C) (S : Set (Input d d δ esc))
    (hClass : allTimeEstimatorClass d d δ esc C ⊆ S) (hG : PairHellingerGuarantee S ε) :
    esc^2*Real.log ((d:ℝ)/(δ*ε)) ≤ currentNecessaryHellingerConstant*ε^2 := by
  have hT := currentTailAccuracyThreshold_pos
  have hlogT : Real.log currentTailAccuracyThreshold ≤ 0 :=
    Real.log_nonpos hT.le currentTailAccuracyThreshold_le_one
  have hA : 0 ≤ 1-Real.log currentTailAccuracyThreshold := by linarith
  by_cases hs : ε ≤ currentTailAccuracyThreshold
  · have hb := necessary_accuracy_pair_hellinger_small hd hδ hδ' hε hs hC S hClass hG
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
    unfold currentNecessaryHellingerConstant
    have hn : 0 ≤ 50*(1-Real.log currentTailAccuracyThreshold)/currentTailAccuracyThreshold^2 := by positivity
    linarith
  · have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℝ) < d := by linarith
    have hD : 0 ≤ Real.log ((d:ℝ)/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    have hL : Real.log ((d:ℝ)/(δ*ε))=Real.log ((d:ℝ)/δ)-Real.log ε := by
      rw [show (d:ℝ)/(δ*ε)=((d:ℝ)/δ)/ε by ring,Real.log_div (div_pos hd0 hδ).ne' hε.ne']
    have hlogε : Real.log currentTailAccuracyThreshold ≤ Real.log ε :=
      Real.log_le_log hT (le_of_not_ge hs)
    have hcmp : Real.log ((d:ℝ)/(δ*ε)) ≤
        (1-Real.log currentTailAccuracyThreshold)*Real.log (Real.exp 1*(d:ℝ)/δ) := by
      rw [hL,log_physical_tv_scale hd0 hδ]
      nlinarith [mul_nonneg hD (neg_nonneg.mpr hlogT)]
    have hb := necessary_accuracy_pair_tv_log_constant hd hδ hδ' he hC hε' S hClass
      (PairHellingerGuarantee.toTV S hG hε.le)
    have hb' : esc^2*Real.log ((d:ℝ)/(δ*ε)) ≤ 50*(1-Real.log currentTailAccuracyThreshold) := by
      calc
        _ ≤ esc^2*((1-Real.log currentTailAccuracyThreshold)*Real.log (Real.exp 1*(d:ℝ)/δ)) :=
          mul_le_mul_of_nonneg_left hcmp (sq_nonneg esc)
        _ = (esc^2*Real.log (Real.exp 1*(d:ℝ)/δ))*(1-Real.log currentTailAccuracyThreshold) := by ring
        _ ≤ 50*(1-Real.log currentTailAccuracyThreshold) := mul_le_mul_of_nonneg_right hb hA
    have hc := constant_scaled_accuracy (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) hA) hT (le_of_not_ge hs)
    apply hb'.trans (hc.trans _)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
    unfold currentNecessaryHellingerConstant
    linarith

end DiffusionLower.CurrentManuscript
