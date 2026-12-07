import SqrtDiffusion.Algorithm.DigestionCalibration
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The actual confidence logarithm, exact horizon, and two-regime count,
uniform in the ambient dimension and without a dimension--eta relation. -/
noncomputable section
open Real
namespace SqrtDiffusion.Algorithm.Digestion

def Parameters.baseLog (p : Parameters) (d : ℕ) : ℝ :=
  Real.log (2*(d:ℝ)/(p.eta*p.delta*p.epsilon))

theorem Parameters.literal_log_geometry (p : Parameters) {d : ℕ} (hd : 1 ≤ d)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1)
    (hε : 0 < p.epsilon) (hε1 : p.epsilon ≤ 1) :
    let L := p.baseLog d
    let T := (p.config d).b-(p.config d).a
    (1/2:ℝ) ≤ L ∧ -Real.log (p.epsilon/2) ≤ L ∧ (d:ℝ) ≤ Real.exp L ∧
      Real.log 2 ≤ T ∧ T ≤ L ∧
      1 ≤ Real.log (Real.exp 1/p.eta) ∧ Real.log (Real.exp 1/p.eta) ≤ 2*L ∧
      (T < 1 → d ≤ 2) := by
  intro L T
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by positivity
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hδlog := Real.log_nonpos hδ.le hδ1
  have hηlog := Real.log_nonpos hη.le hη1
  have hεlog := Real.log_nonpos hε.le hε1
  have hdlog := Real.log_nonneg hd1
  have hFour : Real.log (4:ℝ) = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have heL : L = Real.log 2+Real.log d-Real.log p.eta-Real.log p.delta-Real.log p.epsilon := by
    unfold L Parameters.baseLog
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) hd0.ne',
      Real.log_mul (by positivity) hε.ne',Real.log_mul hη.ne' hδ.ne']
    ring
  have heT : T = Real.log 2+(1/2:ℝ)*Real.log d-(1/2:ℝ)*Real.log p.delta-Real.log p.epsilon := by
    change -Real.log p.delta/2-(-Real.log (4*(d:ℝ)/p.epsilon^2)/2) = _
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) hd0.ne',
      Real.log_pow,hFour]
    ring
  have hes : Real.log (Real.exp 1/p.eta) = 1-Real.log p.eta := by
    rw [Real.log_div (Real.exp_pos _).ne' hη.ne',Real.log_exp]
  have hehalf : -Real.log (p.epsilon/2) = Real.log 2-Real.log p.epsilon := by
    rw [Real.log_div hε.ne' (by norm_num)]
    ring
  have hExp : (d:ℝ) ≤ Real.exp L := by
    rw [← Real.exp_log hd0]
    exact Real.exp_le_exp.mpr (by linarith only [heL,h2,hδlog,hηlog,hεlog])
  refine ⟨by linarith only [heL,h2,hδlog,hηlog,hεlog,hdlog],
    by linarith only [hehalf,heL,hδlog,hηlog,hdlog], hExp,
    by linarith only [heT,hδlog,hεlog,hdlog],
    by linarith only [heT,heL,hδlog,hηlog,hdlog],
    by linarith only [hes,hηlog],by linarith only [heL,hes,h2,hδlog,hηlog,hεlog,hdlog],?_⟩
  intro hT
  have hld : Real.log (4*(d:ℝ)) ≤ 2*T := by
    rw [Real.log_mul (by norm_num) hd0.ne', hFour]
    linarith only [heT,hδlog,hεlog]
  have hl := Real.exp_le_exp.mpr hld
  rw [Real.exp_log (by positivity)] at hl
  have hu : Real.exp (2*T) < 9 := by
    refine (Real.exp_lt_exp.mpr (show 2*T < 1+1 by linarith only [hT])).trans ?_
    rw [Real.exp_add]
    have hp := mul_pos (sub_pos.mpr Real.exp_one_lt_three)
      (show 0 < 3+Real.exp 1 by positivity)
    nlinarith only [hp]
  have hdR : (d:ℝ) < 3 := by linarith only [hl,hu]
  have hdN : d < 3 := by exact_mod_cast hdR
  omega

end SqrtDiffusion.Algorithm.Digestion
