import SqrtDiffusion.CurrentMatching.VarianceParameters

/-! Explicit logarithmic bounds for a polynomial score tolerance. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace SqrtDiffusion.CurrentMatching.VariancePreprocessing

def polyP (a : ℝ) : ℝ := log Cfreq+2+a
def polyU (a : ℝ) : ℝ := log 10+2*polyP a
def polyV (a : ℝ) : ℝ := log Cfreq+polyP a/2+a

theorem log_Cfreq_ge_one : (1:ℝ)≤log Cfreq :=
  (le_log_iff_exp_le Cfreq_pos).2 (exp_one_lt_d9.le.trans (by linarith [Cfreq_ge]))

theorem log_dimension_ge_one {d : ℕ} (hd : 3≤d) : (1:ℝ)≤log (d:ℝ) := by
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd
  exact (le_log_iff_exp_le (by positivity : (0:ℝ)<d)).2
    (exp_one_lt_d9.le.trans (by linarith))

theorem poly_constants_pos {a : ℝ} (ha : 0<a) : 0<polyP a ∧ 0<polyU a ∧ 0<polyV a := by
  have hc := log_Cfreq_ge_one
  have h10 : (0:ℝ)≤log 10 := log_nonneg (by norm_num)
  dsimp [polyP,polyU,polyV]
  constructor
  · linarith
  constructor <;> linarith

theorem log_parameter_bounds {d : ℕ} (hd : 3≤d) {esc a : ℝ}
    (he : 0<esc) (he1 : esc≤1) (_ha : 0<a) (heLog : log esc = -a*log (d:ℝ)) :
    log (frequencyScale d esc)≤polyP a*log (d:ℝ) ∧
    log (10*minFrequency d esc)≤polyU a*log (d:ℝ) ∧
    log (spacing d esc)≤polyV a*log (d:ℝ) ∧ 1<spacing d esc := by
  have hdR : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hd0 : (0:ℝ)<d := by positivity
  have hc := Cfreq_pos
  have hL := log_dimension_ge_one hd
  have hcl := log_Cfreq_ge_one
  have hA : 0<frequencyScale d esc := by unfold frequencyScale; positivity
  have hM : 0<minFrequency d esc := by unfold minFrequency; positivity
  have hCA : Cfreq≤frequencyScale d esc := by
    apply (le_div_iff₀ he).2
    have hpow : (1:ℝ)≤(d:ℝ)^2 := one_le_pow₀ hdR
    nlinarith [mul_le_mul_of_nonneg_left hpow hc.le,mul_le_mul_of_nonneg_left he1 hc.le]
  have hLA : 1≤log (frequencyScale d esc) := hcl.trans (log_le_log hc hCA)
  have hLA0 : 0<log (frequencyScale d esc) := by linarith
  have hlogA : log (frequencyScale d esc)=log Cfreq+2*log (d:ℝ)-log esc := by
    rw [frequencyScale,log_div (mul_ne_zero hc.ne' (pow_ne_zero _ hd0.ne')) he.ne',
      log_mul hc.ne' (pow_ne_zero _ hd0.ne'),log_pow]
    norm_num
  have hAupper : log (frequencyScale d esc)≤polyP a*log (d:ℝ) := by
    rw [hlogA,heLog]
    dsimp [polyP]
    nlinarith
  have hMlog : log (10*minFrequency d esc)=log 10+2*log (frequencyScale d esc) := by
    rw [log_mul (by norm_num) hM.ne',minFrequency,log_pow]
    norm_num
  have hMupper : log (10*minFrequency d esc)≤polyU a*log (d:ℝ) := by
    rw [hMlog]
    have h10 : (0:ℝ)≤log 10 := log_nonneg (by norm_num)
    dsimp [polyU]
    nlinarith
  have hBLog : log (spacing d esc)=log Cfreq+log (log (frequencyScale d esc))/2-log esc := by
    rw [spacing,log_div (mul_ne_zero hc.ne' (sqrt_pos.mpr hLA0).ne') he.ne',
      log_mul hc.ne' (sqrt_pos.mpr hLA0).ne',log_sqrt hLA0.le]
  have hlogLA : log (log (frequencyScale d esc))≤log (frequencyScale d esc) :=
    (log_le_sub_one_of_pos hLA0).trans (sub_le_self _ (by norm_num))
  have hBupper : log (spacing d esc)≤polyV a*log (d:ℝ) := by
    rw [hBLog,heLog]
    dsimp [polyV]
    nlinarith
  have hBgt : 1<spacing d esc := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    exact spacing_gt_one r he he1
  exact ⟨hAupper,hMupper,hBupper,hBgt⟩

end SqrtDiffusion.CurrentMatching.VariancePreprocessing
