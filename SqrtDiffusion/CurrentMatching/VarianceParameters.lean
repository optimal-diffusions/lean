import DiffusionLower.Revision20261203.PreprocessingSineCalibrated

/-! Literal parameters of the current variance remark. Its larger public
frequency spacing gives a one-sided lower comparison with the actual sine grid. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace SqrtDiffusion.CurrentMatching.VariancePreprocessing
open DiffusionLower DiffusionLower.Revision20261203

def Cfreq : ℝ := 80000000*(1+sineAbsCutoffLip)
def frequencyScale (d : ℕ) (esc : ℝ) : ℝ := Cfreq*(d:ℝ)^2/esc
def minFrequency (d : ℕ) (esc : ℝ) : ℝ := (frequencyScale d esc)^2
def spacing (d : ℕ) (esc : ℝ) : ℝ := Cfreq*sqrt (log (frequencyScale d esc))/esc
def gridCount (d : ℕ) (esc δ : ℝ) : ℕ :=
  1+⌊log (1/(10*minFrequency d esc*sqrt δ))/log (spacing d esc)⌋₊

theorem Cfreq_ge : (80000000:ℝ)≤Cfreq := by
  dsimp [Cfreq]
  nlinarith [sineAbsCutoffLip_spec.1]

theorem Cfreq_pos : 0<Cfreq := lt_of_lt_of_le (by norm_num) Cfreq_ge

theorem frequencyScale_old (r : ℕ) (esc : ℝ) : frequencyScale (r+1) esc=sinePaperA r esc := rfl

theorem minFrequency_old (r : ℕ) (esc : ℝ) : minFrequency (r+1) esc=sinePaperM r esc := rfl

theorem spacing_old_le (r : ℕ) {esc : ℝ} (he : 0<esc) : sinePaperB r esc≤spacing (r+1) esc := by
  apply div_le_div_of_nonneg_right _ he.le
  exact mul_le_mul_of_nonneg_right (by linarith [Cfreq_ge] : (1024:ℝ)≤Cfreq) (sqrt_nonneg _)

theorem old_spacing_gt_one (r : ℕ) {esc : ℝ} (he : 0<esc) (he1 : esc≤1) : 1<sinePaperB r esc := by
  have H := sine_abs_scale_numeric r he he1 sineAbsCutoffLip_spec.1
  exact H.2.2.2.2.2.2.2.1.trans_le (sinePaperB_ge_primitive r he he1)

theorem spacing_gt_one (r : ℕ) {esc : ℝ} (he : 0<esc) (he1 : esc≤1) : 1<spacing (r+1) esc :=
  (old_spacing_gt_one r he he1).trans_le (spacing_old_le r he)

theorem gridCount_le_old (r : ℕ) {esc δ : ℝ} (he : 0<esc) (he1 : esc≤1)
    (hδ : 0<δ) (hD : 10*minFrequency (r+1) esc*sqrt δ≤1) :
    gridCount (r+1) esc δ≤sinePaperK r esc δ := by
  have hC := Cfreq_pos
  have hA : 0<frequencyScale (r+1) esc := by unfold frequencyScale; positivity
  have hx : 0<10*minFrequency (r+1) esc*sqrt δ := by unfold minFrequency; positivity
  have hn : 0≤log (1/(10*minFrequency (r+1) esc*sqrt δ)) :=
    log_nonneg ((le_div_iff₀ hx).2 (by simpa using hD))
  have hOld : 0<log (sinePaperB r esc) := log_pos (old_spacing_gt_one r he he1)
  have hlog : log (sinePaperB r esc)≤log (spacing (r+1) esc) :=
    log_le_log (lt_trans (by norm_num) (old_spacing_gt_one r he he1)) (spacing_old_le r he)
  unfold gridCount sinePaperK sineCalibratedGridCount
  rw [← minFrequency_old r esc]
  exact Nat.add_le_add_left (Nat.floor_mono (div_le_div_of_nonneg_left hn hOld hlog)) 1

end SqrtDiffusion.CurrentMatching.VariancePreprocessing
