import SqrtDiffusion.CurrentMatching.VarianceLogBounds
import SqrtDiffusion.CurrentMatching.VarianceFinite

/-! Quantified polynomial-tolerance specialization of the printed grid,
including its smoothing admissibility condition. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.VariancePreprocessing
open DiffusionLower DiffusionLower.CurrentManuscript Preprocessing

theorem log_numerator {M δ : ℝ} (hM : 0<M) (hδ : 0<δ) :
    log (1/(10*M*sqrt δ))=log (1/δ)/2-log (10*M) := by
  simp only [one_div,log_inv]
  rw [log_mul (by positivity : 10*M≠0) (sqrt_pos.mpr hδ).ne',log_sqrt hδ.le]
  ring

theorem polynomial_grid_rate {d : ℕ} (hd : 3≤d) {a δ : ℝ} (ha : 0<a)
    (hδ : 0<δ) (hδ1 : δ≤1)
    (hScale : 4*polyU a*log (d:ℝ)≤log (1/δ)) :
    let esc := (d:ℝ)^(-a)
    10*minFrequency d esc*sqrt δ≤1 ∧
      log (1/δ)/(4*polyV a*log (d:ℝ))≤(gridCount d esc δ:ℝ) := by
  intro esc
  have hdR : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hd0 : (0:ℝ)<d := by positivity
  have he : 0<esc := rpow_pos_of_pos hd0 _
  have he1 : esc≤1 := rpow_le_one_of_one_le_of_nonpos hdR (by linarith : -a≤0)
  have heLog : log esc = -a*log (d:ℝ) := log_rpow hd0 _
  have hL := log_dimension_ge_one hd
  have hBounds := log_parameter_bounds hd he he1 ha heLog
  have hM : 0<minFrequency d esc := by
    have hc := Cfreq_pos
    unfold minFrequency frequencyScale
    positivity
  have hx : 0<10*minFrequency d esc*sqrt δ := by positivity
  have hT : 0≤log (1/δ) := log_nonneg ((le_div_iff₀ hδ).2 (by linarith))
  have hNum : log (1/δ)/4≤log (1/(10*minFrequency d esc*sqrt δ)) := by
    rw [log_numerator hM hδ]
    linarith [hBounds.2.1]
  have hNum0 : 0≤log (1/(10*minFrequency d esc*sqrt δ)) := (by positivity : 0≤log (1/δ)/4).trans hNum
  have hD : 10*minFrequency d esc*sqrt δ≤1 := by
    have hi := (log_nonneg_iff (one_div_pos.mpr hx)).1 hNum0
    simpa only [one_mul] using (le_div_iff₀ hx).1 hi
  have hV : 0<polyV a := (poly_constants_pos ha).2.2
  have hDen : 0<polyV a*log (d:ℝ) := by positivity
  have hB : 0<log (spacing d esc) := log_pos hBounds.2.2.2
  have hFloor : log (1/(10*minFrequency d esc*sqrt δ))/log (spacing d esc) ≤
      (gridCount d esc δ:ℝ) := by
    have hf := (Nat.lt_floor_add_one (log (1/(10*minFrequency d esc*sqrt δ))/log (spacing d esc))).le
    simpa only [gridCount,Nat.cast_add,Nat.cast_one,add_comm] using hf
  refine ⟨hD,?_⟩
  calc
    log (1/δ)/(4*polyV a*log (d:ℝ)) = (log (1/δ)/4)/(polyV a*log (d:ℝ)) := by ring
    _ ≤ log (1/(10*minFrequency d esc*sqrt δ))/(polyV a*log (d:ℝ)) :=
      div_le_div_of_nonneg_right hNum hDen.le
    _ ≤ log (1/(10*minFrequency d esc*sqrt δ))/log (spacing d esc) :=
      div_le_div_of_nonneg_left hNum0 hB hBounds.2.2.1
    _ ≤ _ := hFloor

theorem polynomial_variance_lower {d N : ℕ} (hd : 3≤d) {a δ : ℝ} (ha : 0<a)
    (hδ : 0<δ) (hδ1 : δ≤1)
    (hScale : 4*polyU a*log (d:ℝ)≤log (1/δ))
    (hData : 2*(N:ℝ)≤(1/4:ℝ)*(2:ℝ)^(d-1))
    (A : PublicTwoStage d N) (S : Set (Input d d δ ((d:ℝ)^(-a))))
    (hClass : allTimePointwiseClass d d δ ((d:ℝ)^(-a)) ⊆ S)
    (hTerm : ∀ I∈S, publicTerminates A I)
    (hRisk : ∀ I∈S, publicConditionalLoss false A I≤(1:ℝ)/100) :
    ENNReal.ofReal (log (1/δ)/(480*polyV a*log (d:ℝ)))≤publicFreshCountOn A S := by
  have hdR : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hd0 : (0:ℝ)<d := by positivity
  have he : 0<(d:ℝ)^(-a) := rpow_pos_of_pos hd0 _
  have he1 : (d:ℝ)^(-a)≤1 := rpow_le_one_of_one_le_of_nonpos hdR (by linarith : -a≤0)
  have hr := polynomial_grid_rate hd ha hδ hδ1 hScale
  have hfinite := current_variance_lower hd hδ hδ1 he he1 hr.1 hData A S hClass hTerm hRisk
  apply (ENNReal.ofReal_le_ofReal ?_).trans hfinite
  calc
    log (1/δ)/(480*polyV a*log (d:ℝ)) = (log (1/δ)/(4*polyV a*log (d:ℝ)))/120 := by ring
    _ ≤ (gridCount d ((d:ℝ)^(-a)) δ:ℝ)/120 := div_le_div_of_nonneg_right hr.2 (by norm_num)

end SqrtDiffusion.CurrentMatching.VariancePreprocessing
