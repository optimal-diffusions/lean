import SqrtDiffusion.CurrentMatching.WindowPreprocessingLarge
import SqrtDiffusion.CurrentMatching.WindowEmptyBatchFloor

/-! The half-mass consequence holds in every positive ambient dimension. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.CurrentManuscript Preprocessing

def boundedWindowCount : ℝ := 1+windowSizeRate*windowDimensionThreshold/log 2

def halfMassCountConstant : ℝ := min (1/(8*windowCoefficient)) (1/(8*boundedWindowCount))

theorem boundedWindowCount_ge_one : 1≤boundedWindowCount := by
  have hlog : 0<log 2 := log_pos (by norm_num)
  have hn := Nat.cast_nonneg (α:=ℝ) windowDimensionThreshold
  have hκ := windowSizeRate_pos
  unfold boundedWindowCount
  linarith [div_nonneg (mul_nonneg hκ.le hn) hlog.le]

theorem halfMassCountConstant_pos : 0<halfMassCountConstant := by
  have hB := boundedWindowCount_ge_one
  have hC := windowCoefficient_ge_one
  unfold halfMassCountConstant
  positivity

theorem criticalWindowCount_le_bounded {d : ℕ} (hd : 1≤d) (hd' : d≤windowDimensionThreshold)
    {esc : ℝ} (he : 0<esc) (he1 : esc≤1) :
    criticalWindowCount d esc windowSizeRate≤boundedWindowCount := by
  have hlog : 0<log 2 := log_pos (by norm_num)
  have hκ := windowSizeRate_pos
  have hL := (current_window_reserves hd he he1).1
  have hw : 1≤currentWindowWidth d esc := by
    unfold currentWindowWidth
    nlinarith [sqrt_nonneg ((d:ℝ)*currentScoreLog esc)]
  have hN : (currentSizeCount d windowSizeRate:ℝ)≤boundedWindowCount := by
    have hfloor := Nat.floor_le (show 0≤windowSizeRate*(d:ℝ)/log 2 by positivity)
    have hdR : (d:ℝ)≤windowDimensionThreshold := by exact_mod_cast hd'
    unfold currentSizeCount boundedWindowCount
    push_cast
    have H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdR hκ.le) hlog.le
    linarith
  exact max_le boundedWindowCount_ge_one ((div_le_self (Nat.cast_nonneg _) hw).trans hN)

theorem preprocessing_total_constant_floor {d N : ℕ} (hd : 1≤d) {δ esc τ : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (he : 0≤esc) (hAcc : τ≤(1/2:ℝ)^N/4)
    (T : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (1/8)≤(N:ℝ≥0∞)+publicFreshCountOn T S := by
  cases N with
  | zero =>
      simpa only [Nat.cast_zero,zero_add] using
        public_empty_batch_floor hd hδ hδ1 he (by simpa only [pow_zero,one_div] using hAcc)
          T S hClass hTerm hRisk
  | succ N =>
      calc
        ENNReal.ofReal (1/8)≤1 := by norm_num
        _≤(N+1:ℕ) := by exact_mod_cast Nat.succ_pos N
        _≤(N+1:ℕ)+publicFreshCountOn T S := le_self_add

theorem preprocessing_window_half_mass_all_dimensions {d N : ℕ} (hd : 1≤d)
    {esc τ δ : ℝ} (he : 0<esc) (he1 : esc≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hτ : 0≤τ)
    (hAcc : τ≤(1/2:ℝ)^N/4) (T : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (halfMassCountConstant*criticalWindowCount d esc windowSizeRate)≤
      (N:ℝ≥0∞)+publicFreshCountOn T S := by
  have hK : 0≤criticalWindowCount d esc windowSizeRate := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  by_cases hLarge : windowDimensionThreshold≤d
  · apply (ENNReal.ofReal_le_ofReal (show halfMassCountConstant*criticalWindowCount d esc windowSizeRate≤
        criticalWindowCount d esc windowSizeRate/(8*windowCoefficient) from ?_)).trans
      (preprocessing_window_half_mass_large hLarge he he1 hδ hδ1 hτ hAcc T S hClass hTerm hRisk)
    simpa only [halfMassCountConstant,div_eq_mul_inv,mul_comm,one_mul] using
      mul_le_mul_of_nonneg_right (min_le_left (1/(8*windowCoefficient)) (1/(8*boundedWindowCount))) hK
  · apply (ENNReal.ofReal_le_ofReal (show halfMassCountConstant*criticalWindowCount d esc windowSizeRate≤(1:ℝ)/8 from ?_)).trans
      (preprocessing_total_constant_floor hd hδ hδ1 he.le hAcc T S hClass hTerm hRisk)
    have hB : 0<boundedWindowCount := lt_of_lt_of_le zero_lt_one boundedWindowCount_ge_one
    calc
      _≤(1/(8*boundedWindowCount))*boundedWindowCount := mul_le_mul
        (min_le_right (1/(8*windowCoefficient)) (1/(8*boundedWindowCount)))
        (criticalWindowCount_le_bounded hd (by omega) he he1) hK (by positivity)
      _=1/8 := by field_simp

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
