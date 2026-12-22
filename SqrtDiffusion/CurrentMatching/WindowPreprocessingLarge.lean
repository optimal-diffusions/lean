import SqrtDiffusion.CurrentMatching.WindowPreprocessingRate

/-! One absolute dimension threshold discharges both printed specializations. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.CurrentManuscript Preprocessing

def windowDimensionThreshold : ℕ := max 1 ⌈24/windowFailureRate⌉₊

theorem window_large_gates {d : ℕ} (hd : windowDimensionThreshold≤d) :
    1≤d ∧ exp (-windowFailureRate*d/2)≤1/12 ∧ 3*exp (-windowFailureRate*d)≤1/8 := by
  have hd1 : 1≤d := (le_max_left _ _).trans hd
  have hceil : ⌈24/windowFailureRate⌉₊≤d := (le_max_right _ _).trans hd
  have hreal : (24:ℝ)/windowFailureRate≤d :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hprod : (24:ℝ)≤windowFailureRate*d := by
    simpa only [mul_comm] using (div_le_iff₀ windowFailureRate_pos).1 hreal
  have hExp : (12:ℝ)≤exp (windowFailureRate*d/2) := by
    have H := add_one_le_exp (windowFailureRate*d/2)
    linarith
  have hTiny : exp (-windowFailureRate*d/2)≤1/12 := by
    rw [show -windowFailureRate*(d:ℝ)/2=-(windowFailureRate*d/2) by ring,exp_neg,one_div]
    exact inv_anti₀ (by norm_num) hExp
  refine ⟨hd1,hTiny,?_⟩
  rw [show -windowFailureRate*(d:ℝ)=(-windowFailureRate*d/2)+(-windowFailureRate*d/2) by ring,exp_add]
  have H := mul_le_mul hTiny hTiny (exp_nonneg _) (by norm_num : (0:ℝ)≤1/12)
  linarith

theorem preprocessing_window_half_mass_large {d N : ℕ} (hd : windowDimensionThreshold≤d)
    {esc τ δ : ℝ} (he : 0<esc) (he1 : esc≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hτ : 0≤τ)
    (hAcc : τ≤(1/2:ℝ)^N/4) (T : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (criticalWindowCount d esc windowSizeRate/(8*windowCoefficient))≤
      (N:ℝ≥0∞)+publicFreshCountOn T S :=
  preprocessing_window_half_mass (window_large_gates hd).1 he he1 hδ hδ1 hτ hAcc
    (window_large_gates hd).2.2 T S hClass hTerm hRisk

theorem preprocessing_window_small_mass_large {d N : ℕ} (hd : windowDimensionThreshold≤d) (hN : 1≤N)
    {esc τ δ : ℝ} (he : 0<esc) (he1 : esc≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hτ : 0≤τ)
    (hAcc : τ≤(1/((N:ℝ)+1))/16) (hBatch : (N:ℝ)+1≤exp (windowFailureRate*d/2))
    (T : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (criticalWindowCount d esc windowSizeRate/(2*windowCoefficient*((N:ℝ)+1)))≤
      (N:ℝ≥0∞)+publicFreshCountOn T S :=
  preprocessing_window_small_mass (window_large_gates hd).1 hN he he1 hδ hδ1 hτ hAcc hBatch
    (window_large_gates hd).2.1 T S hClass hTerm hRisk

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
