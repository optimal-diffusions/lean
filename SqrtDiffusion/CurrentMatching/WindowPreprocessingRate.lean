import SqrtDiffusion.CurrentMatching.WindowCappedPhysical
import SqrtDiffusion.CurrentMatching.WindowCountRate

/-! The literal positive-part preprocessing bound, with k_win defined by
max{1,(J+1)/w}, and absolute constants fixed before public parameters. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.CurrentManuscript DiffusionLower.Cloud.Revised Preprocessing

theorem preprocessing_window_rate {d N : ℕ} (hd : 1≤d)
    {b esc τ δ : ℝ} (hb : 0<b) (hb1 : b≤1/2) (he : 0<esc) (he1 : esc≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) (hτ : 0≤τ) (T : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (criticalWindowCount d esc windowSizeRate/windowCoefficient*
      max (b-τ/(1-b)^N-3*exp (-windowFailureRate*d)) 0)≤(N:ℝ≥0∞)+publicFreshCountOn T S := by
  have hr := cappedWindowRate_pos (κ:=windowSizeRate) hd he he1
  have hInv : ENNReal.ofReal (max ((1-exp (-recognitionMissRate*d))*b-τ/(1-b)^N-
      2*exp (-(falseHitRate-windowSizeRate)*d)) 0/cappedWindowRate d esc windowSizeRate)≤
        (N:ℝ≥0∞)+publicFreshCountOn T S := by
    apply invert_background_ledger (N:=N) (rate:=cappedWindowRate d esc windowSizeRate)
      (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by
        have hc := recognitionMissRate_nonneg
        have hd0 := Nat.cast_nonneg (α:=ℝ) d
        nlinarith))) hb.le) hr (by positivity) hτ (by linarith)
    exact public_capped_physical_background_bound hd hb hb1 he he1 windowSizeRate_pos hδ hδ1 T S hClass hTerm hRisk
  have hGap : b-τ/(1-b)^N-3*exp (-windowFailureRate*d)≤
      (1-exp (-recognitionMissRate*d))*b-τ/(1-b)^N-2*exp (-(falseHitRate-windowSizeRate)*d) := by
    have hEnv := window_failure_envelope (d:=d) hb.le (show b≤1 by linarith)
    nlinarith
  exact ((ENNReal.ofReal_le_ofReal (windowCount_inverse_rate hd he he1 (le_max_right _ 0))).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (max_le_max hGap le_rfl) hr.le))).trans hInv

theorem preprocessing_window_half_mass {d N : ℕ} (hd : 1≤d)
    {esc τ δ : ℝ} (he : 0<esc) (he1 : esc≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hτ : 0≤τ)
    (hAcc : τ≤(1/2:ℝ)^N/4) (hLarge : 3*exp (-windowFailureRate*d)≤1/8)
    (T : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (criticalWindowCount d esc windowSizeRate/(8*windowCoefficient))≤
      (N:ℝ≥0∞)+publicFreshCountOn T S := by
  have hP : 0<(1-1/2:ℝ)^N := by positivity
  have hR : τ/(1-1/2:ℝ)^N≤1/4 := (div_le_iff₀ hP).2 (by norm_num at hAcc ⊢; linarith)
  have hGap : (1/8:ℝ)≤max ((1/2)-τ/(1-1/2)^N-3*exp (-windowFailureRate*d)) 0 :=
    (show (1/8:ℝ)≤(1/2)-τ/(1-1/2)^N-3*exp (-windowFailureRate*d) by linarith).trans (le_max_left _ _)
  have hk : 0≤criticalWindowCount d esc windowSizeRate/windowCoefficient := by
    have hC := windowCoefficient_ge_one
    have hK : 0≤criticalWindowCount d esc windowSizeRate := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
    positivity
  apply (ENNReal.ofReal_le_ofReal (show criticalWindowCount d esc windowSizeRate/(8*windowCoefficient)≤
      criticalWindowCount d esc windowSizeRate/windowCoefficient*max ((1/2)-τ/(1-1/2)^N-3*exp (-windowFailureRate*d)) 0 from ?_)).trans
    (preprocessing_window_rate hd (b:=1/2) (by norm_num) le_rfl he he1 hδ hδ1 hτ T S hClass hTerm hRisk)
  calc
    _=criticalWindowCount d esc windowSizeRate/windowCoefficient*(1/8) := by ring
    _≤_ := mul_le_mul_of_nonneg_left hGap hk

theorem preprocessing_window_small_mass {d N : ℕ} (hd : 1≤d) (hN : 1≤N)
    {esc τ δ : ℝ} (he : 0<esc) (he1 : esc≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hτ : 0≤τ)
    (hAcc : τ≤(1/((N:ℝ)+1))/16)
    (hBatch : (N:ℝ)+1≤exp (windowFailureRate*d/2))
    (hLarge : exp (-windowFailureRate*d/2)≤1/12)
    (T : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (criticalWindowCount d esc windowSizeRate/(2*windowCoefficient*((N:ℝ)+1)))≤
      (N:ℝ≥0∞)+publicFreshCountOn T S := by
  let b := 1/((N:ℝ)+1)
  have hb : 0<b := by unfold b; positivity
  have hb1 : b≤1/2 := by
    have hn : (1:ℝ)≤N := by exact_mod_cast hN
    exact (div_le_iff₀ (by positivity : (0:ℝ)<(N:ℝ)+1)).2 (by linarith)
  have hPub := Revision20261203.original_cloud_public_probability_small_mass hN
  have hRatio : τ/(1-b)^N≤3*b/16 := by
    have hp : 0<(1-b)^N := (by norm_num : (0:ℝ)<1/3).trans_le hPub
    apply (div_le_iff₀ hp).2
    have H := mul_le_mul_of_nonneg_left hPub (show 0≤3*b/16 by positivity)
    change τ≤b/16 at hAcc
    linarith
  have hBE : exp (-windowFailureRate*d/2)≤b := by
    rw [show -windowFailureRate*(d:ℝ)/2=-(windowFailureRate*d/2) by ring,exp_neg]
    simpa only [b,one_div] using inv_anti₀ (by positivity) hBatch
  have hFail : 3*exp (-windowFailureRate*d)≤b/4 := by
    rw [show -windowFailureRate*(d:ℝ)=(-windowFailureRate*d/2)+(-windowFailureRate*d/2) by ring,exp_add]
    have H := mul_le_mul hBE hLarge (exp_nonneg _) hb.le
    nlinarith
  have hGap : b/2≤max (b-τ/(1-b)^N-3*exp (-windowFailureRate*d)) 0 :=
    (show b/2≤b-τ/(1-b)^N-3*exp (-windowFailureRate*d) by linarith).trans (le_max_left _ _)
  have hC : 0<windowCoefficient := lt_of_lt_of_le zero_lt_one windowCoefficient_ge_one
  have hK : 0≤criticalWindowCount d esc windowSizeRate := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  apply (ENNReal.ofReal_le_ofReal (show criticalWindowCount d esc windowSizeRate/(2*windowCoefficient*((N:ℝ)+1))≤
      criticalWindowCount d esc windowSizeRate/windowCoefficient*max (b-τ/(1-b)^N-3*exp (-windowFailureRate*d)) 0 from ?_)).trans
    (preprocessing_window_rate hd hb hb1 he he1 hδ hδ1 hτ T S hClass hTerm hRisk)
  calc
    _=criticalWindowCount d esc windowSizeRate/windowCoefficient*(b/2) := by unfold b; field_simp
    _≤_ := mul_le_mul_of_nonneg_left hGap (div_nonneg hK hC.le)

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
