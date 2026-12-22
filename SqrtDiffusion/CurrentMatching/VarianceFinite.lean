import SqrtDiffusion.CurrentMatching.VariancePublic
import SqrtDiffusion.CurrentMatching.VarianceParameters

/-! The printed current parameters and absolute constants in the finite
small-smoothing preprocessing lower bound, in the genuine public model. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.VariancePreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript Preprocessing

theorem public_current_variance_lower {r N : ℕ} {δ esc : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (he : 0<esc) (he1 : esc≤1)
    (hD : 10*minFrequency (r+1) esc*Real.sqrt δ≤1)
    (hData : 2*(N:ℝ)≤(1/4:ℝ)*(2:ℝ)^r)
    (A : PublicTwoStage (r+1) N) (S : Set (Input (r+1) ((r+1:ℕ):ℝ) δ esc))
    (hClass : allTimePointwiseClass (r+1) ((r+1:ℕ):ℝ) δ esc ⊆ S)
    (hTerm : ∀ I∈S, publicTerminates A I)
    (hRisk : ∀ I∈S, publicConditionalLoss false A I≤(1:ℝ)/100) :
    ENNReal.ofReal ((gridCount (r+1) esc δ:ℝ)/120)≤publicFreshCountOn A S := by
  have hDataR : (N:ℝ)+(N:ℝ)≤(2:ℝ)^r/4 := by linarith
  have hDataE := ENNReal.ofReal_le_ofReal hDataR
  rw [ENNReal.ofReal_add (Nat.cast_nonneg N) (Nat.cast_nonneg N),ENNReal.ofReal_natCast,
    ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_pow (by norm_num)] at hDataE
  norm_num at hDataE
  have hOld := public_sine_pointwise_lower hδ hδ1 he he1 hD hDataE A S hClass hTerm hRisk
  have hk : (gridCount (r+1) esc δ:ℝ)≤sinePaperK r esc δ := by
    exact_mod_cast gridCount_le_old r he he1 hδ hD
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hk (by norm_num))).trans hOld

theorem current_variance_lower {d N : ℕ} (hd : 3≤d) {δ esc : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (he : 0<esc) (he1 : esc≤1)
    (hD : 10*minFrequency d esc*Real.sqrt δ≤1)
    (hData : 2*(N:ℝ)≤(1/4:ℝ)*(2:ℝ)^(d-1))
    (A : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc ⊆ S)
    (hTerm : ∀ I∈S, publicTerminates A I)
    (hRisk : ∀ I∈S, publicConditionalLoss false A I≤(1:ℝ)/100) :
    ENNReal.ofReal ((gridCount d esc δ:ℝ)/120)≤publicFreshCountOn A S := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  exact public_current_variance_lower hδ hδ1 he he1 hD (by simpa using hData) A S hClass hTerm hRisk

end SqrtDiffusion.CurrentMatching.VariancePreprocessing
