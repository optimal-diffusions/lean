import DiffusionLower.Dense.RevisedMeanLoss
import DiffusionLower.Dense.RevisedVarianceLoss
import DiffusionLower.Dense.RevisedOracleAgreement
import DiffusionLower.Dense.WeightVisibility
import DiffusionLower.Dense.ScalarChebyshev

/-!
# Proposition 4.4's fixed-query visibility, for the actual revised score

Both the likelihood and loss-gate events refer to the same independent raw
book. The size premises are only scalar; they are later discharged by the
exact floor M and the manuscript's minimum private mass.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense
  (cloudSize omega likelihood_union_bound measure_loss_gate_le_variance)

theorem integral_word_likelihood_eq_one {d : ℕ} (hd : 0 < d)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    (∫ y : Cloud.Revised.Word d, referenceLikelihood d t x (y : Euc d)
      ∂Cloud.Revised.wordLaw d) = 1 := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have hmeas := measurable_referenceLikelihood d t x
  have heq := integral_map
    (μ:=Cloud.Revised.wordLaw d)
    (φ:=(Subtype.val : Cloud.Revised.Word d → Euc d))
    measurable_subtype_coe.aemeasurable (f:=referenceLikelihood d t x) hmeas.aestronglyMeasurable
  rw [Cloud.Revised.map_wordLaw] at heq
  calc
    _ = (∫ y : Euc d, referenceLikelihood d t x y ∂Cloud.Revised.reference d) := heq.symm
    _ = 1 := by
      change (∫ y : Euc d, gaussianKernel d t (x-y)/referenceDensity d t x
        ∂Cloud.Revised.reference d) = 1
      rw [integral_div]
      exact div_self (referenceDensity_pos hd ht x).ne'

theorem likelihood_event_le {d M : ℕ} (hd : 0 < d) {K t : ℝ} (hK : 0 < K)
    (ht : 0 < t) (x : Euc d) :
    bookLaw d M {C : Book d M | ∃ ij, K < likelihoodWeight C t x ij} ≤
      ENNReal.ofReal (2/K) := by
  let _ := Cloud.Revised.isProbabilityMeasure_wordLaw hd
  have h := likelihood_union_bound (Cloud.Revised.wordLaw d) M
    ((measurable_referenceLikelihood d t x).comp measurable_subtype_coe)
    (fun y => (referenceLikelihood_pos hd ht x (y : Euc d)).le)
    (integral_word_likelihood_eq_one hd ht x) hK
  have heq : {C : Book d M | ∃ ij, K < likelihoodWeight C t x ij} =
      {C : Book d M | ∃ ij, K < referenceLikelihood d t x (C ij : Euc d)/(cloudSize M ij.1 : ℝ)} := by
    ext C
    simp only [Set.mem_ofPred_eq, referenceLikelihood, likelihoodWeight, div_div, mul_comm]
  rw [heq]
  exact h

private theorem mean_fits_budget {d M : ℕ} (hd : 0 < d) {β K t A₀ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hK : 1 ≤ K) (ht : 0 < t)
    (hA : 4*meanLossConstant*((d:ℝ)/M)^2 ≤ A₀) :
    (∫ C : Book d M, loss C β K t ∂bookLaw d M) ≤ budget d A₀ β K/4 := by
  apply (mean_loss_le hd hβ hβ' hK ht).trans
  have h := mul_le_mul_of_nonneg_right hA
    (show 0 ≤ β^2*K/(4*(d:ℝ)) by positivity)
  unfold budget
  convert h using 1 <;> field_simp

theorem loss_gate_event_le {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    {β K t A₀ : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1/2) (hK : 1 ≤ K) (ht : 0 < t)
    (hA₀ : 0 < A₀) (hA : 4*meanLossConstant*((d:ℝ)/M)^2 ≤ A₀)
    (hsize : 16*(24*(d:ℝ)/M)^2*(d:ℝ)^2 ≤ A₀^2*β^2*(2:ℝ)^M) :
    bookLaw d M {C : Book d M | budget d A₀ β K/2 < loss C β K t}
      ≤ ENNReal.ofReal (1/K^2) := by
  let _ := isProbabilityMeasure_bookLaw hd M
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let B : ℝ := (omega M β)^2/(t+1)*
    (2*(Fintype.card (WordIndex M)*(2*K)*(2*Real.sqrt d))^2)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB (C : Book d M) : |loss C β K t| ≤ B := by
    rw [abs_of_nonneg (loss_nonneg hd C hβ.le hβ' K ht)]
    exact loss_le_uniform hd C hβ.le hβ' hK0 ht
  have hf : Measurable (fun C : Book d M => loss C β K t) :=
    (measurable_loss hd β K).comp (measurable_id.prodMk measurable_const)
  have hmean := mean_fits_budget (M:=M) hd hβ.le hβ' hK ht hA
  have hE : 0 < budget d A₀ β K := by unfold budget; positivity
  have h := measure_loss_gate_le_variance (bookLaw d M) hf hB0 hB hE hmean
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hv := variance_loss_le hd hM hβ.le hβ' hK0 ht
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 16)) (sq_nonneg _)).trans
  have heq : 16*((24*(d:ℝ)/M)^2*β^2/(2:ℝ)^M)/(budget d A₀ β K)^2 =
      (16*(24*(d:ℝ)/M)^2*(d:ℝ)^2)/(A₀^2*β^2*(2:ℝ)^M*K^2) := by
    unfold budget
    field_simp
  rw [heq]
  apply (div_le_iff₀ (by positivity : 0 < A₀^2*β^2*(2:ℝ)^M*K^2)).2
  convert hsize using 1
  field_simp

theorem revealingSet_visibility {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    {β K t A₀ : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1/2) (hK : 1 ≤ K) (ht : 0 < t)
    (hA₀ : 0 < A₀) (hA : 4*meanLossConstant*((d:ℝ)/M)^2 ≤ A₀)
    (hsize : 16*(24*(d:ℝ)/M)^2*(d:ℝ)^2 ≤ A₀^2*β^2*(2:ℝ)^M) (x : Euc d) :
    bookLaw d M {C : Book d M | (t,x) ∈ revealingSet C β K (budget d A₀ β K)} ≤
      ENNReal.ofReal (3/K) := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hset : {C : Book d M | (t,x) ∈ revealingSet C β K (budget d A₀ β K)} =
      {C : Book d M | ∃ ij, K < likelihoodWeight C t x ij} ∪
      {C : Book d M | budget d A₀ β K/2 < loss C β K t} := by
    ext C
    simp [revealingSet, ht]
  rw [hset]
  apply (measure_union_le _ _).trans
  apply (add_le_add (likelihood_event_le hd hk ht x)
    (loss_gate_event_le hd hM hβ hβ' hK ht hA₀ hA hsize)).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hs : 1/K^2 ≤ 1/K := by
    apply one_div_le_one_div_of_le hk
    nlinarith
  calc
    (2:ℝ)/K+1/K^2 ≤ 2/K+1/K := add_le_add le_rfl hs
    _ = 3/K := by ring

end
end DiffusionLower.Dense.Revised
