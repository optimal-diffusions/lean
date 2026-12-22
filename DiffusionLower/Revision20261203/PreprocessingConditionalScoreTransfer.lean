import DiffusionLower.Revision20261203.PreprocessingFreshRecognition
import DiffusionLower.Revision20261203.PreprocessingFreshTest
import SqrtDiffusion.Probability.MeanHellinger

/-! The final conditional-test ledger for the labeled ensembles. All
accuracy costs are averaged after the data and saved state are fixed,
rather than measuring only the unconditional fresh output law. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {S : Type*} [MeasurableSpace S]

theorem integrate_recognition_TV (ν : Measure S) [IsProbabilityMeasure ν]
    (p a b TV : S → ℝ) {α τ : ℝ} (_hα : 0 ≤ α)
    (hp : Integrable p ν) (ha : Integrable a ν) (hb : Integrable b ν)
    (hTv : Integrable TV ν)
    (hMass : ∀ s, α*(1-b s) ≤ p s) (hTest : ∀ s, p s-a s ≤ TV s)
    (hAcc : (∫ s, TV s ∂ν) ≤ τ) :
    α*(1-(∫ s, b s ∂ν))-τ ≤ ∫ s, a s ∂ν := by
  have hM : (∫ s, α*(1-b s) ∂ν) ≤ ∫ s, p s ∂ν :=
    integral_mono (((integrable_const (1:ℝ)).sub hb).const_mul _) hp hMass
  rw [integral_const_mul,integral_sub (integrable_const _) hb] at hM
  have hA : (∫ s, p s-a s ∂ν) ≤ ∫ s, TV s ∂ν :=
    integral_mono (hp.sub ha) hTv hTest
  rw [integral_sub hp ha] at hA
  simp only [integral_const,probReal_univ,one_smul] at hM
  linarith

private theorem expectation_sqrt_le_sqrt_expectation (ν : Measure S) [IsProbabilityMeasure ν]
    (f : S → ℝ) (h0 : ∀ x, 0 ≤ f x) (hf : Integrable f ν) :
    (∫ x, sqrt (f x) ∂ν) ≤ sqrt (∫ x, f x ∂ν) := by
  have hE : Integrable (fun x => (sqrt (f x))^2) ν := by
    simpa only [sq_sqrt (h0 _)] using hf
  have hLp : MemLp (fun x => sqrt (f x)) 2 ν :=
    (memLp_two_iff_integrable_sq (continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 hE
  have h := SqrtDiffusion.Probability.integral_mul_sq_le_integral_sq_mul_integral_sq ν
    (fun x => sqrt (f x)) (fun _ => 1) hLp (memLp_const _)
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,sq_sqrt (h0 _)] at h
  apply (sq_le_sq₀ (integral_nonneg (fun _ => sqrt_nonneg _)) (sqrt_nonneg _)).1
  rw [sq_sqrt (integral_nonneg h0)]
  exact h

theorem integrate_recognition_Hellinger (ν : Measure S) [IsProbabilityMeasure ν]
    (p a b H : S → ℝ) {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hp0 : ∀ s, 0 ≤ p s) (ha0 : ∀ s, 0 ≤ a s) (hH0 : ∀ s, 0 ≤ H s)
    (hb0 : ∀ s, 0 ≤ b s) (hb1 : ∀ s, b s ≤ 1)
    (hp : Integrable p ν) (ha : Integrable a ν) (hb : Integrable b ν)
    (hH : Integrable H ν) (hMass : ∀ s, α*(1-b s) ≤ p s)
    (hTest : ∀ s, sqrt (p s) ≤ sqrt (a s)+sqrt (H s))
    (hAcc : (∫ s, H s ∂ν) ≤ ε^2) :
    (max 0 (sqrt α*(1-(∫ s, b s ∂ν))-ε))^2 ≤ ∫ s, a s ∂ν := by
  have hi (f : S → ℝ) (h0 : ∀ s, 0 ≤ f s) (hf : Integrable f ν) :
      Integrable (fun x => sqrt (f x)) ν := by
    have hE : Integrable (fun x => (sqrt (f x))^2) ν := by
      simpa only [sq_sqrt (h0 _)] using hf
    exact ((memLp_two_iff_integrable_sq
      (continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 hE).integrable
        (by norm_num : (1:ℝ≥0∞)≤2)
  have ht : (∫ s, sqrt (p s) ∂ν) ≤ ∫ s, sqrt (a s)+sqrt (H s) ∂ν :=
    integral_mono (hi p hp0 hp) ((hi a ha0 ha).add (hi H hH0 hH)) hTest
  rw [integral_add (hi a ha0 ha) (hi H hH0 hH)] at ht
  have hL (s : S) : sqrt α*(1-b s) ≤ sqrt (p s) := by
    have hs : 0 ≤ 1-b s := sub_nonneg.2 (hb1 s)
    have hsq : (1-b s)^2 ≤ 1-b s := by
      rw [pow_two]
      exact mul_le_of_le_one_right hs (by linarith [hb0 s])
    apply (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) hs) (sqrt_nonneg _)).1
    rw [mul_pow,sq_sqrt hα,sq_sqrt (hp0 s)]
    exact (mul_le_mul_of_nonneg_left hsq hα).trans (hMass s)
  have hG : (∫ s, sqrt α*(1-b s) ∂ν) ≤ (∫ s, sqrt (p s) ∂ν) :=
    integral_mono (((integrable_const (1:ℝ)).sub hb).const_mul _) (hi p hp0 hp) hL
  rw [integral_const_mul,integral_sub (integrable_const _) hb] at hG
  simp only [integral_const,probReal_univ,one_smul] at hG
  have hA := expectation_sqrt_le_sqrt_expectation ν a ha0 ha
  have hR := (expectation_sqrt_le_sqrt_expectation ν H hH0 hH).trans
    ((sqrt_le_sqrt hAcc).trans_eq (by rw [sqrt_sq hε]))
  have hS : sqrt α*(1-(∫ s, b s ∂ν))-ε ≤ sqrt (∫ s, a s ∂ν) := by linarith
  have hz := max_le_iff.2 ⟨sqrt_nonneg _,hS⟩
  exact ((sq_le_sq₀ (le_max_left _ _) (sqrt_nonneg _)).2 hz).trans_eq
    (sq_sqrt (integral_nonneg ha0))

end
end DiffusionLower.Revision20261203
