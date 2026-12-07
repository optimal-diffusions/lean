import SqrtDiffusion.Channel.PosteriorCopyCell
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma inverse_sqrt_mass_cancellation {p q K : ℝ} (hp : 0 < p) (hq : 0 < q) :
    K/(Real.sqrt p*Real.sqrt q)*q*p = K*Real.sqrt p*Real.sqrt q := by
  have hs := Real.sq_sqrt hp.le
  have ht := Real.sq_sqrt hq.le
  field_simp [(Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr hq).ne']
  rw [hs,ht]
  ring
lemma lintegral_posteriorCopy_cell_pair (μ : Measure E) [IsProbabilityMeasure μ]
    (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (a : ℝ) (ca cb : E) {r : ℝ} (hr : 0 ≤ r)
    (hba : ∀ x ∈ A, ‖x-ca‖ ≤ r) (hbb : ∀ y ∈ B, ‖y-cb‖ ≤ r) :
    (∫⁻ x in A, ∫⁻ y in B, ∫⁻ z, ENNReal.ofReal
      (gaussianCopyIntegrand (quadraticNormalizer μ a) (a•x) (a•y) z) ∂volume ∂μ ∂μ) ≤
      ENNReal.ofReal (2*Real.exp (15*(|a| * r)^2)*Real.sqrt (μ.real A)*Real.sqrt (μ.real B)) := by
  by_cases hp : μ A = 0
  · rw [Measure.restrict_eq_zero.mpr hp]
    simp
  by_cases hq : μ B = 0
  · simp [Measure.restrict_eq_zero.mpr hq]
  let K := 2*Real.exp (15*(|a| * r)^2)
  have hposA := ENNReal.toReal_pos hp (measure_ne_top μ A)
  have hposB := ENNReal.toReal_pos hq (measure_ne_top μ B)
  have hpair (x : E) (hx : x ∈ A) (y : E) (hy : y ∈ B) :
      (∫⁻ z, ENNReal.ofReal (gaussianCopyIntegrand (quadraticNormalizer μ a) (a•x) (a•y) z)) ≤
        ENNReal.ofReal (K/(Real.sqrt (μ.real A)*Real.sqrt (μ.real B))) := by
    obtain ⟨hi,hb⟩ := posteriorCopy_cell_pair_integral μ A B hA hB hp hq a ca cb hr hba hbb hx hy
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun z =>
      (div_pos (mul_pos (gaussianConstant_pos (ι := ι)) (Real.exp_pos _)) (quadraticNormalizer_pos μ a z)).le))]
    exact ENNReal.ofReal_le_ofReal hb
  calc
    _ ≤ ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (K/(Real.sqrt (μ.real A)*Real.sqrt (μ.real B))) ∂μ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB] with y hy
      exact hpair x hx y hy
    _ = ENNReal.ofReal (K/(Real.sqrt (μ.real A)*Real.sqrt (μ.real B))) * μ B * μ A := by simp
    _ = _ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ B), ← ENNReal.ofReal_toReal (measure_ne_top μ A)]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact inverse_sqrt_mass_cancellation hposA hposB
end SqrtDiffusion.Channel
