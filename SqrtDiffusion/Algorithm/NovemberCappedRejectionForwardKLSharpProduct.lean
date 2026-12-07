import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Product concentration for the sum of iid natural-valued paid budgets.
The result applies to a dominating tape budget without independence of the
path-dependent work ultimately bounded by that tape. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent exponential moments multiply exactly across the finite tape. -/
theorem iidPaidBudget_exp (ν : Measure Ω) [IsProbabilityMeasure ν]
    (b : Ω → ℕ) (hb : Measurable b) (rate : ℝ) (k : ℕ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (rate * ((∑ i, b (w i) : ℕ) : ℝ)))
      ∂Measure.pi (fun _ : Fin k => ν)) =
      (∫⁻ z, ENNReal.ofReal (Real.exp (rate * (b z : ℝ))) ∂ν)^k := by
  let X := fun z : Ω => ENNReal.ofReal (Real.exp (rate * (b z : ℝ)))
  have hX : Measurable X := by dsimp [X]; fun_prop
  have hsplit (w : Fin k → Ω) :
      ENNReal.ofReal (Real.exp (rate * ((∑ i, b (w i) : ℕ):ℝ))) = ∏ i, X (w i) := by
    rw [Nat.cast_sum,Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  simp_rw [hsplit]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (iIndepFun_pi (μ := fun _ : Fin k => ν) (X := fun _ => X) (fun _ => hX.aemeasurable))
    (fun i => hX.comp (measurable_pi_apply i))]
  have he (i : Fin k) : (∫⁻ w : Fin k → Ω, X (w i) ∂Measure.pi (fun _ => ν)) =
      ∫⁻ z, X z ∂ν := (measurePreserving_eval (fun _ : Fin k => ν) i).lintegral_comp hX
  simp only [he, Finset.prod_const,Finset.card_univ,Fintype.card_fin,X]

/-- Chernoff bound from a single-row mgf certificate, with any real offset. -/
theorem iidPaidBudget_tail (ν : Measure Ω) [IsProbabilityMeasure ν]
    (b : Ω → ℕ) (hb : Measurable b) {rate A : ℝ} (hrate : 0 < rate)
    (hmom : (∫⁻ z, ENNReal.ofReal (Real.exp (rate * (b z : ℝ))) ∂ν) ≤
      ENNReal.ofReal (Real.exp A)) (k : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Fin k => ν)) {w | (A * (k:ℝ) + t) / rate < ((∑ i, b (w i) : ℕ) : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  let μ := Measure.pi (fun _ : Fin k => ν)
  let F := fun w : Fin k → Ω => ENNReal.ofReal (Real.exp (rate * ((∑ i, b (w i) : ℕ):ℝ)))
  let u := ENNReal.ofReal (Real.exp (A * (k:ℝ) + t))
  have hu0 : u ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have huT : u ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : Measurable F := by dsimp [F]; fun_prop
  calc
    _ ≤ μ {w | u ≤ F w} := by
      apply measure_mono
      intro w hw
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [mul_comm rate]
      exact ((div_lt_iff₀ hrate).mp hw).le
    _ ≤ (∫⁻ w, F w ∂μ) / u := meas_ge_le_lintegral_div hmeas.aemeasurable hu0 huT
    _ ≤ (ENNReal.ofReal (Real.exp A))^k / u := by
      dsimp only [μ,F]
      rw [iidPaidBudget_exp ν b hb rate k]
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul_left (pow_le_pow_left' hmom k) _
    _ = _ := by
      dsimp only [u]
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,
        ← Real.exp_nat_mul,← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      congr 2
      ring

/-- Exact first moment; it remains valid without assuming finite mean. -/
theorem iidPaidBudget_mean (ν : Measure Ω) [IsProbabilityMeasure ν]
    (b : Ω → ℕ) (hb : Measurable b) (k : ℕ) :
    (∫⁻ w, ((∑ i, b (w i) : ℕ) : ℝ≥0∞) ∂Measure.pi (fun _ : Fin k => ν)) =
      (k : ℝ≥0∞) * ∫⁻ z, (b z : ℝ≥0∞) ∂ν := by
  have hc : Measurable (fun z => (b z : ℝ≥0∞)) := by fun_prop
  simp_rw [Nat.cast_sum]
  rw [lintegral_finsetSum Finset.univ (f := fun (i : Fin k) (w : Fin k → Ω) => (b (w i) : ℝ≥0∞))
    (fun i _ => hc.comp (measurable_pi_apply i))]
  have he (i : Fin k) : (∫⁻ w : Fin k → Ω, (b (w i) : ℝ≥0∞) ∂Measure.pi (fun _ => ν)) =
      ∫⁻ z, (b z : ℝ≥0∞) ∂ν := (measurePreserving_eval (fun _ : Fin k => ν) i).lintegral_comp hc
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end SqrtDiffusion.Simulation.CCDR
