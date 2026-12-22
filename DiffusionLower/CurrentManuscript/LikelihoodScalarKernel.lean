import DiffusionLower.CurrentManuscript.LikelihoodTransfer

/-! The scalar likelihood average uses the same truncation kernel as the vector average. -/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace DiffusionLower.CurrentManuscript
open SquareRoot.ImportanceCutoff

theorem likelihood_scalar_probability_kernel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    (W : α → ℝ) (hW : Measurable W) (hWp : ∀y,0<W y) (hWi : Integrable W μ)
    (hW1 : ∫y,W y ∂μ=1) {A : ℝ} (hA : 0<A) (hn : 0<n) :
    (iidLaw μ n).real {X | 2<likelihoodAverage W n X}≤
      (((n:ℝ)/A)+A/(n:ℝ))*(∫y,Real.exp (-|Real.log (W y)-Real.log A|) ∂weightedLaw μ W) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖=1 := by simp [e]
  let f : α → EuclideanSpace ℝ (Fin 1) := fun _ => e
  have hf : Measurable f := measurable_const
  have hC (y : α) : ‖f y‖≤1 := by simpa only [f,he] using (le_refl (1:ℝ))
  have hI : Integrable (truncatedWeightedVector W f A) μ := by
    change Integrable ({y | W y≤A}.indicator (fun y => W y • e)) μ
    exact (hWi.smul_const e).indicator (measurableSet_le hW (measurable_const (a:=A)))
  have hnorm (y : α) : ‖truncatedWeightedVector W f A y‖≤W y := by
    dsimp only [truncatedWeightedVector]
    split_ifs
    · rw [norm_smul,Real.norm_of_nonneg (hWp y).le]
      simp only [f,he,mul_one,le_refl]
    · simpa only [norm_zero] using (hWp y).le
  have hmean : ‖∫y,truncatedWeightedVector W f A y ∂μ‖≤(2:ℝ)/2 := by
    have h := (norm_integral_le_integral_norm (truncatedWeightedVector W f A)).trans
      (integral_mono hI.norm hWi hnorm)
    norm_num only [hW1] at h ⊢
    exact h
  have hp := likelihood_average_probability_kernel μ W f hW hWp hWi hW1 hf 1 zero_le_one hC hA
    (by norm_num : (0:ℝ)<2) hn hmean
  have hAvg (X : Fin n → α) : ‖weightedAverage W f n X‖=likelihoodAverage W n X := by
    unfold weightedAverage f
    rw [← Finset.sum_smul,smul_smul,norm_smul,Real.norm_eq_abs,he,mul_one]
    exact abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg (fun i _ => (hWp (X i)).le)))
  simp_rw [hAvg] at hp
  simp only [f,he,one_pow,mul_one] at hp
  exact hp.trans_eq (by ring)

end DiffusionLower.CurrentManuscript
