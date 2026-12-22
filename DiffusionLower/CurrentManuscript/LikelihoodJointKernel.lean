import DiffusionLower.CurrentManuscript.LikelihoodScalarKernel

/-! One likelihood kernel controls both the scalar and exactly centered vector empirical averages. -/

noncomputable section
open MeasureTheory
namespace DiffusionLower.CurrentManuscript
open SquareRoot.ImportanceCutoff

theorem likelihood_joint_probability_kernel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m n : ℕ}
    (W : α → ℝ) (f : α → EuclideanSpace ℝ (Fin m))
    (hW : Measurable W) (hWp : ∀y,0<W y) (hWi : Integrable W μ)
    (hW1 : ∫y,W y ∂μ=1) (hf : Measurable f)
    (C : ℝ) (hC : 0≤C) (hBound : ∀y,‖f y‖≤C)
    {A ξ : ℝ} (hA : 0<A) (hξ : 0<ξ) (hn : 0<n)
    (hmean : (∫y,truncatedWeightedVector W f A y ∂μ)=0) :
    (iidLaw μ n).real {X | 2<likelihoodAverage W n X ∨ ξ<‖weightedAverage W f n X‖}≤
      (2*(n:ℝ)/A+A/(n:ℝ)+4*A*C^2/((n:ℝ)*ξ^2))*
        (∫y,Real.exp (-|Real.log (W y)-Real.log A|) ∂weightedLaw μ W) := by
  let ν := weightedLaw μ W
  let _ : IsProbabilityMeasure ν := weightedLaw_isProbabilityMeasure μ hWi (fun y => (hWp y).le) hW1
  let K := fun y => Real.exp (-|Real.log (W y)-Real.log A|)
  have hK : Measurable K := by dsimp [K]; fun_prop
  have hK0 (y : α) : 0≤K y := (Real.exp_pos _).le
  have hK1 (y : α) : ‖K y‖≤1 := by
    rw [Real.norm_of_nonneg (hK0 y)]
    exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (abs_nonneg _))).trans_eq Real.exp_zero
  have hKI : Integrable K ν := (MemLp.of_bound (p:=2) hK.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hK1)).integrable (by norm_num)
  have hFI : Integrable (fun y => ‖f y‖^2) ν :=
    (Dense.bounded_vector_memLp_two ν hf C hBound).integrable_norm_pow (by norm_num)
  have hKFI : Integrable (fun y => K y*‖f y‖^2) ν := hFI.bdd_mul hK.aestronglyMeasurable
    (Filter.Eventually.of_forall hK1)
  have hEnergy : (∫y,K y*‖f y‖^2 ∂ν)≤C^2*(∫y,K y ∂ν) := by
    rw [← integral_const_mul]
    exact integral_mono hKFI (hKI.const_mul _) (fun y => by
      have hh := (sq_le_sq₀ (norm_nonneg (f y)) hC).mpr (hBound y)
      nlinarith [mul_le_mul_of_nonneg_left hh (hK0 y)])
  have hScalar := likelihood_scalar_probability_kernel μ W hW hWp hWi hW1 hA hn
  have hVector := likelihood_average_probability_kernel μ W f hW hWp hWi hW1 hf C hC hBound hA hξ hn
    (by rw [hmean,norm_zero]; positivity)
  have hV := hVector.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hEnergy (by positivity)))
  have hUnion := (measureReal_union_le {X | 2<likelihoodAverage W n X}
    {X | ξ<‖weightedAverage W f n X‖}).trans (add_le_add hScalar hV)
  change _≤_ at hUnion
  apply hUnion.trans_eq
  dsimp only [K,ν]
  ring

end DiffusionLower.CurrentManuscript
