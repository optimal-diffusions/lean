import SqrtDiffusion.Probability.HellingerSingular

/-!
# Singular-aware triangular potential

For probability laws, integrating f(dQ/dP)+1−dQ/dP retains all missing mass.
This is an alternative to the manuscript's regularization proof, with the
same adaptive comparison statement and no absolute-continuity restriction.
-/

open MeasureTheory

namespace SqrtDiffusion.Probability

noncomputable def singularTriangularDiscrim (θ : ℝ) : ℝ := triangularDiscrim θ + 1 - θ

@[simp]
theorem singularTriangularDiscrim_one : singularTriangularDiscrim 1 = 0 := by
  simp [singularTriangularDiscrim]

@[fun_prop]
theorem measurable_singularTriangularDiscrim : Measurable singularTriangularDiscrim := by
  unfold singularTriangularDiscrim
  fun_prop

theorem singularTriangularDiscrim_eq (θ : ℝ) (hθ : 0 ≤ θ) :
    singularTriangularDiscrim θ = 2 - 4 * θ / (θ + 1) := by
  have hne : θ + 1 ≠ 0 := by linarith
  unfold singularTriangularDiscrim triangularDiscrim
  field_simp
  ring

theorem abs_singularTriangularDiscrim_le_two (θ : ℝ) (hθ : 0 ≤ θ) :
    |singularTriangularDiscrim θ| ≤ 2 := by
  rw [singularTriangularDiscrim_eq θ hθ]
  have hd : 0 < θ + 1 := by linarith
  have hnonneg : 0 ≤ 4 * θ / (θ + 1) := div_nonneg (by positivity) hd.le
  have hle : 4 * θ / (θ + 1) ≤ 4 := (div_le_iff₀ hd).2 (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem triangularDiscrim_correction_le_one (θ : ℝ) (hθ : 0 ≤ θ) :
    θ * (1 - triangularDiscrimDeriv θ) ≤ 1 := by
  have hd : 0 < (θ + 1) ^ 2 := sq_pos_of_pos (by linarith)
  have heq : θ * (1 - triangularDiscrimDeriv θ) = 4 * θ / (θ + 1) ^ 2 := by
    unfold triangularDiscrimDeriv
    ring
  rw [heq]
  apply (div_le_iff₀ hd).2
  nlinarith [sq_nonneg (θ - 1)]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integrable_singularTriangularDiscrim (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x ↦ singularTriangularDiscrim (f x)) μ := by
  apply Integrable.of_bound
    (measurable_singularTriangularDiscrim.comp hm).aestronglyMeasurable 2
  exact Filter.Eventually.of_forall fun x ↦ by
    simpa only [Function.comp_apply, Real.norm_eq_abs] using
      abs_singularTriangularDiscrim_le_two (f x) (hn x)

end SqrtDiffusion.Probability

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The singular-aware potential dominates Hellinger for arbitrary probability laws. -/
theorem squaredHellinger_le_integral_singularTriangularDiscrim (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    squaredHellinger P Q ≤ ∫ x, singularTriangularDiscrim ((Q.rnDeriv P x).toReal) ∂P := by
  let t := fun x ↦ (Q.rnDeriv P x).toReal
  have ht := integrable_toReal_rnDeriv P Q
  have hf := integrable_triangularDiscrim P t ht
    (Q.measurable_rnDeriv P).ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg)
  have hsq : Integrable (fun x ↦ (Real.sqrt (t x) - 1) ^ 2) P :=
    ((memLp_sqrtDensity Q P).sub (memLp_const 1)).integrable_sq
  have hbound := integral_mono hsq hf
    (fun x ↦ sqrt_sub_one_sq_le_triangularDiscrim (t x) ENNReal.toReal_nonneg)
  rw [squaredHellinger_eq_integral_rnDeriv_add_defect]
  unfold singularTriangularDiscrim
  have hfa : Integrable (fun x ↦ triangularDiscrim (t x) + 1) P := hf.add (integrable_const 1)
  change (∫ x, (Real.sqrt (t x) - 1) ^ 2 ∂P) + 1 - (∫ x, t x ∂P) ≤
    ∫ x, triangularDiscrim (t x) + 1 - t x ∂P
  rw [integral_sub hfa ht, integral_add hf (integrable_const 1)]
  simpa only [t, integral_const, probReal_univ, one_smul, add_comm] using
    sub_le_sub_right (add_le_add_right hbound 1) (∫ x, t x ∂P)

/-- Rowwise Bregman comparison, including the normalization defect of a singular likelihood. -/
theorem integral_singularTriangularDiscrim_mul_rnDeriv_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (θ : ℝ) (hθ : 0 ≤ θ) :
    (∫ x, singularTriangularDiscrim (θ * (Q.rnDeriv P x).toReal) ∂P) ≤
      singularTriangularDiscrim θ + 4 * squaredHellinger P Q := by
  let t := fun x ↦ (Q.rnDeriv P x).toReal
  have ht : Integrable t P := integrable_toReal_rnDeriv P Q
  have hm : Measurable t := (Q.measurable_rnDeriv P).ennreal_toReal
  have hft := integrable_triangularDiscrim P _ (ht.const_mul θ) (hm.const_mul θ)
    (fun x ↦ mul_nonneg hθ ENNReal.toReal_nonneg)
  have hlin : Integrable (fun x ↦ θ * triangularDiscrimDeriv θ * (t x - 1)) P :=
    (ht.sub (integrable_const 1)).const_mul _
  have hsq : Integrable (fun x ↦ (Real.sqrt (t x) - 1) ^ 2) P :=
    ((memLp_sqrtDensity Q P).sub (memLp_const 1)).integrable_sq
  have hmeanle : (∫ x, t x ∂P) ≤ 1 := by
    change (∫ x, (Q.rnDeriv P x).toReal ∂P) ≤ 1
    rw [Measure.integral_toReal_rnDeriv']
    simp only [probReal_univ]
    exact sub_le_self _ (measureReal_nonneg)
  have hbound : (∫ x, triangularDiscrim (θ * t x) - triangularDiscrim θ -
      θ * triangularDiscrimDeriv θ * (t x - 1) ∂P) ≤
      ∫ x, 4 * (Real.sqrt (t x) - 1) ^ 2 ∂P := by
    apply integral_mono ((hft.sub (integrable_const _)).sub hlin) (hsq.const_mul 4)
    intro x
    exact triangularDiscrim_bregman_le θ (t x) hθ ENNReal.toReal_nonneg
  have hfc : Integrable (fun x ↦ triangularDiscrim (θ * t x) - triangularDiscrim θ) P :=
    hft.sub (integrable_const _)
  rw [integral_sub hfc hlin, integral_sub hft (integrable_const (triangularDiscrim θ)),
    integral_const_mul, integral_sub ht (integrable_const 1), integral_const_mul] at hbound
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hbound
  have hcorrection := mul_le_mul_of_nonneg_right
    ((triangularDiscrim_correction_le_one θ hθ).trans (by norm_num : (1 : ℝ) ≤ 4))
    (sub_nonneg.mpr hmeanle)
  rw [squaredHellinger_eq_integral_rnDeriv_add_defect]
  unfold singularTriangularDiscrim
  have hfa : Integrable (fun x ↦ triangularDiscrim (θ * t x) + 1) P := hft.add (integrable_const 1)
  change (∫ x, triangularDiscrim (θ * t x) + 1 - θ * t x ∂P) ≤
    triangularDiscrim θ + 1 - θ + 4 * ((∫ x, (Real.sqrt (t x) - 1) ^ 2 ∂P) + 1 - ∫ x, t x ∂P)
  rw [integral_sub hfa (ht.const_mul θ), integral_add hft (integrable_const 1), integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith only [hbound, hcorrection]

end SqrtDiffusion
