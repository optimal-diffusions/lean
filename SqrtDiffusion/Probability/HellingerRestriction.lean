import SqrtDiffusion.Probability.EventTransfer

/-!
# Comparison of laws agreeing off an exceptional set

These measure-level estimates supply the analytic stopping bound. A stopped
experiment must separately establish the stated full-history restriction
agreement; terminal marginal agreement alone is insufficient.
-/

open MeasureTheory

namespace SqrtDiffusion.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem sqrtDensity_ae_eq_of_restrict_eq (P Q ρ : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite ρ]
    (s : Set Ω) (hs : MeasurableSet s) (hPQ : P.restrict s = Q.restrict s) :
    sqrtDensity P ρ =ᵐ[ρ.restrict s] sqrtDensity Q ρ := by
  filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_restrict P ρ hs),
    ae_restrict_of_ae (Measure.rnDeriv_restrict Q ρ hs), ae_restrict_mem hs]
    with x hxP hxQ hx
  rw [hPQ] at hxP
  have h : P.rnDeriv ρ x = Q.rnDeriv ρ x := by
    simpa only [Set.indicator_of_mem hx] using hxP.symm.trans hxQ
  simp only [sqrtDensity, h]

theorem measureReal_eq_of_restrict_eq (P Q : Measure Ω) (s : Set Ω)
    (hPQ : P.restrict s = Q.restrict s) : P.real s = Q.real s := by
  have h := congrArg (fun μ : Measure Ω ↦ μ Set.univ) hPQ
  simpa only [Measure.restrict_apply_univ, measureReal_def] using congrArg ENNReal.toReal h

theorem measureReal_compl_eq_of_restrict_eq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (s : Set Ω) (hs : MeasurableSet s) (hPQ : P.restrict s = Q.restrict s) :
    P.real sᶜ = Q.real sᶜ := by
  rw [measureReal_compl hs, measureReal_compl hs, probReal_univ, probReal_univ,
    measureReal_eq_of_restrict_eq P Q s hPQ]

theorem measureReal_le_add_compl_of_restrict_eq (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (s : Set Ω) (hs : MeasurableSet s) (hPQ : P.restrict s = Q.restrict s) (A : Set Ω) :
    P.real A ≤ Q.real A + P.real sᶜ := by
  have hgood : P.real (A ∩ s) = Q.real (A ∩ s) := by
    have h := congrArg (fun μ : Measure Ω ↦ μ A) hPQ
    simpa only [Measure.restrict_apply' hs, measureReal_def] using congrArg ENNReal.toReal h
  have hsplit := measureReal_inter_add_sdiff₀ (μ := P) (s := A) hs.nullMeasurableSet
  have hbad : P.real (A \ s) ≤ P.real sᶜ := measureReal_mono (Set.sdiff_subset_compl A s)
  have hgoodle : Q.real (A ∩ s) ≤ Q.real A := measureReal_mono Set.inter_subset_left
  linarith

end SqrtDiffusion.Probability

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Hellinger contribution on exceptional histories is bounded by their two masses. -/
theorem squaredHellinger_le_of_restrict_eq (P Q P' Q' : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (s : Set Ω) (hs : MeasurableSet s)
    (hP : P.restrict s = P'.restrict s) (hQ : Q.restrict s = Q'.restrict s) :
    squaredHellinger P Q ≤ squaredHellinger P' Q' + P.real sᶜ + Q.real sᶜ := by
  let ρ := (P + Q) + (P' + Q')
  let f := fun x ↦ (sqrtDensity P ρ x - sqrtDensity Q ρ x) ^ 2
  let g := fun x ↦ (sqrtDensity P' ρ x - sqrtDensity Q' ρ x) ^ 2
  have hPρ : P ≪ ρ := (Measure.AbsolutelyContinuous.rfl.add_right Q).add_right (P' + Q')
  have hQρ : Q ≪ ρ := (Measure.AbsolutelyContinuous.rfl.add_right' P).add_right (P' + Q')
  have hP'ρ : P' ≪ ρ := (Measure.AbsolutelyContinuous.rfl.add_right Q').add_right' (P + Q)
  have hQ'ρ : Q' ≪ ρ := (Measure.AbsolutelyContinuous.rfl.add_right' P').add_right' (P + Q)
  have hif : Integrable f ρ := integrable_sq_sub_sqrtDensity P Q ρ
  have hig : Integrable g ρ := integrable_sq_sub_sqrtDensity P' Q' ρ
  have hgood : (∫ x in s, f x ∂ρ) ≤ squaredHellinger P' Q' := by
    rw [squaredHellinger_eq_integral P' Q' ρ hP'ρ hQ'ρ]
    calc
      _ = ∫ x in s, g x ∂ρ := by
        apply integral_congr_ae
        filter_upwards [sqrtDensity_ae_eq_of_restrict_eq P P' ρ s hs hP,
          sqrtDensity_ae_eq_of_restrict_eq Q Q' ρ s hs hQ] with x hxP hxQ
        simp only [f, g, hxP, hxQ]
      _ ≤ _ := setIntegral_le_integral hig (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
  have hiP : Integrable (fun x ↦ (P.rnDeriv ρ x).toReal) ρ := by
    simpa only [sqrtDensity_sq] using (memLp_sqrtDensity P ρ).integrable_sq
  have hiQ : Integrable (fun x ↦ (Q.rnDeriv ρ x).toReal) ρ := by
    simpa only [sqrtDensity_sq] using (memLp_sqrtDensity Q ρ).integrable_sq
  have hbad : (∫ x in sᶜ, f x ∂ρ) ≤ P.real sᶜ + Q.real sᶜ := by
    calc
      _ ≤ ∫ x in sᶜ, (P.rnDeriv ρ x).toReal + (Q.rnDeriv ρ x).toReal ∂ρ :=
        integral_mono hif.integrableOn (hiP.integrableOn.add hiQ.integrableOn)
          (fun x ↦ sq_sub_sqrtDensity_le P Q ρ x)
      _ = _ := by
        rw [integral_add hiP.integrableOn hiQ.integrableOn,
          Measure.setIntegral_toReal_rnDeriv hPρ, Measure.setIntegral_toReal_rnDeriv hQρ]
  rw [squaredHellinger_eq_integral P Q ρ hPρ hQρ]
  have hsplit := integral_add_compl hs hif
  change (∫ x, f x ∂ρ) ≤ _
  linarith

/-- The source's constant-three bound once full-history restriction agreement is established. -/
theorem squaredHellinger_le_three_of_restrict_eq (P Q P' Q' : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (s : Set Ω) (hs : MeasurableSet s)
    (hP : P.restrict s = P'.restrict s) (hQ : Q.restrict s = Q'.restrict s) :
    squaredHellinger P Q ≤ 3 * P.real sᶜ + 3 * squaredHellinger P' Q' := by
  have hbase := squaredHellinger_le_of_restrict_eq P Q P' Q' s hs hP hQ
  have hstop := measureReal_le_two_mul_add_two_mul_squaredHellinger P' Q' sᶜ
  rw [← measureReal_compl_eq_of_restrict_eq P P' s hs hP,
    ← measureReal_compl_eq_of_restrict_eq Q Q' s hs hQ] at hstop
  linarith

/-- The explicit event-transfer constant in the source stopping argument. -/
theorem measureReal_le_of_restrict_eq (P Q P' Q' : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (s : Set Ω) (hs : MeasurableSet s)
    (hP : P.restrict s = P'.restrict s) (hQ : Q.restrict s = Q'.restrict s) (A : Set Ω) :
    Q.real A ≤ 2 * P.real A + 4 * P.real sᶜ + 4 * squaredHellinger P' Q' := by
  have hQA := measureReal_le_add_compl_of_restrict_eq Q Q' s hs hQ A
  have hPA := measureReal_le_add_compl_of_restrict_eq P' P s hs hP.symm A
  have hstop := measureReal_le_two_mul_add_two_mul_squaredHellinger P' Q' sᶜ
  have hA := measureReal_le_two_mul_add_two_mul_squaredHellinger P' Q' A
  rw [← measureReal_compl_eq_of_restrict_eq P P' s hs hP] at hPA hstop
  rw [← measureReal_compl_eq_of_restrict_eq Q Q' s hs hQ] at hstop
  linarith

end SqrtDiffusion
