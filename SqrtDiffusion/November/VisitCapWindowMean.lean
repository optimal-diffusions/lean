import SqrtDiffusion.November.VisitCapAlignedPairs
import SqrtDiffusion.November.PhysicalStepOccupation
import SqrtDiffusion.November.CapArithmetic

open MeasureTheory Finset Set Real SqrtDiffusion.Algorithm.UniformDyadicSelector
noncomputable section
namespace SqrtDiffusion.November
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact Fubini–Markov form of the counting exception. Only an integral
of two-time marginals is charged; time-null exceptional sets are harmless. -/
theorem visit_window_mean_budget (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (s h high low ε : ℝ) (hh : 0<h)
    (avg : (∫ r in Icc (s-h) s, P.real {ω | high<F s ω ∧ F r ω≤low}) ≤ h*ε) :
    P.real (badWindow F s h high low) ≤ 2*ε := by
  classical
  let ν : Measure ℝ := volume.restrict (Icc (s - h) s)
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (volume.restrict (Icc (s - h) s)))
  let E : Set (ℝ × Ω) := {p | high < F s p.2 ∧ F p.1 p.2 ≤ low}
  have hFs : Measurable (F s) := hF.comp measurable_prodMk_left
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const (hFs.comp measurable_snd)).inter
      (measurableSet_le hF measurable_const)
  let f := E.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (ν.prod P) := (integrable_const _).indicator hE
  let mass := fun ω ↦ ∫ r, f (r, ω) ∂ν
  have hs : badWindow F s h high low ⊆ {ω | h / 2 ≤ mass ω} := by
    intro ω hω
    obtain ⟨hhit, havg⟩ := hω
    have heq : mass ω = ∫ r in Icc (s - h) s,
        {t | F t ω ≤ low}.indicator (fun _ ↦ (1 : ℝ)) r := by
      apply integral_congr_ae
      exact ae_of_all _ fun r ↦ by simp [f, E, Set.indicator, hhit]
    exact havg.le.trans_eq heq.symm
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := mass)
    (ae_of_all _ fun ω ↦ integral_nonneg fun r ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    hf.integral_prod_right (h / 2)
  have hswap : (∫ ω, mass ω ∂P) = ∫ r, ∫ ω, f (r, ω) ∂P ∂ν :=
    (integral_integral_swap (f := fun r ω ↦ f (r, ω)) hf).symm
  have eqmass : (∫ r, ∫ ω, f (r,ω) ∂P ∂ν) =
      ∫ r in Icc (s-h) s, P.real {ω | high<F s ω ∧ F r ω≤low} := by
    apply integral_congr_ae
    apply ae_of_all
    intro r
    have eq : (fun ω ↦ f (r,ω)) =
        {ω | high<F s ω ∧ F r ω≤low}.indicator (fun _ ↦ (1:ℝ)) := by
      ext ω
      simp [f,E,Set.indicator]
    have me : MeasurableSet {ω | high<F s ω ∧ F r ω≤low} := hE.preimage (measurable_prodMk_left (x := r))
    change (∫ ω, f (r,ω) ∂P) = _
    rw [eq,integral_indicator_const _ me,smul_eq_mul,mul_one]
  have bound := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hs) (by positivity : 0≤h/2)).trans
    (hmark.trans (hswap.le.trans (eqmass.le.trans avg)))
  apply le_of_mul_le_mul_left (a := h) _ hh
  linarith only [bound]

/-- The union charges only aligned positive-level interior pairs. The high regime
can use any endpoint tail; the remaining input is averaged on the actual window. -/
theorem visit_grid_mean_budget (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F)) (N J A : ℕ)
    (a hf σ cutoff ε : ℝ) (hh : 0<hf) (he : 0≤ε)
    (high : ∀ j≤J, ∀ s∈interiorStarts N J j a hf A, cutoff ≤ σ/(4*step hf j) →
      P.real {ω | cutoff ≤ F s ω} ≤ 2*ε)
    (low : ∀ j≤J, ∀ s∈interiorStarts N J j a hf A, σ/(4*step hf j)<cutoff →
      (∫ r in Icc (s-step hf j) s, P.real {ω |
        σ/(4*step hf j)<F s ω ∧ F r ω ≤ (4*σ/A)/step hf j}) ≤ step hf j*ε) :
    P.real (physicalGridBad F N J A a hf σ) ≤ ((N-N/cells J:ℕ):ℝ)*(2*ε) := by
  classical
  let B j s := badWindow F s (step hf j) (σ/(4*step hf j)) ((4*σ/A)/step hf j)
  have each j (hj : j≤J) s (hs : s∈interiorStarts N J j a hf A) : P.real (B j s)≤2*ε := by
    by_cases cond : σ/(4*step hf j)<cutoff
    · exact visit_window_mean_budget P F hF _ _ _ _ _ (step_pos hh j) (low j hj s hs cond)
    · have incl : B j s ⊆ {ω | cutoff≤F s ω} := fun _ hw ↦ (le_of_not_gt cond).trans hw.1.le
      exact (measureReal_mono incl).trans (high j hj s hs (le_of_not_gt cond))
  have eq : physicalGridBad F N J A a hf σ =
      ⋃ j∈range (J+1), ⋃ s∈interiorStarts N J j a hf A, B j s := by
    simp [physicalGridBad,B,step,cells]
  rw [eq]
  calc
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j∈range (J+1), ((interiorStarts N J j a hf A).card:ℝ)*(2*ε) := by
      apply sum_le_sum
      intro j hj
      apply (measureReal_biUnion_finset_le _ _).trans
      simpa using sum_le_sum (s := interiorStarts N J j a hf A) (each j (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.le_sub_of_add_le (visit_interior_pairs_total N J a hf A)

/-- Calibrate the cap constant once for a tail at B U(√d+U). -/
theorem visit_calibrated_reserve (N J A : ℕ) {hf p ch d B CM : ℝ}
    (hh : 0<hf) (hp : 0<p) (hc : 0<ch) (base : 2*(A:ℝ)+3≤CM)
    (cal : 4*(2*(A:ℝ)+3)*B≤CM*ch) :
    let U := (N:ℝ)*hf
    let C := 2*(A:ℝ)+3
    C*(1+U/step hf J+J)+C/(ch/(4*p))*(B*U*(sqrt d+U)) ≤
      (prescribedCap CM U (step hf J) J p d : ℝ) := by
  intro U C
  have u : 0≤U := mul_nonneg (Nat.cast_nonneg _) hh.le
  apply prescribedCap_covers
  · positivity [step_pos hh J]
  · exact base
  · have c : 4*C*B/ch ≤ CM := (div_le_iff₀ hc).mpr cal
    calc
      _ = (4*C*B/ch)*(p*U*(sqrt d+U)) := by field_simp

      _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)

end SqrtDiffusion.November
