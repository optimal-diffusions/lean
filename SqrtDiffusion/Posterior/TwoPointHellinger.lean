import SqrtDiffusion.Posterior.TwoPointPartition
import SqrtDiffusion.Probability.TotalVariation

/-! # Actual positive-part density gaps and the audited Hellinger convention -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem positiveDensityLaw_real_apply (ψ : Ω → ℝ) (hψ : Integrable ψ μ)
    (hpos : ∀ x, 0 ≤ ψ x) (s : Set Ω) (hs : MeasurableSet s) :
    (positiveDensityLaw μ ψ).real s = ∫ x in s, ψ x ∂μ := by
  unfold positiveDensityLaw
  rw [measureReal_def]
  rw [withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hψ.integrableOn
      (Filter.Eventually.of_forall hpos), ENNReal.toReal_ofReal]
  exact integral_nonneg hpos

theorem integral_density_positivePart_eq_event_difference (ψ χ : Ω → ℝ)
    (hψmeas : Measurable ψ) (hχmeas : Measurable χ)
    (hψ : Integrable ψ μ) (hχ : Integrable χ μ)
    (hψpos : ∀ x, 0 ≤ ψ x) (hχpos : ∀ x, 0 ≤ χ x) :
    (∫ x, max (ψ x - χ x) 0 ∂μ) =
      (positiveDensityLaw μ ψ).real {x | χ x < ψ x} -
        (positiveDensityLaw μ χ).real {x | χ x < ψ x} := by
  have hs : MeasurableSet {x | χ x < ψ x} := measurableSet_lt hχmeas hψmeas
  rw [positiveDensityLaw_real_apply ψ hψ hψpos _ hs,
    positiveDensityLaw_real_apply χ hχ hχpos _ hs, ← integral_sub hψ.integrableOn hχ.integrableOn,
    ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : χ x < ψ x
  · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true]
    exact max_eq_left (by linarith)
  · simp only [Set.indicator, Set.mem_ofPred_eq, hx]
    exact max_eq_right (by linarith)

theorem integral_density_positivePart_le_sqrt_squaredHellinger
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ψ χ : Ω → ℝ) (hψmeas : Measurable ψ) (hχmeas : Measurable χ)
    (hψ : Integrable ψ μ) (hχ : Integrable χ μ)
    (hψpos : ∀ x, 0 ≤ ψ x) (hχpos : ∀ x, 0 ≤ χ x)
    (hP : P = positiveDensityLaw μ ψ) (hQ : Q = positiveDensityLaw μ χ) :
    ∫ x, max (ψ x - χ x) 0 ∂μ ≤ Real.sqrt (SqrtDiffusion.squaredHellinger P Q) := by
  have hs : MeasurableSet {x | χ x < ψ x} := measurableSet_lt hχmeas hψmeas
  rw [integral_density_positivePart_eq_event_difference ψ χ hψmeas hχmeas hψ hχ hψpos hχpos,
    ← hP, ← hQ]
  exact (le_abs_self _).trans (SqrtDiffusion.abs_measureReal_sub_le_sqrt_squaredHellinger P Q _ hs)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem twoPoint_overlap_deficit_le_sum_sqrt_squaredHellinger
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : ι → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (i : ι) :
    1 - ∫ x, twoPointMinimum ψ x ∂μ ≤
      ∑ j, Real.sqrt (SqrtDiffusion.squaredHellinger (P i) (P j)) := by
  have h := integral_twoPointMinimum_gap_le_sum_positiveParts ψ hψmeas hψ hpos i
  rw [integral_sub (hψ i) (integrable_twoPointMinimum ψ hψmeas hψ hpos), hmass i] at h
  exact h.trans (Finset.sum_le_sum (fun j _ =>
    integral_density_positivePart_le_sqrt_squaredHellinger (P i) (P j) (ψ i) (ψ j)
      (hψmeas i) (hψmeas j) (hψ i) (hψ j) (fun x => (hpos i x).le)
      (fun x => (hpos j x).le) (hP i) (hP j)))

theorem twoPoint_overlap_deficit_le_card_mul_sqrt
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : ι → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (ε : ℝ)
    (hH : ∀ i j, SqrtDiffusion.squaredHellinger (P i) (P j) ≤ ε) :
    1 - ∫ x, twoPointMinimum ψ x ∂μ ≤ Fintype.card ι * Real.sqrt ε := by
  let i := Classical.choice (inferInstance : Nonempty ι)
  have h := twoPoint_overlap_deficit_le_sum_sqrt_squaredHellinger P ψ hψmeas hψ hpos hmass hP i
  refine h.trans ?_
  calc
    _ ≤ ∑ _j : ι, Real.sqrt ε := Finset.sum_le_sum (fun j _ => Real.sqrt_le_sqrt (hH i j))
    _ = _ := by simp

end SqrtDiffusion.Posterior
