import SqrtDiffusion.Diffusion.BrownianFiniteRefinementAlgebra
import Mathlib.MeasureTheory.Integral.Prod

/-! # Endpoint difference isometry under finite predictable refinement

The original labelled probability space and raw full-prefix filtration are retained.
This module proves finite representation independence, not an endpoint Ito completion
or a continuous stochastic-integral version.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "Ω" => H × VectorPath a b ι
local notation "E" => EuclideanSpace ℝ ι

/-- Actual joint measurability of the half-open elementary field. -/
theorem measurable_brownianPredictableField {N : ℕ}
    (hab : a ≤ b)
    (times : Fin (N + 1) → Icc a b)
    (theta : Fin N → Ω → E)
    (htheta : ∀ j,
      Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j)) :
    Measurable (fun z : ℝ × Ω => brownianPredictableField times theta z.1 z.2) := by
  classical
  unfold brownianPredictableField
  apply Finset.measurable_sum
  intro j _
  have hcell : MeasurableSet {z : ℝ × Ω |
      (times j.castSucc).val ≤ z.1 ∧ z.1 < (times j.succ).val} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  exact Measurable.ite hcell
    (((htheta j).mono ((brownianHistoryFiltration hab).le (times j.castSucc)) le_rfl).comp
      measurable_snd) measurable_const

/-- Every active summand starts no later than the refined left node. -/
theorem measurable_brownianRefinedCoefficients_at {N M : ℕ}
    (hab : a ≤ b)
    (times : Fin (N + 1) → Icc a b)
    (theta : Fin N → Ω → E)
    (htheta : ∀ j,
      Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (fine : Fin (M + 1) → Icc a b) (j : Fin M) :
    Measurable[brownianHistoryFiltration hab (fine j.castSucc)]
      (brownianRefinedCoefficients times theta fine j) := by
  classical
  let : MeasurableSpace Ω := brownianHistoryFiltration hab (fine j.castSucc)
  unfold brownianRefinedCoefficients brownianPredictableField
  apply Finset.measurable_sum
  intro i _
  by_cases hi : (times i.castSucc).val ≤ (fine j.castSucc).val ∧
      (fine j.castSucc).val < (times i.succ).val
  · simp only [ite_eq_left hi]
    exact (htheta i).mono ((brownianHistoryFiltration hab).mono hi.1) le_rfl
  · simp only [ite_eq_right hi]
    exact measurable_const

/-- A bounded elementary field is genuinely in the actual spacetime L2 space. -/
theorem memLp_brownianPredictableField_two {N : ℕ}
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E)
    (htheta : ∀ j,
      Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ j ω, ‖theta j ω‖ ≤ K) :
    MemLp (fun z : ℝ × Ω => brownianPredictableField times theta z.1 z.2)
      2 ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) := by
  exact MemLp.of_bound
    (measurable_brownianPredictableField hab times theta htheta).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun z =>
      norm_brownianPredictableField_le times htimes theta K hK hbound z.1 z.2)

/-- Exact constant-one isometry for two arbitrary finite predictable descriptions. -/
theorem integral_brownianPredictableSum_sub_sq {N M : ℕ}
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E)
    (htheta : ∀ j,
      Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (Kθ : ℝ) (hKθ : 0 ≤ Kθ) (hθbound : ∀ j ω, ‖theta j ω‖ ≤ Kθ)
    (otherTimes : Fin (M + 1) → Icc a b) (hotherTimes : Monotone otherTimes)
    (eta : Fin M → Ω → E)
    (heta : ∀ j,
      Measurable[brownianHistoryFiltration hab (otherTimes j.castSucc)] (eta j))
    (Kη : ℝ) (hKη : 0 ≤ Kη) (hηbound : ∀ j ω, ‖eta j ω‖ ≤ Kη) :
    (∫ ω,
      (brownianPredictableSum times theta (Fin.last N) ω -
        brownianPredictableSum otherTimes eta (Fin.last M) ω) ^ 2
      ∂μ.prod (vectorPathLaw hab ι)) =
    ∫ z : ℝ × Ω,
      ‖brownianPredictableField times theta z.1 z.2 -
        brownianPredictableField otherTimes eta z.1 z.2‖ ^ 2
      ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) := by
  have hEndpointL := (memLp_brownianPredictableSum_two hab μ times theta htheta
    Kθ hKθ hθbound (Fin.last N)).sub
    (memLp_brownianPredictableSum_two hab μ otherTimes eta heta Kη hKη hηbound (Fin.last M))
  have _hEndpointSq : Integrable (fun ω =>
      (brownianPredictableSum times theta (Fin.last N) ω -
        brownianPredictableSum otherTimes eta (Fin.last M) ω) ^ 2)
      (μ.prod (vectorPathLaw hab ι)) := hEndpointL.integrable_sq
  obtain ⟨R, fine, hfine, hrange⟩ := exists_brownianCommonRefinement times otherTimes
  have hcover : Set.range times ⊆ Set.range fine := by
    rw [hrange]
    exact Set.subset_union_left
  have hotherCover : Set.range otherTimes ⊆ Set.range fine := by
    rw [hrange]
    exact Set.subset_union_right
  let thetaFine := brownianRefinedCoefficients times theta fine
  let etaFine := brownianRefinedCoefficients otherTimes eta fine
  let xi : Fin R → Ω → E := fun j ω => thetaFine j ω - etaFine j ω
  have hxi : ∀ j, Measurable[brownianHistoryFiltration hab (fine j.castSucc)] (xi j) :=
    fun j => (measurable_brownianRefinedCoefficients_at hab times theta htheta fine j).sub
      (measurable_brownianRefinedCoefficients_at hab otherTimes eta heta fine j)
  have hxiBound : ∀ j ω, ‖xi j ω‖ ≤ Kθ + Kη := by
    intro j ω
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_brownianPredictableField_le times htimes theta Kθ hKθ hθbound
        (fine j.castSucc).val ω)
      (norm_brownianPredictableField_le otherTimes hotherTimes eta Kη hKη hηbound
        (fine j.castSucc).val ω))
  have hsum : brownianPredictableSum fine xi (Fin.last R) =
      fun ω => brownianPredictableSum times theta (Fin.last N) ω -
        brownianPredictableSum otherTimes eta (Fin.last M) ω := by
    change brownianPredictableSum fine
      (fun j ω => brownianRefinedCoefficients times theta fine j ω -
        brownianRefinedCoefficients otherTimes eta fine j ω) (Fin.last R) = _
    rw [brownianPredictableSum_sub,
      brownianPredictableSum_refinement times htimes theta fine hfine.monotone hcover,
      brownianPredictableSum_refinement otherTimes hotherTimes eta fine hfine.monotone hotherCover]
  have hfield : brownianPredictableField fine xi =
      fun u ω => brownianPredictableField times theta u ω -
        brownianPredictableField otherTimes eta u ω := by
    change brownianPredictableField fine
      (fun j ω => brownianRefinedCoefficients times theta fine j ω -
        brownianRefinedCoefficients otherTimes eta fine j ω) = _
    rw [brownianPredictableField_sub,
      brownianPredictableField_refinement times htimes theta fine hfine.monotone hcover,
      brownianPredictableField_refinement otherTimes hotherTimes eta fine hfine.monotone hotherCover]
  have hL := (memLp_brownianPredictableField_two hab μ times htimes theta htheta
    Kθ hKθ hθbound).sub (memLp_brownianPredictableField_two hab μ otherTimes hotherTimes
      eta heta Kη hKη hηbound)
  have hint : Integrable (fun z : ℝ × Ω =>
      ‖brownianPredictableField times theta z.1 z.2 -
        brownianPredictableField otherTimes eta z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) :=
    (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  calc
    _ = ∫ ω, (brownianPredictableSum fine xi (Fin.last R) ω) ^ 2
        ∂μ.prod (vectorPathLaw hab ι) := by rw [hsum]
    _ = ∫ ω, brownianPredictableEnergy fine xi (Fin.last R) ω
        ∂μ.prod (vectorPathLaw hab ι) :=
      integral_brownianPredictableSum_sq hab μ fine hfine.monotone xi hxi
        (Kθ + Kη) (add_nonneg hKθ hKη) hxiBound (Fin.last R)
    _ = ∫ ω, (∫ u in Icc a b,
        ‖brownianPredictableField times theta u ω -
          brownianPredictableField otherTimes eta u ω‖ ^ 2)
        ∂μ.prod (vectorPathLaw hab ι) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [brownianPredictableEnergy_eq_integral_field_sq fine hfine.monotone xi ω, hfield]
    _ = _ := (integral_prod_symm _ hint).symm

/-- Spacetime a.e. equality implies endpoint a.e. equality on the original experiment. -/
theorem brownianPredictableSum_ae_eq_of_field_ae_eq {N M : ℕ}
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E)
    (htheta : ∀ j,
      Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (Kθ : ℝ) (hKθ : 0 ≤ Kθ) (hθbound : ∀ j ω, ‖theta j ω‖ ≤ Kθ)
    (otherTimes : Fin (M + 1) → Icc a b) (hotherTimes : Monotone otherTimes)
    (eta : Fin M → Ω → E)
    (heta : ∀ j,
      Measurable[brownianHistoryFiltration hab (otherTimes j.castSucc)] (eta j))
    (Kη : ℝ) (hKη : 0 ≤ Kη) (hηbound : ∀ j ω, ‖eta j ω‖ ≤ Kη)
    (hfield :
      (fun z : ℝ × Ω => brownianPredictableField times theta z.1 z.2) =ᵐ[
        (volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))]
      (fun z : ℝ × Ω => brownianPredictableField otherTimes eta z.1 z.2)) :
    brownianPredictableSum times theta (Fin.last N) =ᵐ[μ.prod (vectorPathLaw hab ι)]
      brownianPredictableSum otherTimes eta (Fin.last M) := by
  have hL := (memLp_brownianPredictableSum_two hab μ times theta htheta Kθ hKθ hθbound
    (Fin.last N)).sub (memLp_brownianPredictableSum_two hab μ otherTimes eta heta Kη hKη hηbound
      (Fin.last M))
  have hz : (∫ ω,
      (brownianPredictableSum times theta (Fin.last N) ω -
        brownianPredictableSum otherTimes eta (Fin.last M) ω) ^ 2
      ∂μ.prod (vectorPathLaw hab ι)) = 0 := by
    rw [integral_brownianPredictableSum_sub_sq hab μ times htimes theta htheta Kθ hKθ hθbound
      otherTimes hotherTimes eta heta Kη hKη hηbound]
    apply integral_eq_zero_of_ae
    filter_upwards [hfield] with z hz
    simp [hz]
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => sq_nonneg
      (brownianPredictableSum times theta (Fin.last N) ω -
        brownianPredictableSum otherTimes eta (Fin.last M) ω)) hL.integrable_sq).mp hz
  filter_upwards [hzero] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

end SqrtDiffusion.Diffusion
