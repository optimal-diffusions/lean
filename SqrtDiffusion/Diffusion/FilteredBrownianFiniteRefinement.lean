import SqrtDiffusion.Diffusion.FilteredBrownianFiniteIsometry
import SqrtDiffusion.Diffusion.BrownianFiniteRefinementAlgebra

/-! Exact common-refinement isometry on arbitrary filtered Brownian spaces.
Only deterministic algebra is specialized to the old carrier, pointwise at
coefficient values and the actual driver path. All measurable and L2 assertions
are derived on the original probability space. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

def filteredPredictableField {N : ℕ} (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → E) (u : ℝ) (omega : Ω) : E :=
  ∑ j : Fin N, if (times j.castSucc).val ≤ u ∧ u < (times j.succ).val then theta j omega else 0

def filteredRefinedCoefficients {N M : ℕ} (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → E) (fine : Fin (M+1) → Icc a b) : Fin M → Ω → E :=
  fun j => filteredPredictableField times theta (fine j.castSucc).val

omit [MeasurableSpace Ω] in
theorem norm_filteredPredictableField_le {N : ℕ} (times : Fin (N+1) → Icc a b)
    (htimes : Monotone times) (theta : Fin N → Ω → E)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ j omega, ‖theta j omega‖ ≤ K) (u : ℝ) (omega : Ω) :
    ‖filteredPredictableField times theta u omega‖ ≤ K := by
  exact norm_brownianPredictableField_le times htimes
    (fun j (p : Ω × VectorPath a b ι) => theta j p.1) K hK (fun j p => hb j p.1) u (omega,0)

omit [MeasurableSpace Ω] in
theorem filteredPredictableEnergy_eq_integral_field_sq {N : ℕ}
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (omega : Ω) :
    filteredPredictableEnergy times theta (Fin.last N) omega =
      ∫ u in Icc a b, ‖filteredPredictableField times theta u omega‖^2 := by
  exact brownianPredictableEnergy_eq_integral_field_sq times htimes
    (fun j (p : Ω × VectorPath a b ι) => theta j p.1) (omega,0)

omit [MeasurableSpace Ω] in
theorem filteredPredictableField_refinement {N M : ℕ}
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) :
    filteredPredictableField fine (filteredRefinedCoefficients times theta fine) =
      filteredPredictableField times theta := by
  funext u omega
  exact congrFun (congrFun (brownianPredictableField_refinement times htimes
    (fun j (p : Ω × VectorPath a b ι) => theta j p.1) fine hfine hcover) u) (omega,0)

omit [MeasurableSpace Ω] in
theorem filteredPredictableSum_refinement {N M : ℕ} (B : Ω → VectorPath a b ι)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) :
    filteredPredictableSum (B := B) fine (filteredRefinedCoefficients times theta fine) (Fin.last M) =
      filteredPredictableSum (B := B) times theta (Fin.last N) := by
  funext omega
  exact congrFun (brownianPredictableSum_refinement times htimes
    (fun j (p : Ω × VectorPath a b ι) => theta j p.1) fine hfine hcover) (omega,B omega)

omit [MeasurableSpace Ω] in
theorem filteredPredictableSum_sub {N : ℕ} (B : Ω → VectorPath a b ι)
    (times : Fin (N+1) → Icc a b) (theta eta : Fin N → Ω → E) (k : Fin (N+1)) :
    filteredPredictableSum (B := B) times (fun j omega => theta j omega-eta j omega) k =
      fun omega => filteredPredictableSum (B := B) times theta k omega-
        filteredPredictableSum (B := B) times eta k omega := by
  funext omega
  exact congrFun (brownianPredictableSum_sub times
    (fun j (p : Ω × VectorPath a b ι) => theta j p.1)
    (fun j (p : Ω × VectorPath a b ι) => eta j p.1) k) (omega,B omega)

omit [MeasurableSpace Ω] in
theorem filteredPredictableField_sub {N : ℕ}
    (times : Fin (N+1) → Icc a b) (theta eta : Fin N → Ω → E) :
    filteredPredictableField times (fun j omega => theta j omega-eta j omega) =
      fun u omega => filteredPredictableField times theta u omega-filteredPredictableField times eta u omega := by
  funext u omega
  exact congrFun (congrFun (brownianPredictableField_sub times
    (fun j (p : Ω × VectorPath a b ι) => theta j p.1)
    (fun j (p : Ω × VectorPath a b ι) => eta j p.1)) u) (omega,0)

variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

theorem measurable_filteredPredictableField {N : ℕ}
    (times : Fin (N+1) → Icc a b) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j)) :
    Measurable (fun p : ℝ × Ω => filteredPredictableField times theta p.1 p.2) := by
  classical
  unfold filteredPredictableField
  apply Finset.measurable_sum
  intro j _
  have hc : MeasurableSet {p : ℝ × Ω | (times j.castSucc).val ≤ p.1 ∧ p.1 < (times j.succ).val} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  exact Measurable.ite hc
    (((htheta j).mono (F.le (times j.castSucc)) le_rfl).comp measurable_snd) measurable_const

theorem measurable_filteredRefinedCoefficients_at {N M : ℕ}
    (times : Fin (N+1) → Icc a b) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (j : Fin M) :
    Measurable[F (fine j.castSucc)] (filteredRefinedCoefficients times theta fine j) := by
  classical
  let : MeasurableSpace Ω := F (fine j.castSucc)
  unfold filteredRefinedCoefficients filteredPredictableField
  apply Finset.measurable_sum
  intro i _
  by_cases hi : (times i.castSucc).val ≤ (fine j.castSucc).val ∧
      (fine j.castSucc).val < (times i.succ).val
  · simp only [ite_eq_left hi]
    exact (htheta i).mono (F.mono hi.1) le_rfl
  · simp only [ite_eq_right hi]
    exact measurable_const

theorem IsFilteredBrownianPath.memLp_finiteField_two {N : ℕ}
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ j omega, ‖theta j omega‖ ≤ K) :
    MemLp (fun p : ℝ × Ω => filteredPredictableField times theta p.1 p.2) 2
      ((volume.restrict (Icc a b)).prod Q) := by
  let : IsProbabilityMeasure Q := hB.probability
  exact MemLp.of_bound (measurable_filteredPredictableField times theta htheta).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun p => norm_filteredPredictableField_le times htimes theta K hK hb p.1 p.2)

/-- Exact common-refinement isometry for two arbitrary bounded predictable
finite descriptions on the original filtered Brownian space. -/
theorem IsFilteredBrownianPath.integral_finiteSum_sub_sq {N M : ℕ}
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (Ktheta : ℝ) (hKtheta : 0 ≤ Ktheta) (hbtheta : ∀ j omega, ‖theta j omega‖ ≤ Ktheta)
    (otherTimes : Fin (M+1) → Icc a b) (hotherTimes : Monotone otherTimes) (eta : Fin M → Ω → E)
    (heta : ∀ j, Measurable[F (otherTimes j.castSucc)] (eta j))
    (Keta : ℝ) (hKeta : 0 ≤ Keta) (hbeta : ∀ j omega, ‖eta j omega‖ ≤ Keta) :
    (∫ omega,(filteredPredictableSum (B := B) times theta (Fin.last N) omega-
      filteredPredictableSum (B := B) otherTimes eta (Fin.last M) omega)^2 ∂Q) =
      ∫ p : ℝ × Ω, ‖filteredPredictableField times theta p.1 p.2-
        filteredPredictableField otherTimes eta p.1 p.2‖^2 ∂((volume.restrict (Icc a b)).prod Q) := by
  let : IsProbabilityMeasure Q := hB.probability
  obtain ⟨R,fine,hfine,hrange⟩ := exists_brownianCommonRefinement times otherTimes
  have hcover : Set.range times ⊆ Set.range fine := by rw [hrange]; exact Set.subset_union_left
  have hotherCover : Set.range otherTimes ⊆ Set.range fine := by rw [hrange]; exact Set.subset_union_right
  let thetaFine := filteredRefinedCoefficients times theta fine
  let etaFine := filteredRefinedCoefficients otherTimes eta fine
  let xi : Fin R → Ω → E := fun j omega => thetaFine j omega-etaFine j omega
  have hxi : ∀ j, Measurable[F (fine j.castSucc)] (xi j) := fun j =>
    (measurable_filteredRefinedCoefficients_at times theta htheta fine j).sub
      (measurable_filteredRefinedCoefficients_at otherTimes eta heta fine j)
  have hxiBound : ∀ j omega, ‖xi j omega‖ ≤ Ktheta+Keta := by
    intro j omega
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_filteredPredictableField_le times htimes theta Ktheta hKtheta hbtheta (fine j.castSucc).val omega)
      (norm_filteredPredictableField_le otherTimes hotherTimes eta Keta hKeta hbeta (fine j.castSucc).val omega))
  have hsum : filteredPredictableSum (B := B) fine xi (Fin.last R) = fun omega =>
      filteredPredictableSum (B := B) times theta (Fin.last N) omega-
        filteredPredictableSum (B := B) otherTimes eta (Fin.last M) omega := by
    change filteredPredictableSum (B := B) fine (fun j omega =>
      filteredRefinedCoefficients times theta fine j omega-
        filteredRefinedCoefficients otherTimes eta fine j omega) (Fin.last R) = _
    rw [filteredPredictableSum_sub,filteredPredictableSum_refinement B times htimes theta fine hfine.monotone hcover,
      filteredPredictableSum_refinement B otherTimes hotherTimes eta fine hfine.monotone hotherCover]
  have hfield : filteredPredictableField fine xi = fun u omega =>
      filteredPredictableField times theta u omega-filteredPredictableField otherTimes eta u omega := by
    change filteredPredictableField fine (fun j omega =>
      filteredRefinedCoefficients times theta fine j omega-
        filteredRefinedCoefficients otherTimes eta fine j omega) = _
    rw [filteredPredictableField_sub,filteredPredictableField_refinement times htimes theta fine hfine.monotone hcover,
      filteredPredictableField_refinement otherTimes hotherTimes eta fine hfine.monotone hotherCover]
  have hL := (hB.memLp_finiteField_two times htimes theta htheta Ktheta hKtheta hbtheta).sub
    (hB.memLp_finiteField_two otherTimes hotherTimes eta heta Keta hKeta hbeta)
  have hint : Integrable (fun p : ℝ × Ω => ‖filteredPredictableField times theta p.1 p.2-
      filteredPredictableField otherTimes eta p.1 p.2‖^2) ((volume.restrict (Icc a b)).prod Q) :=
    (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  calc
    _ = ∫ omega,(filteredPredictableSum (B := B) fine xi (Fin.last R) omega)^2 ∂Q := by rw [hsum]
    _ = ∫ omega,filteredPredictableEnergy fine xi (Fin.last R) omega ∂Q :=
      hB.integral_finiteSum_sq fine hfine.monotone xi hxi (Ktheta+Keta) (add_nonneg hKtheta hKeta) hxiBound (Fin.last R)
    _ = ∫ omega,(∫ u in Icc a b, ‖filteredPredictableField times theta u omega-
        filteredPredictableField otherTimes eta u omega‖^2) ∂Q := by
      apply integral_congr_ae
      filter_upwards [] with omega
      rw [filteredPredictableEnergy_eq_integral_field_sq fine hfine.monotone xi omega,hfield]
    _ = _ := (integral_prod_symm _ hint).symm

/-- Actual spacetime equality gives endpoint equality, by the proved difference
isometry and genuine square integrability. -/
theorem IsFilteredBrownianPath.finiteSum_ae_eq_of_field_ae_eq {N M : ℕ}
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (Ktheta : ℝ) (hKtheta : 0 ≤ Ktheta) (hbtheta : ∀ j omega, ‖theta j omega‖ ≤ Ktheta)
    (otherTimes : Fin (M+1) → Icc a b) (hotherTimes : Monotone otherTimes) (eta : Fin M → Ω → E)
    (heta : ∀ j, Measurable[F (otherTimes j.castSucc)] (eta j))
    (Keta : ℝ) (hKeta : 0 ≤ Keta) (hbeta : ∀ j omega, ‖eta j omega‖ ≤ Keta)
    (hfield : (fun p : ℝ × Ω => filteredPredictableField times theta p.1 p.2) =ᵐ[
        (volume.restrict (Icc a b)).prod Q]
      (fun p : ℝ × Ω => filteredPredictableField otherTimes eta p.1 p.2)) :
    filteredPredictableSum (B := B) times theta (Fin.last N) =ᵐ[Q]
      filteredPredictableSum (B := B) otherTimes eta (Fin.last M) := by
  have hL := (hB.memLp_finiteSum_two times theta htheta Ktheta hKtheta hbtheta (Fin.last N)).sub
    (hB.memLp_finiteSum_two otherTimes eta heta Keta hKeta hbeta (Fin.last M))
  have hz : (∫ omega,(filteredPredictableSum (B := B) times theta (Fin.last N) omega-
      filteredPredictableSum (B := B) otherTimes eta (Fin.last M) omega)^2 ∂Q) = 0 := by
    rw [hB.integral_finiteSum_sub_sq times htimes theta htheta Ktheta hKtheta hbtheta
      otherTimes hotherTimes eta heta Keta hKeta hbeta]
    apply integral_eq_zero_of_ae
    filter_upwards [hfield] with p hp
    simp [hp]
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun omega => sq_nonneg
      (filteredPredictableSum (B := B) times theta (Fin.last N) omega-
        filteredPredictableSum (B := B) otherTimes eta (Fin.last M) omega)) hL.integrable_sq).mp hz
  filter_upwards [hzero] with omega homega
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp homega)

end SqrtDiffusion.Diffusion
