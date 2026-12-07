import SqrtDiffusion.Diffusion.FilteredFieldEnergyContinuity

/-! # L1 convergence of actual bounded coefficient energies -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ}
variable (F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
local notation "E" => EuclideanSpace ℝ ι

/-- Spacetime L2 convergence yields genuine L1 convergence of actual energies. -/
theorem tendsto_integral_abs_filteredFieldEnergy_sub
    (hab : a ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Theta : ℝ → Ω → E) (ThetaSeq : ℕ → ℝ → Ω → E)
    (hTheta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2))
    (hThetaSeq : ∀ n, Measurable (fun z : ℝ × Ω => ThetaSeq n z.1 z.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hThetaBound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω‖ ≤ K)
    (hSeqBound : ∀ n u, u ∈ Icc a b → ∀ ω, ‖ThetaSeq n u ω‖ ≤ K)
    (hL2 : Tendsto (fun n =>
      ∫ z : ℝ × Ω, ‖ThetaSeq n z.1 z.2 - Theta z.1 z.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod μ))
      atTop (𝓝 (0 : ℝ))) :
    Integrable (filteredFieldEnergy (a := a) (b := b) Theta) μ ∧
    (∀ n, Integrable (filteredFieldEnergy (a := a) (b := b) (ThetaSeq n))
      μ) ∧
    Tendsto (fun n => ∫ ω,
      |filteredFieldEnergy (a := a) (b := b) (ThetaSeq n) ω - filteredFieldEnergy (a := a) (b := b) Theta ω|
        ∂μ) atTop (𝓝 (0 : ℝ)) := by
  refine ⟨integrable_filteredFieldEnergy hab μ Theta hTheta K hK hThetaBound,
    fun n => integrable_filteredFieldEnergy hab μ (ThetaSeq n) (hThetaSeq n)
      K hK (hSeqBound n), ?_⟩
  have hu : Tendsto (fun n => 2 * K * Real.sqrt (b - a) *
      Real.sqrt (∫ z : ℝ × Ω, ‖ThetaSeq n z.1 z.2 - Theta z.1 z.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod μ)))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      (tendsto_const_nhds.mul hL2.sqrt : Tendsto
        (fun n => 2 * K * Real.sqrt (b - a) *
          Real.sqrt (∫ z : ℝ × Ω, ‖ThetaSeq n z.1 z.2 - Theta z.1 z.2‖ ^ 2
            ∂((volume.restrict (Icc a b)).prod μ)))
        atTop (𝓝 (2 * K * Real.sqrt (b - a) * Real.sqrt 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    exact integral_nonneg (fun _ => abs_nonneg _)
  · intro n
    exact integral_abs_filteredFieldEnergy_sub_le hab μ (ThetaSeq n) Theta
      (hThetaSeq n) hTheta K hK (hSeqBound n) hThetaBound


omit [MeasurableSpace Ω] in
/-- Existing finite-energy API specialized to the proposed energy definition. -/
theorem filteredPredictableEnergy_eq_filteredFieldEnergy {N : ℕ}
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) :
    filteredPredictableEnergy times theta (Fin.last N) =
      filteredFieldEnergy (a := a) (b := b) (filteredPredictableField times theta) := by
  funext ω
  exact filteredPredictableEnergy_eq_integral_field_sq times htimes theta ω


/-- Source-facing finite-approximation consumer, preserving every original grid. -/
theorem tendsto_integral_abs_filteredPredictableEnergy_sub
    (hab : a ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (theta : (n : ℕ) → Fin (N n) → Ω → E)
    (htheta : ∀ n j,
      Measurable[F (times n j.castSucc)] (theta n j))
    (Theta : ℝ → Ω → E)
    (hTheta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ n j ω, ‖theta n j ω‖ ≤ K)
    (hThetaBound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω‖ ≤ K)
    (hL2 : Tendsto (fun n =>
      ∫ z : ℝ × Ω,
        ‖filteredPredictableField (times n) (theta n) z.1 z.2 - Theta z.1 z.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod μ))
      atTop (𝓝 (0 : ℝ))) :
    Integrable (filteredFieldEnergy (a := a) (b := b) Theta) μ ∧
    (∀ n, Integrable (filteredPredictableEnergy (times n) (theta n) (Fin.last (N n)))
      μ) ∧
    Tendsto (fun n => ∫ ω,
      |filteredPredictableEnergy (times n) (theta n) (Fin.last (N n)) ω -
        filteredFieldEnergy (a := a) (b := b) Theta ω|
        ∂μ) atTop (𝓝 (0 : ℝ)) := by
  have h := tendsto_integral_abs_filteredFieldEnergy_sub hab μ Theta
    (fun n => filteredPredictableField (times n) (theta n)) hTheta
    (fun n => measurable_filteredPredictableField (times n) (theta n) (htheta n))
    K hK hThetaBound
    (fun n u _ ω => norm_filteredPredictableField_le (times n) (htimes n)
      (theta n) K hK (hbound n) u ω) hL2
  have henergy (n : ℕ) :
      filteredFieldEnergy (a := a) (b := b) (filteredPredictableField (times n) (theta n)) =
        filteredPredictableEnergy (times n) (theta n) (Fin.last (N n)) :=
    (filteredPredictableEnergy_eq_filteredFieldEnergy (times n) (htimes n) (theta n)).symm
  simpa only [henergy] using h


end SqrtDiffusion.Diffusion
