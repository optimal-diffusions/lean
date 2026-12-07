import SqrtDiffusion.Diffusion.BrownianEnergyContinuity

/-! # L1 convergence of actual bounded coefficient energies -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "Ω" => H × VectorPath a b ι
local notation "E" => EuclideanSpace ℝ ι

/-- Spacetime L2 convergence yields genuine L1 convergence of actual energies. -/
theorem tendsto_integral_abs_brownianFieldEnergy_sub
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : ℝ → Ω → E) (ThetaSeq : ℕ → ℝ → Ω → E)
    (hTheta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2))
    (hThetaSeq : ∀ n, Measurable (fun z : ℝ × Ω => ThetaSeq n z.1 z.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hThetaBound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω‖ ≤ K)
    (hSeqBound : ∀ n u, u ∈ Icc a b → ∀ ω, ‖ThetaSeq n u ω‖ ≤ K)
    (hL2 : Tendsto (fun n =>
      ∫ z : ℝ × Ω, ‖ThetaSeq n z.1 z.2 - Theta z.1 z.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))))
      atTop (𝓝 (0 : ℝ))) :
    Integrable (brownianFieldEnergy Theta) (μ.prod (vectorPathLaw hab ι)) ∧
    (∀ n, Integrable (brownianFieldEnergy (ThetaSeq n))
      (μ.prod (vectorPathLaw hab ι))) ∧
    Tendsto (fun n => ∫ ω,
      |brownianFieldEnergy (ThetaSeq n) ω - brownianFieldEnergy Theta ω|
        ∂μ.prod (vectorPathLaw hab ι)) atTop (𝓝 (0 : ℝ)) := by
  refine ⟨integrable_brownianFieldEnergy hab μ Theta hTheta K hK hThetaBound,
    fun n => integrable_brownianFieldEnergy hab μ (ThetaSeq n) (hThetaSeq n)
      K hK (hSeqBound n), ?_⟩
  have hu : Tendsto (fun n => 2 * K * Real.sqrt (b - a) *
      Real.sqrt (∫ z : ℝ × Ω, ‖ThetaSeq n z.1 z.2 - Theta z.1 z.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι)))))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      (tendsto_const_nhds.mul hL2.sqrt : Tendsto
        (fun n => 2 * K * Real.sqrt (b - a) *
          Real.sqrt (∫ z : ℝ × Ω, ‖ThetaSeq n z.1 z.2 - Theta z.1 z.2‖ ^ 2
            ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι)))))
        atTop (𝓝 (2 * K * Real.sqrt (b - a) * Real.sqrt 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    exact integral_nonneg (fun _ => abs_nonneg _)
  · intro n
    exact integral_abs_brownianFieldEnergy_sub_le hab μ (ThetaSeq n) Theta
      (hThetaSeq n) hTheta K hK (hSeqBound n) hThetaBound


omit [MeasurableSpace H] in
/-- Existing finite-energy API specialized to the proposed energy definition. -/
theorem brownianPredictableEnergy_eq_brownianFieldEnergy {N : ℕ}
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) :
    brownianPredictableEnergy times theta (Fin.last N) =
      brownianFieldEnergy (brownianPredictableField times theta) := by
  funext ω
  exact brownianPredictableEnergy_eq_integral_field_sq times htimes theta ω


/-- Source-facing finite-approximation consumer, preserving every original grid. -/
theorem tendsto_integral_abs_brownianPredictableEnergy_sub
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (theta : (n : ℕ) → Fin (N n) → Ω → E)
    (htheta : ∀ n j,
      Measurable[brownianHistoryFiltration hab (times n j.castSucc)] (theta n j))
    (Theta : ℝ → Ω → E)
    (hTheta : Measurable (fun z : ℝ × Ω => Theta z.1 z.2))
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ n j ω, ‖theta n j ω‖ ≤ K)
    (hThetaBound : ∀ u ∈ Icc a b, ∀ ω, ‖Theta u ω‖ ≤ K)
    (hL2 : Tendsto (fun n =>
      ∫ z : ℝ × Ω,
        ‖brownianPredictableField (times n) (theta n) z.1 z.2 - Theta z.1 z.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))))
      atTop (𝓝 (0 : ℝ))) :
    Integrable (brownianFieldEnergy Theta) (μ.prod (vectorPathLaw hab ι)) ∧
    (∀ n, Integrable (brownianPredictableEnergy (times n) (theta n) (Fin.last (N n)))
      (μ.prod (vectorPathLaw hab ι))) ∧
    Tendsto (fun n => ∫ ω,
      |brownianPredictableEnergy (times n) (theta n) (Fin.last (N n)) ω -
        brownianFieldEnergy Theta ω|
        ∂μ.prod (vectorPathLaw hab ι)) atTop (𝓝 (0 : ℝ)) := by
  have h := tendsto_integral_abs_brownianFieldEnergy_sub hab μ Theta
    (fun n => brownianPredictableField (times n) (theta n)) hTheta
    (fun n => measurable_brownianPredictableField hab (times n) (theta n) (htheta n))
    K hK hThetaBound
    (fun n u _ ω => norm_brownianPredictableField_le (times n) (htimes n)
      (theta n) K hK (hbound n) u ω) hL2
  have henergy (n : ℕ) :
      brownianFieldEnergy (brownianPredictableField (times n) (theta n)) =
        brownianPredictableEnergy (times n) (theta n) (Fin.last (N n)) :=
    (brownianPredictableEnergy_eq_brownianFieldEnergy (times n) (htimes n) (theta n)).symm
  simpa only [henergy] using h


end SqrtDiffusion.Diffusion
