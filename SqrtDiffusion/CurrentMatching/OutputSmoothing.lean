import SqrtDiffusion.CurrentMatching.OutputRandomization
import DiffusionLower.Model.Basic
import SqrtDiffusion.Posterior.GaussianHypercontractivity
import SqrtDiffusion.Probability.HellingerContraction
import SqrtDiffusion.Legacy.Probability.TotalVariationContraction

/-! Literal reduction to unit noise by independent output smoothing, including
the endpoint δ=1. The oracle and all score evaluations remain unchanged. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.OutputSmoothing
open SqrtDiffusion SqrtDiffusion.CurrentMatching
variable {d : ℕ}
attribute [local instance] isProbabilityMeasure_smoothed

def addNoise (δ : ℝ) (p : Euc d × Euc d) : Euc d := p.1 + Real.sqrt (1-δ) • p.2

theorem measurable_addNoise (δ : ℝ) : Measurable (addNoise (d:=d) δ) := by
  unfold addNoise
  fun_prop

def noiseKernel (d : ℕ) (δ : ℝ) : Kernel (Euc d) (Euc d) :=
  OutputRandomization.kernel (stdGaussian (Euc d)) (addNoise δ) (measurable_addNoise δ)

instance (δ : ℝ) : IsMarkovKernel (noiseKernel d δ) := by
  unfold noiseKernel
  infer_instance

theorem noiseKernel_comp (μ : Measure (Euc d)) [IsProbabilityMeasure μ] (δ : ℝ) :
    noiseKernel d δ ∘ₘ μ = smoothed μ (1-δ) := by
  rw [noiseKernel,OutputRandomization.kernel_comp]
  rfl

/-- Orthogonal Gaussian mixing gives exactly the missing variance 1−δ.
No positivity beyond 0≤δ≤1 is needed for this distribution identity. -/
theorem noiseKernel_smoothed (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    noiseKernel d δ ∘ₘ smoothed π δ = smoothed π 1 := by
  let γ := stdGaussian (Euc d)
  let mix : Euc d × Euc d → Euc d := fun p => Real.sqrt δ • p.1 + Real.sqrt (1-δ) • p.2
  have hrot : Real.sqrt δ ^ 2 + Real.sqrt (1-δ) ^ 2 = 1 := by
    rw [Real.sq_sqrt hδ,Real.sq_sqrt (sub_nonneg.mpr hδ1)]
    ring
  have hm : MeasurePreserving mix (γ.prod γ) γ :=
    SqrtDiffusion.Posterior.measurePreserving_gaussianMix _ _ hrot
  have hp := ((MeasurePreserving.id π).prod hm).map_eq
  have hmap := Measure.map_prod_map (π.prod γ) γ
    (f:=fun p => p.1+Real.sqrt δ • p.2) (g:=id) (by fun_prop) measurable_id
  rw [Measure.map_id] at hmap
  have hAssoc : (π.prod γ).prod γ = (π.prod (γ.prod γ)).map MeasurableEquiv.prodAssoc.symm := by
    rw [← Measure.prodAssoc_prod,Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
    simp
  rw [noiseKernel_comp,smoothed,smoothed,smoothed,hmap,
    Measure.map_map (by fun_prop) (by fun_prop),hAssoc,
    Measure.map_map (by fun_prop) (by fun_prop)]
  change (π.prod (γ.prod γ)).map (fun p => p.1+Real.sqrt δ • p.2.1+Real.sqrt (1-δ) • p.2.2) =
    (π.prod γ).map (fun p => p.1+Real.sqrt 1 • p.2)
  rw [← hp,Measure.map_map (by fun_prop) ((MeasurePreserving.id π).prod hm).measurable]
  congr 1
  funext p
  simp [mix,add_assoc]

theorem smoothing_tv (π Q : Measure (Euc d)) [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    totalVariationDistance (smoothed π 1) (noiseKernel d δ ∘ₘ Q) ≤
      totalVariationDistance (smoothed π δ) Q := by
  simpa only [noiseKernel_smoothed π hδ hδ1] using
    totalVariationDistance_comp_le (smoothed π δ) Q (noiseKernel d δ)

theorem smoothing_squaredHellinger (π Q : Measure (Euc d))
    [IsProbabilityMeasure π] [IsProbabilityMeasure Q] {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    squaredHellinger (smoothed π 1) (noiseKernel d δ ∘ₘ Q) ≤ squaredHellinger (smoothed π δ) Q := by
  simpa only [noiseKernel_smoothed π hδ hδ1] using
    squaredHellinger_comp_le (smoothed π δ) Q (noiseKernel d δ)

theorem smoothing_hellinger (π Q : Measure (Euc d))
    [IsProbabilityMeasure π] [IsProbabilityMeasure Q] {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.sqrt (squaredHellinger (smoothed π 1) (noiseKernel d δ ∘ₘ Q)) ≤
      Real.sqrt (squaredHellinger (smoothed π δ) Q) :=
  Real.sqrt_le_sqrt (smoothing_squaredHellinger π Q hδ hδ1)

def smoothAlgorithm {Ω Q R : Type*} [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace R]
    (A : Algorithm Ω Q R (Euc d)) (δ : ℝ) : Algorithm (Ω × Euc d) Q R (Euc d) :=
  OutputRandomization.append A (addNoise δ) (measurable_addNoise δ)

theorem smoothAlgorithm_count {Ω Q R : Type*} [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace R]
    (A : Algorithm Ω Q R (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (δ : ℝ) (f : Q → R) (hf : Measurable f) :
    (∫⁻ w, (smoothAlgorithm A δ).queryCount f w ∂μ.prod (stdGaussian (Euc d))) =
      ∫⁻ w, A.queryCount f w ∂μ :=
  OutputRandomization.append_count_law A μ _ _ _ f hf

theorem smoothAlgorithm_output {Ω Q R : Type*} [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace R]
    (A : Algorithm Ω Q R (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (δ : ℝ) (f : Q → R) (hf : Measurable f) :
    (μ.prod (stdGaussian (Euc d))).map ((smoothAlgorithm A δ).result f) =
      noiseKernel d δ ∘ₘ μ.map (A.result f) :=
  OutputRandomization.append_output_law A μ _ _ _ f hf

theorem smoothAlgorithm_terminates_iff {Ω Q R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace R]
    (A : Algorithm Ω Q R (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (δ : ℝ) (f : Q → R) (hf : Measurable f) :
    (∀ᵐ w ∂μ.prod (stdGaussian (Euc d)), (smoothAlgorithm A δ).Halts f w) ↔ ∀ᵐ w ∂μ, A.Halts f w :=
  OutputRandomization.append_terminates_iff A μ _ _ _ f hf

end DiffusionLower.CurrentManuscript.OutputSmoothing
