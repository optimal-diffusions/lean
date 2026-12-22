import SqrtDiffusion.CurrentMatching.ExactGaussianQuartet
import DiffusionLower.Revision20261203.PreprocessingFiniteRun

/-! The conditioned adaptive transcript law is exactly the pushforward
of an independent seed and the boxed original Gaussian latent. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactGaussian
open DiffusionLower DiffusionLower.Revision20261203
variable {S : Type*} [MeasurableSpace S] {M n : ℕ}

def boxedGaussian (M : ℕ) (B : ℝ) : Measure (Euc M) :=
  ((stdGaussian (Euc M)) (gaussianCoordinateBox B))⁻¹ •
    (stdGaussian (Euc M)).restrict (gaussianCoordinateBox B)

theorem boxedGaussian_probability {B : ℝ} (hBox : ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤
    (stdGaussian (Euc M)) (gaussianCoordinateBox B)) : IsProbabilityMeasure (boxedGaussian M B) := by
  have hp : (stdGaussian (Euc M)) (gaussianCoordinateBox B) ≠ 0 :=
    ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le hBox).ne'
  constructor
  rw [boxedGaussian,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

theorem boxedGaussian_legal (M : ℕ) (B : ℝ) : ∀ᵐ u ∂boxedGaussian M B, ∀ i, |u i|≤B := by
  apply Measure.ae_smul_measure
  exact ae_restrict_mem (gaussianCoordinateBox_measurable B)

theorem conditioned_eq_map (A : AdaptiveLinearProgram S M) (ν : Measure S)
    [IsProbabilityMeasure ν] (n : ℕ) (B : ℝ) :
    gaussianStageConditioned A ν n B =
      (ν.prod (boxedGaussian M B)).map (fun p => (A.runStage p.1 p.2 n,p.2)) := by
  let U := A.stageObservedLaw ν n
  let F : Set (GaussianStage S M n × Euc M) := Prod.snd ⁻¹' gaussianCoordinateBox B
  let r := fun p : S × Euc M => (A.runStage p.1 p.2 n,p.2)
  have hr : Measurable r := (A.measurable_runStage n).prodMk measurable_snd
  have hF : MeasurableSet F := (gaussianCoordinateBox_measurable B).preimage measurable_snd
  have hmass : U F = (stdGaussian (Euc M)) (gaussianCoordinateBox B) := by
    rw [← Measure.map_apply measurable_snd (gaussianCoordinateBox_measurable B),A.original_latent_marginal ν n]
  have hU : U = (ν.prod (stdGaussian (Euc M))).map r := A.stageObservedLaw_eq_map_runStage ν n
  change (U F)⁻¹ • U.restrict F = _
  rw [hmass,hU,Measure.restrict_map hr hF,← Measure.map_smul _ hr.aemeasurable]
  have he : r ⁻¹' F = univ ×ˢ gaussianCoordinateBox B := by ext p; simp [r,F]
  rw [he,← Measure.prod_restrict,Measure.restrict_univ,← Measure.prod_smul_right]
  rfl

theorem integral_conditioned_le (A : AdaptiveLinearProgram S M) (ν : Measure S) [IsProbabilityMeasure ν]
    {B : ℝ} (hBox : ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤
      (stdGaussian (Euc M)) (gaussianCoordinateBox B))
    (g : GaussianStage S M n × Euc M → ℝ) (hg : Measurable g)
    (hg0 : ∀ p, 0≤g p) (hg1 : ∀ p, g p≤1) {τ : ℝ}
    (hUniform : ∀ u : Euc M, (∀ i, |u i|≤B) → ∫ s, g (A.runStage s u n,u) ∂ν ≤ τ) :
    ∫ p, g p ∂gaussianStageConditioned A ν n B ≤ τ := by
  let := boxedGaussian_probability hBox
  let r := fun p : S × Euc M => (A.runStage p.1 p.2 n,p.2)
  have hr : Measurable r := (A.measurable_runStage n).prodMk measurable_snd
  have hint : Integrable (g ∘ r) (ν.prod (boxedGaussian M B)) :=
    Integrable.of_bound (hg.comp hr).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
      change ‖g (r p)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (hg0 _)]; exact hg1 _)
  rw [conditioned_eq_map,integral_map hr.aemeasurable hg.aestronglyMeasurable]
  change (∫ p, (g ∘ r) p ∂ν.prod (boxedGaussian M B)) ≤ τ
  rw [integral_prod_symm _ hint]
  calc
    _ ≤ ∫ _ : Euc M, τ ∂boxedGaussian M B := by
      apply integral_mono_ae hint.integral_prod_right (integrable_const τ)
      filter_upwards [boxedGaussian_legal M B] with u hu
      exact hUniform u hu
    _ = τ := by simp

end SqrtDiffusion.CurrentMatching.ExactGaussian
