import DiffusionLower.CurrentManuscript.CovariancePathExpectation
import DiffusionLower.CurrentManuscript.InformationIntrinsic
import SqrtDiffusion.CurrentUpper.Occupation

/-! The source's expected Frobenius occupation, using actual normalized covariance matrices and channel marginals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Posterior SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
namespace DiffusionLower.CurrentManuscript
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 900000

theorem expected_frobenius_occupation_le_information {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b : ℝ} (hab : a≤b) (Z : ℝ → Ω → E)
    (mZ : Measurable (Function.uncurry Z)) (law : ∀t∈Icc a b,P.map (Z t)=outputLaw μ t) :
    Integrable (fun ω => ∫t in a..b,sqrt (frobeniusSq (channelCovarianceMatrix μ t (Z t ω)))) P ∧
      (∫ω,(∫t in a..b,sqrt (frobeniusSq (channelCovarianceMatrix μ t (Z t ω)))) ∂P)≤
        sqrt ((b-a)*(channelMutualInformation μ b).toReal) := by
  simp_rw [SqrtDiffusion.CurrentUpper.current_covarianceEnergy_eq]
  exact expected_covariance_occupation_le_information P μ hμ hab Z mZ law

theorem expected_frobenius_occupation_horizon {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {T₀ b δ D ell : ℝ} (hT : 0<T₀)
    (hMoment : (∫x,‖x‖^2 ∂μ)≤T₀) (hδ : 0<δ) (hab : -log T₀/2≤b)
    (hb : b≤-log δ/2) (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D)
    (hEll : 1≤ell) (hDuration : b-(-log T₀/2)≤ell) (Z : ℝ → Ω → E)
    (mZ : Measurable (Function.uncurry Z))
    (law : ∀t∈Icc (-log T₀/2) b,P.map (Z t)=outputLaw μ t) :
    (∫ω,(∫t in (-log T₀/2)..b,sqrt (frobeniusSq (channelCovarianceMatrix μ t (Z t ω)))) ∂P)≤
      sqrt 513*sqrt D*ell := by
  have hBase := (expected_frobenius_occupation_le_information P μ hμ hab Z mZ law).2
  have hInfo := channel_information_horizon_bound μ hμ hT hMoment hδ hab hb hD
  have hD1 : 1≤D := (one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans hD
  have hH : 0≤b-(-log T₀/2) := sub_nonneg.2 hab
  have hDE : 1≤D*ell := one_le_mul_of_one_le_of_one_le hD1 hEll
  have hInfoL : (channelMutualInformation μ b).toReal≤513*D*ell := by
    have hh := mul_le_mul_of_nonneg_left hDuration (show 0≤512*D by positivity)
    nlinarith
  apply hBase.trans
  have hProduct : (b-(-log T₀/2))*(channelMutualInformation μ b).toReal≤513*D*ell^2 := by
    calc
      _ ≤ (b-(-log T₀/2))*(513*D*ell) := mul_le_mul_of_nonneg_left hInfoL hH
      _ ≤ ell*(513*D*ell) := mul_le_mul_of_nonneg_right hDuration (by positivity)
      _ = _ := by ring
  apply (sqrt_le_sqrt hProduct).trans_eq
  rw [sqrt_mul (show 0≤513*D by positivity),sqrt_mul (by norm_num : (0:ℝ)≤513),
    sqrt_sq (show 0≤ell by linarith)]

theorem expected_frobenius_occupation_canonical (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a b : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) :
    let P := (outputLaw μ a).prod (vectorPathLaw hab ι)
    let Z := fun t p => forcingExtension hab (reverseSolutionPath μ hD hm hη hab p) t
    (∫p,(∫t in a..b,sqrt (frobeniusSq (channelCovarianceMatrix μ t (Z t p)))) ∂P)≤
      sqrt ((b-a)*(channelMutualInformation μ b).toReal) := by
  intro P Z
  let Ω := E × VectorPath a b ι
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hμ := memLp_prior_of_nn_moment μ hm
  have hZ : Continuous (fun p : ℝ × Ω => Z p.1 p.2) := by
    change Continuous (fun p : ℝ × Ω => reverseSolutionPath μ hD hm hη hab p.2 (projIcc a b hab p.1))
    exact ((continuous_reverseSolutionPath μ hD hm hη hab).comp continuous_snd).eval
      (continuous_projIcc.comp continuous_fst)
  apply (expected_frobenius_occupation_le_information P μ hμ hab Z hZ.measurable ?_).2
  intro t ht
  have hEq : Z t=(fun p => reverseSolutionPath μ hD hm hη hab p ⟨t,ht⟩) := by
    funext p
    exact forcingExtension_of_mem hab _ ht
  rw [hEq]
  exact SqrtDiffusion.CurrentUpper.reverse_sde_channel_marginals μ hD hm hη hab ⟨t,ht⟩

end DiffusionLower.CurrentManuscript
