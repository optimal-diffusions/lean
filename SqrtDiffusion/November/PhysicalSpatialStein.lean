import SqrtDiffusion.November.GaussianSteinIntegrability
import SqrtDiffusion.Channel.FisherDomination

open MeasureTheory Filter Real
open scoped InnerProductSpace Topology NNReal
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem integrable_normalizer_mul_of_outputLaw (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (f : E → ℝ) (hi : Integrable f (outputLaw prior u)) :
    Integrable (fun z ↦ normalizer prior u z*f z) := by
  rw [outputLaw_eq_withDensity] at hi
  have h := (integrable_withDensity_iff_integrable_smul'
    (((measurable_outputDensity prior).comp measurable_prodMk_left).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hi
  change Integrable (fun z ↦ (ENNReal.ofReal (outputDensity prior u z)).toReal • f z) volume at h
  simp_rw [ENNReal.toReal_ofReal (outputDensity_pos prior u _).le] at h
  simp only [smul_eq_mul,outputDensity,mul_assoc] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (gaussianConstant_pos (ι := ι)).ne') _).mp h

/-- L¹ of each physical flux coordinate under the output marginal follows
from the trace moment and posterior Fisher information. -/
theorem integrable_posteriorSteinCoordinate (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (v : E) (hv : ‖v‖ = 1) :
    Integrable (fun z ↦ posteriorSteinCoordinate prior u z v) (outputLaw prior u) := by
  have meas := measurable_posterior_integral prior
    ((measurable_const.inner (measurable_posteriorFluctuation prior)).mul (measurable_posteriorTimeScore prior))
    (f := fun p : (ℝ × E) × E ↦ ⟪v,posteriorFluctuation prior p.1.1 p.1.2 p.2⟫_ℝ*posteriorTimeScore prior p.1.1 p.1.2 p.2)
  apply ((integrable_trace_posteriorCovariance prior u).add
    (integrable_posteriorFisherInformation prior u)).mono' (meas.comp measurable_prodMk_left).aestronglyMeasurable
  filter_upwards with z
  let U := posteriorFluctuation prior u z
  let ζ := posteriorTimeScore prior u z
  have hi := ((memLp_posteriorFluctuation prior u z 2).integrable_norm_pow').add
    (integrable_posteriorTimeScore_sq prior u z)
  have est : ‖posteriorSteinCoordinate prior u z v‖ ≤ ∫ x, ‖U x‖^2+ζ x^2 ∂posterior prior u z := by
    apply norm_integral_le_of_norm_le hi
    filter_upwards with x
    change |⟪v,U x⟫_ℝ*ζ x| ≤ ‖U x‖^2+ζ x^2
    rw [abs_mul]
    have h₁ := abs_real_inner_le_norm v (U x)
    rw [hv,one_mul] at h₁
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (ζ x)),sq_nonneg (‖U x‖-|ζ x|),
      sq_abs (ζ x),sq_nonneg (ζ x),sq_nonneg ‖U x‖]
  rw [integral_add (g := fun x ↦ ζ x^2) (f := fun x ↦ ‖U x‖^2)
    (memLp_posteriorFluctuation prior u z 2).integrable_norm_pow' (integrable_posteriorTimeScore_sq prior u z)] at est
  dsimp only [U] at est
  rw [integral_posteriorFluctuation_norm_sq] at est
  exact est

/-- The spatial Stein identity for every bounded Lipschitz weight at a fixed
channel time, directly on the Gaussian-smoothed output law. All spatial
cutoff tests and moment/integrability estimates are conclusions of the proof. -/
theorem physical_spatial_stein (prior : Measure E) [IsProbabilityMeasure prior] (h₂ : MemLp id 2 prior)
    (u : ℝ) (W : E → ℝ) {L : ℝ≥0} (hW : LipschitzWith L W) {B : ℝ} (hb : ∀ z, ‖W z‖ ≤ B) :
    let e := EuclideanSpace.basisFun ι ℝ
    let Q := outputLaw prior u
    (∫ z, W z*covarianceEnergy prior u z ∂Q) =
      (∫ z, W z*(posteriorFisherInformation prior u z-operatorTrace (posteriorCovariance prior u z)) ∂Q)-
      ∫ z, ∑ i, lineDeriv ℝ W z (e i)*posteriorSteinCoordinate prior u z (e i) ∂Q := by
  classical
  intro e Q
  have bounded_mul {f : E → ℝ} (hf : Integrable f Q) : Integrable (fun z ↦ W z*f z) Q :=
    hf.bdd_mul hW.continuous.aestronglyMeasurable (ae_of_all _ hb)
  have iA i := integrable_posteriorSteinCoordinate prior u (e i) (e.norm_eq_one i)
  have ix i : Integrable (fun z ↦ lineDeriv ℝ W z (e i)*posteriorSteinCoordinate prior u z (e i)) Q := by
    apply (iA i).bdd_mul (measurable_lineDeriv (𝕜 := ℝ) (v := e i) hW.continuous).aestronglyMeasurable
    exact ae_of_all _ fun _ ↦ norm_lineDeriv_le_of_lipschitz ℝ (v := e i) hW
  have sumI := integrable_finsetSum Finset.univ (fun i _ ↦ ix i)
  have energy := bounded_mul (integrable_covarianceEnergy prior u)
  simp_rw [covarianceEnergy_eq_sum_norm_sq] at energy ⊢
  apply gaussian_spatial_stein_of_local_integrability prior h₂ u e W hW
  · intro i
    simpa only [mul_left_comm] using integrable_normalizer_mul_of_outputLaw prior u _ (bounded_mul (iA i))
  · exact integrable_normalizer_mul_of_outputLaw prior u _ energy
  · exact integrable_normalizer_mul_of_outputLaw prior u _ (bounded_mul
      ((integrable_posteriorFisherInformation prior u).sub (integrable_trace_posteriorCovariance prior u)))
  · exact integrable_normalizer_mul_of_outputLaw prior u _ sumI
  · filter_upwards with z i
    obtain ⟨M,_,h⟩ := latentSteinFlux_compact_bound prior h₂ u (e i) {z} (isCompact_singleton)
    have c := latentSteinFlux_joint_continuous prior h₂ u (e i)
    refine ⟨(integrable_const M).mono' (c.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (h z rfl x).1),?_⟩
    exact (integrable_const M).mono' (c.2.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (h z rfl x).2)
  · intro χ hc hs i
    exact gaussian_stein_local_integrability prior h₂ u (e i) W χ hW hc hs

end SqrtDiffusion.November
