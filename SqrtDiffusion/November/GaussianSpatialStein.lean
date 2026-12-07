import SqrtDiffusion.November.PosteriorSteinDivergence
import SqrtDiffusion.November.AveragedSpatialStein

open MeasureTheory Filter Real
open scoped InnerProductSpace Topology NNReal
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The coordinate of A is the actual posterior moment E[⟨e,U⟩ ζ]. -/
def posteriorSteinCoordinate (prior : Measure E) [IsFiniteMeasure prior]
    (u : ℝ) (z e : E) : ℝ :=
  ∫ x, ⟪e,posteriorFluctuation prior u z x⟫_ℝ*posteriorTimeScore prior u z x ∂posterior prior u z

theorem integral_latentSteinFlux (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (z e : E) :
    (∫ x, latentSteinFlux prior u e x z ∂prior) =
      normalizer prior u z*posteriorSteinCoordinate prior u z e := by
  simp_rw [latentSteinFlux,mul_assoc]
  exact weighted_integral_eq_normalizer_smul prior u z _

/-- Rewrite an actual output-law expectation using the physical Gaussian
channel, its positive density and its normalizing constant. -/
theorem outputLaw_integral_normalizer (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (f : E → ℝ) :
    (∫ z, f z ∂outputLaw prior u) = gaussianConstant ι*(∫ z, normalizer prior u z*f z) := by
  rw [outputLaw_eq_withDensity,integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [ENNReal.toReal_ofReal (outputDensity_pos prior u _).le,smul_eq_mul,outputDensity,mul_assoc]
    exact integral_const_mul ..
  · exact ((measurable_outputDensity prior).comp measurable_prodMk_left).ennreal_ofReal
  · exact ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)

/-- Spatial Stein directly for the Gaussian-smoothed output law. The local
joint integrability premises refer to the latent Gaussian kernel, not a
spatial identity or a limit of boundary terms. W can already include b². -/
theorem gaussian_spatial_stein_of_local_integrability (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (e : OrthonormalBasis ι ℝ E)
    (W : E → ℝ) {L : ℝ≥0} (hW : LipschitzWith L W) :
    let Z := fun x i ↦ latentSteinFlux prior u (e i) x
    let A := fun i z ↦ posteriorSteinCoordinate prior u z (e i)
    let F₂ := fun z ↦ ∑ i, ‖posteriorCovariance prior u z (e i)‖^2
    let JH := fun z ↦ posteriorFisherInformation prior u z-operatorTrace (posteriorCovariance prior u z)
    let X := fun z ↦ ∑ i, lineDeriv ℝ W z (e i)*A i z
    let N := normalizer prior u
    (∀ i, Integrable (fun z ↦ W z*(N z*A i z))) →
    Integrable (fun z ↦ N z*(W z*F₂ z)) →
    Integrable (fun z ↦ N z*(W z*JH z)) →
    Integrable (fun z ↦ N z*X z) →
    (∀ᵐ z ∂volume, ∀ i, Integrable (fun x ↦ Z x i z) prior ∧
      Integrable (fun x ↦ fderiv ℝ (Z x i) z (e i)) prior) →
    (∀ χ : E → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ → ∀ i,
      Integrable (fun p : E × E ↦ χ p.2*(lineDeriv ℝ W p.2 (e i)*Z p.1 i p.2+
        W p.2*fderiv ℝ (Z p.1 i) p.2 (e i))) (prior.prod volume) ∧
      Integrable (fun p : E × E ↦ fderiv ℝ χ p.2 (e i)*(W p.2*Z p.1 i p.2)) (prior.prod volume)) →
    (∫ z, W z*F₂ z ∂outputLaw prior u) =
      (∫ z, W z*JH z ∂outputLaw prior u)-(∫ z, X z ∂outputLaw prior u) := by
  intro Z A F₂ JH X N iA iE iS iX slice loc
  let bulk z := (N z*(W z*F₂ z)-N z*(W z*JH z))+N z*X z
  have ib : Integrable bulk := (iE.sub iS).add iX
  have h := averaged_spatial_stein prior volume e W hW Z (fun x i ↦ contDiff_latentSteinFlux prior h₂ u (e i) x)
    (fun i z ↦ W z*(N z*A i z)) bulk iA ib ?_ ?_ loc
  · simp_rw [outputLaw_integral_normalizer]
    change (∫ z, (N z*(W z*F₂ z)-N z*(W z*JH z))+N z*X z) = 0 at h
    have isub : Integrable (fun z ↦ N z*(W z*F₂ z)-N z*(W z*JH z)) := iE.sub iS
    rw [integral_add isub iX,integral_sub iE iS] at h
    change gaussianConstant ι*_ = gaussianConstant ι*_-gaussianConstant ι*_
    rw [←mul_sub]; congr 1; linarith
  · filter_upwards [slice] with z iz
    have eq i : (∫ x, lineDeriv ℝ W z (e i)*Z x i z+W z*fderiv ℝ (Z x i) z (e i) ∂prior) =
        N z*(lineDeriv ℝ W z (e i)*A i z)+W z*(∫ x, fderiv ℝ (Z x i) z (e i) ∂prior) := by
      rw [integral_add ((iz i).1.const_mul _) ((iz i).2.const_mul _),integral_const_mul,integral_const_mul]
      change lineDeriv ℝ W z (e i)*(∫ x, latentSteinFlux prior u (e i) x z ∂prior)+_ = _
      rw [integral_latentSteinFlux]
      dsimp [N,A]; ring
    simp_rw [eq,Finset.sum_add_distrib,←Finset.mul_sum,←integral_finsetSum _ (fun i _ ↦ (iz i).2)]
    change bulk z = N z*X z+W z*∫ x, ∑ i, fderiv ℝ (latentSteinFlux prior u (e i) x) z (e i) ∂prior
    rw [gaussian_posterior_stein_divergence prior h₂ u z e]
    dsimp only [bulk,N,F₂,JH]; ring
  · intro i z
    rw [integral_const_mul]
    exact congrArg (W z*·) (integral_latentSteinFlux prior u z (e i)).symm

end SqrtDiffusion.November
