import SqrtDiffusion.November.LatentSteinFlux

open MeasureTheory Real
open scoped InnerProductSpace Topology
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The posterior second-moment term produced by a coordinate of the flux:
centering cancels the constant, and covariance turns the quadratic term
into a squared column norm. -/
theorem flux_posterior_column (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (z e : E) (a : ℝ) :
    let C := posteriorCovariance prior u z
    let U := posteriorFluctuation prior u z
    let ν := posterior prior u z
    let f := fun x ↦ ⟪e,U x⟫_ℝ*(⟪C e,U x⟫_ℝ+a)
    Integrable f ν ∧ ∫ x, f x ∂ν = ‖C e‖^2 := by
  intro C U ν f
  have m (v : E) : MemLp (fun x ↦ ⟪v,U x⟫_ℝ) 2 ν := (memLp_posteriorFluctuation prior u z 2).const_inner v
  have ic : Integrable (fun x ↦ ⟪e,U x⟫_ℝ*⟪C e,U x⟫_ℝ) ν :=
    ((m e).mul (m (C e)) : MemLp _ 1 ν).integrable le_rfl
  have ia := (m e).integrable (by norm_num)
  have eq (x : E) : f x = ⟪e,U x⟫_ℝ*⟪C e,U x⟫_ℝ+⟪e,U x⟫_ℝ*a := mul_add ..
  have zero : (∫ x, ⟪e,U x⟫_ℝ ∂ν) = 0 := by
    simpa only [real_inner_comm e] using integral_fluctuation_inner prior u z e
  have cov := posteriorCovariance_inner_eq_integral prior u z h₂ e (C e)
  have sq : (∫ x, ⟪e,U x⟫_ℝ*⟪C e,U x⟫_ℝ ∂ν) = ‖C e‖^2 := cov.symm.trans (real_inner_self_eq_norm_sq _)
  constructor
  · exact (ic.add (ia.mul_const a)).congr (ae_of_all _ (fun x ↦ (eq x).symm))
  · simp_rw [eq]
    rw [integral_add ic (ia.mul_const a),integral_mul_const,zero,sq,zero_mul,add_zero]

/-- The actual unnormalized spatial divergence computed before averaging.
Fixing the latent variable eliminates a derivative of the third posterior
moment. The trace mismatch below disappears on averaging the centered score. -/
theorem latentSteinFlux_sum (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (z x : E) (e : OrthonormalBasis ι ℝ E) :
    let C := posteriorCovariance prior u z
    let H := fun y ↦ operatorTrace (posteriorCovariance prior u y)
    let U := posteriorFluctuation prior u z x
    let r := z-posteriorMean prior u z
    let ζ := posteriorTimeScore prior u z x
    (∑ i, fderiv ℝ (latentSteinFlux prior u (e i) x) z (e i)) =
      quadraticWeight (exp u) z x *
        ((H z-∑ i, ⟪e i,C (e i)⟫_ℝ)*ζ-ζ^2+‖U‖^2+
        ∑ i, ⟪e i,U⟫_ℝ*(⟪C (e i),U⟫_ℝ+(fderiv ℝ H z (e i)-⟪r,C (e i)⟫_ℝ))) := by
  intro C H U r ζ
  let k := quadraticWeight (exp u) z x
  let rem := fun i ↦ ⟪e i,U⟫_ℝ*(⟪C (e i),U⟫_ℝ+(fderiv ℝ H z (e i)-⟪r,C (e i)⟫_ℝ))
  have one i : fderiv ℝ (latentSteinFlux prior u (e i) x) z (e i) =
      k*((-(⟪r-U,e i⟫_ℝ*⟪e i,U⟫_ℝ)*ζ-⟪e i,C (e i)⟫_ℝ*ζ)+⟪e i,U⟫_ℝ^2+rem i) := by
    rw [latentSteinFlux_derivative prior h₂ u z (e i) x]; dsimp [k,C,H,r,U,ζ,rem]; ring
  simp_rw [one]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [neg_mul,Finset.sum_neg_distrib,←Finset.sum_mul]
  rw [e.sum_inner_mul_inner (r-U) U,e.sum_sq_inner_right U,inner_sub_left,real_inner_self_eq_norm_sq]
  have hz : ζ = ⟪r,U⟫_ℝ-(‖U‖^2-H z) := rfl
  dsimp only [rem,k]; rw [hz]; ring

/-- The Gaussian-smoothed posterior's centered Stein divergence. The prior
integral differentiates the individual latent fluxes, and requires only
the original finite second moment. -/
theorem gaussian_posterior_stein_divergence (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (z : E) (e : OrthonormalBasis ι ℝ E) :
    (∫ x, ∑ i, fderiv ℝ (latentSteinFlux prior u (e i) x) z (e i) ∂prior) =
      normalizer prior u z*((∑ i, ‖posteriorCovariance prior u z (e i)‖^2)-
        posteriorFisherInformation prior u z+operatorTrace (posteriorCovariance prior u z)) := by
  let C := posteriorCovariance prior u z
  let H := fun y ↦ operatorTrace (posteriorCovariance prior u y)
  let U := posteriorFluctuation prior u z
  let ζ := posteriorTimeScore prior u z
  let ν := posterior prior u z
  let a i := fderiv ℝ H z (e i)-⟪z-posteriorMean prior u z,C (e i)⟫_ℝ
  let f i x := ⟪e i,U x⟫_ℝ*(⟪C (e i),U x⟫_ℝ+a i)
  let c := H z-∑ i, ⟪e i,C (e i)⟫_ℝ
  let F x := c*ζ x-ζ x^2+‖U x‖^2+∑ i, f i x
  have eq x : (∑ i, fderiv ℝ (latentSteinFlux prior u (e i) x) z (e i)) =
      quadraticWeight (exp u) z x • F x := latentSteinFlux_sum prior h₂ u z x e
  simp_rw [eq]
  rw [weighted_integral_eq_normalizer_smul,smul_eq_mul]
  congr 1
  have iζ : Integrable (fun x ↦ c*ζ x) ν := ((memLp_posteriorTimeScore prior u z).integrable (by norm_num)).const_mul c
  have i₂ := integrable_posteriorTimeScore_sq prior u z
  have iU := (memLp_posteriorFluctuation prior u z 2).integrable_norm_pow'
  have ifS : Integrable (fun x ↦ ∑ i, f i x) ν := integrable_finsetSum _ (fun i _ ↦ (flux_posterior_column prior h₂ u z (e i) (a i)).1)
  have isub : Integrable (fun x ↦ c*ζ x-ζ x^2) ν := iζ.sub i₂
  have iplus : Integrable (fun x ↦ c*ζ x-ζ x^2+‖U x‖^2) ν := isub.add iU
  change (∫ x, (c*ζ x-ζ x^2+‖U x‖^2)+∑ i, f i x ∂ν) = _
  rw [integral_add iplus ifS,integral_add isub iU,
    integral_sub (f := fun x ↦ c*ζ x) (g := fun x ↦ ζ x^2) iζ i₂,integral_const_mul,integral_finsetSum _ (f := f) (fun i _ ↦ (flux_posterior_column prior h₂ u z (e i) (a i)).1)]
  have each i : (∫ x, f i x ∂posterior prior u z) = ‖C (e i)‖^2 := (flux_posterior_column prior h₂ u z (e i) (a i)).2
  simp_rw [each]
  dsimp only [ζ,ν,C]
  rw [integral_posteriorTimeScore,integral_posteriorFluctuation_norm_sq]
  unfold posteriorFisherInformation; ring

end SqrtDiffusion.November
