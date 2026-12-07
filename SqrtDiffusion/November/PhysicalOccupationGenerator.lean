import SqrtDiffusion.November.OccupationMaterialPotential
import SqrtDiffusion.November.OccupationHessianTrace

open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Exact derivative of the Gaussian posterior potential in appendix_high_probability.
The tilted trace H' and residual r' here use the scaled observation s*z. -/
theorem physical_occupation_generator (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η ε s u : ℝ) (hs : 0<s) (hε : ε≠0) (hprec : s^2=1-ε) (z : E) :
    let m := posteriorMean π₀ u z
    let r := z-m
    let m' := posteriorMean π₀ (u+log s) (s • z)
    let r' := s • z-m'
    let μ := noisierMeanOffset π₀ s u z
    let k := ε⁻¹-1
    let H := operatorTrace (posteriorCovariance π₀ u z)
    let H' := operatorTrace (posteriorCovariance π₀ (u+log s) (s • z))
    occupationGenerator π₀ η ε s (u,z) =
      -(1-η)*posteriorFisherInformation π₀ u z-η*covarianceEnergy π₀ u z-
        (1-η)*(k-1)*H+(ε⁻¹-η*k)*H'-ε⁻¹*⟪r',s • μ⟫_ℝ+η*k*⟪r,μ⟫_ℝ := by
  intro m r m' r' μ k H H'
  let V := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
  let A := posteriorSteinVector π₀ u z
  have dr : ((1:ℝ),reverseDrift π₀ η u z) = ((1:ℝ),m)-η • ((0:ℝ),r) := by
    apply Prod.ext
    · simp
    · change (1+η) • m-η • z=m-η • (z-m);rw [add_smul,one_smul,smul_sub];abel
  have delta : m'-s • m=s • μ := by
    simp only [μ,noisierMeanOffset,smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,m,m']
  have hd := occupation_material_fderiv π₀ h₂ ε s u z
  have hg := occupation_gradient_direction π₀ h₂ ε s u hs hε hprec z r
  have hh := occupation_hessian_trace π₀ h₂ ε s u hs hε hprec z
  change fderiv ℝ V (u,z) (1,m)=2*H-posteriorFisherInformation π₀ u z-ε⁻¹*(⟪r',m'-s • m⟫_ℝ-H'+H) at hd
  change fderiv ℝ V (u,z) (0,r) = -⟪r,A⟫_ℝ-k*⟪r,μ⟫_ℝ at hg
  change fderiv ℝ V (u,z) (1,reverseDrift π₀ η u z)+η*_ = _
  rw [dr,map_sub,map_smul,hd,hg,delta,hh]
  dsimp only [k,H,H',A,r,r',m,m',μ,smul_eq_mul]
  ring

/-- The displayed generator separated into dissipation, the tilted covariance,
and the shifted posterior mean. The unscaled tilted trace is H'/s². -/
theorem physical_occupation_generator_centered (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η ε s u : ℝ) (hs : 0<s) (hε : ε≠0) (hprec : s^2=1-ε) (z : E) :
    let r := z-posteriorMean π₀ u z
    let μ := noisierMeanOffset π₀ s u z
    let k := ε⁻¹-1
    let H := operatorTrace (posteriorCovariance π₀ u z)
    let H' := operatorTrace (posteriorCovariance π₀ (u+log s) (s • z))
    occupationGenerator π₀ η ε s (u,z) = -(1-η)*posteriorFisherInformation π₀ u z-
      η*covarianceEnergy π₀ u z-(1-η)*(k-1)*H-η*k*H'+k*(H'/s^2+‖μ‖^2-(1-η)*⟪r,μ⟫_ℝ) := by
  intro r μ k H H'
  have scale : s • z-posteriorMean π₀ (u+log s) (s • z)=s • (r-μ) := by
    dsimp only [r,μ,noisierMeanOffset];rw [smul_sub,smul_sub,smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul];abel
  have kk : k=ε⁻¹*s^2 := by dsimp [k];rw [hprec];field_simp
  have kt : k / s^2=ε⁻¹ := by rw [kk];field_simp
  rw [physical_occupation_generator π₀ h₂ η ε s u hs hε hprec z]
  change _-ε⁻¹*⟪s • z-posteriorMean π₀ (u+log s) (s • z),s • μ⟫_ℝ+η*k*⟪r,μ⟫_ℝ=_
  rw [scale,real_inner_smul_left,real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq]
  have cx : ε⁻¹*(s*(s*(⟪r,μ⟫_ℝ-‖μ‖^2))) = k*(⟪r,μ⟫_ℝ-‖μ‖^2) := by rw [kk];ring
  rw [cx]
  change -(1-η)*posteriorFisherInformation π₀ u z-η*covarianceEnergy π₀ u z-(1-η)*(k-1)*H+
    (ε⁻¹-η*k)*H'-k*(⟪r,μ⟫_ℝ-‖μ‖^2)+η*k*⟪r,μ⟫_ℝ=_
  linear_combination (norm := ring) -H'*kt

end SqrtDiffusion.November
