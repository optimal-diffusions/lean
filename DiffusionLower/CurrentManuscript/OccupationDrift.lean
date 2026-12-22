import SqrtDiffusion.November.PhysicalScaledOccupationDrift

/-! The manuscript occupation drift retains the full Fisher coefficient. -/
noncomputable section
open MeasureTheory Real
open SqrtDiffusion.Channel SqrtDiffusion.November
open scoped InnerProductSpace
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
theorem occupation_generator_drift_sharp (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η ε s u : ℝ) (hη : 0≤η) (hu : η≤1) (hs : 0<s) (he : 0<ε) (he2 : ε≤1/2) (hp : s^2=1-ε) (z : E) :
    let ν := posterior π₀ (u+log s) (s • z)
    let U := posteriorFluctuation π₀ u z
    let r := z-posteriorMean π₀ u z
    let Θ := fun x ↦ ‖U x‖^2+|⟪r,U x⟫_ℝ|
    occupationGenerator π₀ η ε s (u,z) ≤ -(1-η)*posteriorFisherInformation π₀ u z-
      η*covarianceEnergy π₀ u z+(ε⁻¹-1)*(∫ x, Θ x ∂ν) := by
  intro ν U r Θ
  let H' := operatorTrace (posteriorCovariance π₀ (u+log s) (s • z))
  let μ := noisierMeanOffset π₀ s u z
  obtain ⟨m,em,eq⟩ := occupation_tilted_signal_moments π₀ u s hs z
  have ic : Integrable (fun x ↦ ⟪r,U x⟫_ℝ) ν := (m.integrable (by norm_num)).const_inner r
  have bound : H'/s^2+‖μ‖^2-(1-η)*⟪r,μ⟫_ℝ≤∫ x, Θ x ∂ν := by
    change _≤∫ x, ‖U x‖^2+|⟪r,U x⟫_ℝ| ∂ν
    rw [integral_add m.integrable_norm_pow' ic.abs,eq]
    have ec : (∫ x, ⟪r,U x⟫_ℝ ∂ν)=⟪r,μ⟫_ℝ := by rw [integral_inner (m.integrable (by norm_num)),em]
    have mix := abs_integral_le_integral_abs (μ := ν) (f := fun x ↦ ⟪r,U x⟫_ℝ)
    rw [ec] at mix
    have small : -(1-η)*⟪r,μ⟫_ℝ ≤ |⟪r,μ⟫_ℝ| := calc
      _ ≤ (1-η)*|⟪r,μ⟫_ℝ| := by rw [neg_mul,←mul_neg];exact mul_le_mul_of_nonneg_left (neg_le_abs _) (sub_nonneg.mpr hu)
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    linarith
  let k := ε⁻¹-1
  have hk : 1≤k := by dsimp [k];have h : 2≤ε⁻¹ := (le_inv_comm₀ (by norm_num) he).mpr (by simpa using he2);linarith
  have hDrop : 0≤(1-η)*(k-1)*operatorTrace (posteriorCovariance π₀ u z) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hk))
      (trace_posteriorCovariance_nonneg π₀ u z)
  have hTilt : 0≤η*k*H' :=
    mul_nonneg (mul_nonneg hη (by linarith)) (trace_posteriorCovariance_nonneg π₀ _ _)
  have hBound := mul_le_mul_of_nonneg_left bound (show 0≤k by linarith)
  have hGenerator := physical_occupation_generator_centered π₀ h₂ η ε s u hs he.ne' hp z
  dsimp only at hGenerator
  change occupationGenerator π₀ η ε s (u,z)≤-(1-η)*posteriorFisherInformation π₀ u z-
    η*covarianceEnergy π₀ u z+k*(∫x,Θ x ∂ν)
  change occupationGenerator π₀ η ε s (u,z)=-(1-η)*posteriorFisherInformation π₀ u z-
    η*covarianceEnergy π₀ u z-(1-η)*(k-1)*operatorTrace (posteriorCovariance π₀ u z)-
    η*k*H'+k*(H'/s^2+‖μ‖^2-(1-η)*⟪r,μ⟫_ℝ) at hGenerator
  linarith

end DiffusionLower.CurrentManuscript
