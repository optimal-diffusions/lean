import SqrtDiffusion.November.PhysicalOccupationGenerator
import SqrtDiffusion.November.ScaledCovariance

open MeasureTheory Real
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Moments of the original centered signal under the actual noisier posterior. -/
theorem occupation_tilted_signal_moments (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u s : ℝ) (hs : 0<s) (z : E) :
    let ν := posterior π₀ (u+log s) (s • z)
    let U := posteriorFluctuation π₀ u z
    let μ := noisierMeanOffset π₀ s u z
    let H' := operatorTrace (posteriorCovariance π₀ (u+log s) (s • z))
    MemLp U 2 ν ∧ (∫ x, U x ∂ν)=μ ∧ (∫ x, ‖U x‖^2 ∂ν)=H'/s^2+‖μ‖^2 := by
  intro ν U μ H'
  let U' := posteriorFluctuation π₀ (u+log s) (s • z)
  have decomp (x : E) : U x=s⁻¹ • U' x+μ := by
    dsimp only [U,U',μ,posteriorFluctuation,noisierMeanOffset]
    rw [smul_sub,exp_add,exp_log hs,smul_smul]
    rw [show s⁻¹*(exp u*s)=exp u by field_simp]
    abel
  have h : MemLp U' 2 ν := memLp_posteriorFluctuation π₀ _ _ 2
  have m : MemLp U 2 ν := by
    rw [funext decomp]
    exact (h.const_smul s⁻¹).add (memLp_const _)
  have zero : (∫ x, U' x ∂ν)=0 := integral_posteriorFluctuation π₀ _ _
  have sq : (∫ x, ‖U' x‖^2 ∂ν)=H' := integral_posteriorFluctuation_norm_sq π₀ _ _
  refine ⟨m,?_,?_⟩
  · simp_rw [decomp]
    rw [integral_add (f := fun x ↦ s⁻¹ • U' x) (g := fun _ ↦ μ) ((h.const_smul s⁻¹).integrable (by norm_num)) (integrable_const μ),
      integral_smul,zero,smul_zero,zero_add]
    simp
  have row x : ‖U x‖^2=(s⁻¹)^2*‖U' x‖^2+2*s⁻¹*⟪μ,U' x⟫_ℝ+‖μ‖^2 := by
    rw [decomp,norm_add_sq_real,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      real_inner_smul_left,real_inner_comm (U' x) μ]
    ring
  simp_rw [row]
  have i1 := h.integrable_norm_pow'.const_mul ((s⁻¹)^2)
  have i2 := ((h.integrable (by norm_num)).const_inner μ).const_mul (2*s⁻¹)
  rw [integral_add (f := fun x ↦ (s⁻¹)^2*‖U' x‖^2+2*s⁻¹*⟪μ,U' x⟫_ℝ) (g := fun _ ↦ ‖μ‖^2) (i1.add i2) (integrable_const _),integral_add i1 i2,integral_const_mul,integral_const_mul,
    integral_inner (h.integrable (by norm_num)),zero,sq]
  simp [div_eq_inv_mul]

/-- The full-range drift bound in eq. occupation-drift uses the original
centered signal U in both terms of the tilted posterior expectation. -/
theorem physical_scaled_occupation_drift (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η ε s u : ℝ) (hη : 0≤η) (hu : η≤1) (hs : 0<s) (he : 0<ε) (he2 : ε≤1/2) (hp : s^2=1-ε) (z : E) :
    let ν := posterior π₀ (u+log s) (s • z)
    let U := posteriorFluctuation π₀ u z
    let r := z-posteriorMean π₀ u z
    let Θ := fun x ↦ ‖U x‖^2+|⟪r,U x⟫_ℝ|
    occupationGenerator π₀ η ε s (u,z) ≤ -(1-η)^2*posteriorFisherInformation π₀ u z-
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
  let F := sqrt (covarianceEnergy π₀ u z)
  have fs : F^2=covarianceEnergy π₀ u z := sq_sqrt (covarianceEnergy_nonneg π₀ u z)
  let T := H'/s^2
  have tnon : 0≤T := div_nonneg (trace_posteriorCovariance_nonneg π₀ _ _) (sq_nonneg _)
  have ht : (1-ε)*T=H' := by dsimp [T];rw [←hp];field_simp
  have d := physical_occupation_generator_centered π₀ h₂ η ε s u hs he.ne' hp z
  have base := scaled_covariance_generator (η := η) (k := k) (ε := ε) (F := F) (Htilt := T)
    hη hu hk (by linarith) (posteriorFisherInformation_nonneg π₀ u z) (trace_posteriorCovariance_nonneg π₀ u z) tnon bound
    (gen := occupationGenerator π₀ η ε s (u,z)) (by rw [fs,mul_assoc (η*k),ht];exact d)
  rwa [fs] at base

end SqrtDiffusion.November
