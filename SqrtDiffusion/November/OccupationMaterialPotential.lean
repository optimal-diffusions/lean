import SqrtDiffusion.November.OccupationMaterialTrace
import SqrtDiffusion.November.OccupationGeneratorProduct

open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Log-normalizer derivative along an arbitrary path and a translated time coordinate. -/
theorem occupation_translated_log_derivative (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    {Z : ℝ → E} {u : ℝ} {v : E} (hz : HasDerivAt Z v u) (c : ℝ) :
    let m := posteriorMean π₀ (u+c) (Z u)
    let H := operatorTrace (posteriorCovariance π₀ (u+c) (Z u))
    HasDerivAt (fun t ↦ log (normalizer π₀ (t+c) (Z t))) (⟪Z u-m,m-v⟫_ℝ-H) u := by
  intro m H
  let Y := fun x ↦ Z (x-c)
  have eq : Y (u+c)=Z u := by simp [Y]
  have a : HasDerivAt (fun x : ℝ ↦ x-c) 1 (u+c) := (hasDerivAt_id _).sub_const c
  have d : HasDerivAt Y v (u+c) := by
    have z' : HasDerivAt Z v ((u+c)-c) := by simpa using hz
    simpa only [one_smul,Function.comp_def,Y] using z'.scomp (u+c) a
  have h := hasDerivAt_along_curve_of_partials
    (differentiableAt_log_normalizer_joint π₀ h₂ (u+c) (Y (u+c)))
    (hasDerivAt_log_normalizer_time π₀ h₂ (u+c) (Y (u+c)))
    (hasFDerivAt_log_normalizer π₀ h₂ (u+c) (Y (u+c))) d
  have A := h.comp u ((hasDerivAt_id u).add_const c)
  convert A using 1
  · funext x; simp [Y]
  · rw [eq];simp only [m,H,innerSL_apply_apply,inner_sub_right,inner_sub_left,mul_one]
    ring

/-- The material part of the physical generator. H' is the covariance trace in
the scaled noisier channel, before division by its precision. -/
theorem occupation_material_potential (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (ε s : ℝ) {Z : ℝ → E} {u : ℝ} (hz : HasDerivAt Z (posteriorMean π₀ u (Z u)) u) :
    let z := Z u
    let m := posteriorMean π₀ u z
    let H := operatorTrace (posteriorCovariance π₀ u z)
    let m' := posteriorMean π₀ (u+log s) (s • z)
    let H' := operatorTrace (posteriorCovariance π₀ (u+log s) (s • z))
    HasDerivAt (fun t ↦ occupationPotential π₀ ε s t (Z t))
      (2*H-posteriorFisherInformation π₀ u z-ε⁻¹*(⟪s • z-m',m'-s • m⟫_ℝ-H'+H)) u := by
  intro z m H m' H'
  let A := posteriorSteinVector π₀ u z
  have dH := occupation_material_trace π₀ h₂ hz
  have dm := occupation_material_mean π₀ hz
  have dr := (hz.sub dm).norm_sq
  have dt := occupation_translated_log_derivative π₀ h₂ (hz.const_smul s) (log s)
  have dn := hasDerivAt_log_normalizer_along_mean π₀ h₂ hz
  have p := (dH.add (dr.const_mul (2:ℝ)⁻¹)).sub ((dt.sub dn).const_mul ε⁻¹)
  convert p using 1
  · funext t; simp only [occupationPotential,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  change 2*H-posteriorFisherInformation π₀ u z-ε⁻¹*(⟪s • z-m',m'-s • m⟫_ℝ-H'+H)=
    (2*H+⟪z-m,A⟫_ℝ-posteriorFisherInformation π₀ u z+(2:ℝ)⁻¹*(2*⟪z-m,m-(m+A)⟫_ℝ))-
      ε⁻¹*((⟪s • z-m',m'-s • m⟫_ℝ-H')- -H)
  rw [show m-(m+A)=-A by abel,inner_neg_right];ring

theorem occupation_material_fderiv (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (ε s u : ℝ) (z : E) :
    let V := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
    let m := posteriorMean π₀ u z
    let H := operatorTrace (posteriorCovariance π₀ u z)
    let m' := posteriorMean π₀ (u+log s) (s • z)
    let H' := operatorTrace (posteriorCovariance π₀ (u+log s) (s • z))
    fderiv ℝ V (u,z) (1,m)=2*H-posteriorFisherInformation π₀ u z-ε⁻¹*(⟪s • z-m',m'-s • m⟫_ℝ-H'+H) := by
  intro V m H m' H'
  let Z := fun t : ℝ ↦ z+(t-u) • m
  have at0 : Z u=z := by simp [Z]
  have dz : HasDerivAt Z m u := by simpa [Z] using (((hasDerivAt_id u).sub_const u).smul_const m).const_add z
  have dr := occupation_material_potential π₀ h₂ ε s (show HasDerivAt Z (posteriorMean π₀ u (Z u)) u by rw [at0];exact dz)
  have dV := (occupation_contDiff_potential π₀ h₂ ε s).differentiable (by simp) (u,Z u)
  have dj := dV.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk dz)
  have eq := dj.unique dr
  simpa only [at0,id_eq] using eq

end SqrtDiffusion.November
