import SqrtDiffusion.November.PhysicalSteinCovector

open MeasureTheory Real
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Trace derivative in the direction v, after combining the centered third moment with A. -/
theorem occupation_trace_direction (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) (u : ℝ) (z v : E) :
    let C := posteriorCovariance π₀ u
    let r := z-posteriorMean π₀ u z
    fderiv ℝ (fun y ↦ operatorTrace (C y)) z v =
      ⟪C z v,r⟫_ℝ-⟪v,posteriorSteinVector π₀ u z⟫_ℝ := by
  intro C r
  let ν := posterior π₀ u z
  let U := posteriorFluctuation π₀ u z
  let h := operatorTrace (C z)
  let F := fun x ↦ ⟪v,U x⟫_ℝ
  let G := fun x ↦ ⟪r,U x⟫_ℝ
  let T := fun x ↦ F x*‖U x‖^2
  have mF : MemLp F 2 ν := (memLp_posteriorFluctuation π₀ u z 2).const_inner v
  have mG : MemLp G 2 ν := (memLp_posteriorFluctuation π₀ u z 2).const_inner r
  have iFG : Integrable (fun x ↦ F x*G x) ν := ((mF.mul mG : MemLp _ 1 ν)).integrable le_rfl
  have iT : Integrable T ν := by
    apply ((memLp_posteriorFluctuation π₀ u z 3).integrable_norm_pow'.const_mul ‖v‖).mono'
      (mF.aestronglyMeasurable.mul ((memLp_posteriorFluctuation π₀ u z 3).aestronglyMeasurable.norm.pow 2)) ?_
    filter_upwards with x
    change ‖F x*‖U x‖^2‖ ≤ ‖v‖*‖U x‖^3
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℝ) v (U x)) (sq_nonneg _)).trans_eq (by ring)
  have dz := operatorTrace.hasFDerivAt.comp z (hasFDerivAt_posteriorCovariance_centered π₀ h₂ u z)
  have tr : fderiv ℝ (fun y ↦ operatorTrace (C y)) z v = ∫ x, T x ∂ν := by
    rw [show fderiv ℝ (fun y ↦ operatorTrace (C y)) z = _ from dz.fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.integral_apply (integrable_posterior_third_rank π₀ u z)]
    change operatorTrace (∫ x, ⟪U x,v⟫_ℝ • rankBilinear (U x) (U x) ∂ν) = _
    rw [←operatorTrace.integral_comp_comm (integrable_fluctuation_inner_smul_rank π₀ u z v)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_smul,rankBilinear_apply,operatorTrace_smulRight,innerSL_apply_apply,
      real_inner_self_eq_norm_sq,smul_eq_mul,T,F,real_inner_comm (U x) v]
    rfl
  have cov : (∫ x, F x*G x ∂ν) = ⟪C z v,r⟫_ℝ := (posteriorCovariance_inner_eq_integral π₀ u z h₂ v r).symm
  have zero : (∫ x, F x ∂ν) = 0 := by simpa only [F,U,ν,real_inner_comm v] using integral_fluctuation_inner π₀ u z v
  have eq x : F x*posteriorTimeScore π₀ u z x = F x*G x-T x+F x*h := by
    change F x*(G x-(‖U x‖^2-h)) = _
    dsimp [T]; ring
  rw [tr,←posteriorSteinCoordinate_eq_inner]
  change _ = _ - ∫ x, F x*posteriorTimeScore π₀ u z x ∂ν
  simp_rw [eq]
  rw [integral_add (f := fun x ↦ F x*G x-T x) (g := fun x ↦ F x*h) (iFG.sub iT)
    ((mF.integrable (by norm_num)).mul_const h),integral_sub iFG iT,integral_mul_const,zero,cov]
  ring

/-- The noisier posterior is the ordinary unit-noise posterior observed at (u+log s,s z).
Its residual fluctuation mean is measured relative to the original posterior mean. -/
def noisierMeanOffset (π₀ : Measure E) [IsFiniteMeasure π₀] (s u : ℝ) (z : E) : E :=
  s⁻¹ • posteriorMean π₀ (u+log s) (s • z) - posteriorMean π₀ u z

/-- The normalizer-ratio formula for the occupation potential, with s²=1-ε. -/
def occupationPotential (π₀ : Measure E) [IsFiniteMeasure π₀] (ε s u : ℝ) (z : E) : ℝ :=
  operatorTrace (posteriorCovariance π₀ u z) + (2:ℝ)⁻¹ * ‖z-posteriorMean π₀ u z‖^2 -
    ε⁻¹ * (log (normalizer π₀ (u+log s) (s • z))-log (normalizer π₀ u z))

theorem occupationPotential_hasFDerivAt (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) (ε s u : ℝ) (hs : 0 < s) (hε : ε ≠ 0) (hprec : s^2=1-ε) (z : E) :
    HasFDerivAt (occupationPotential π₀ ε s u)
      (innerSL ℝ (-posteriorSteinVector π₀ u z - (ε⁻¹-1) • noisierMeanOffset π₀ s u z)) z := by
  let C := posteriorCovariance π₀ u
  let m := posteriorMean π₀ u
  let r := z-m z
  let N := normalizer π₀
  let L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  have dH := operatorTrace.hasFDerivAt.comp z (hasFDerivAt_posteriorCovariance_centered π₀ h₂ u z)
  have hH : HasFDerivAt (fun y ↦ operatorTrace (C y)) (fderiv ℝ (fun y ↦ operatorTrace (C y)) z) z :=
    dH.differentiableAt.hasFDerivAt
  have dm := hasFDerivAt_posteriorMean π₀ h₂ u z
  have dr := ((hasFDerivAt_id z).sub dm).norm_sq.const_mul (2:ℝ)⁻¹
  have dn := (hasFDerivAt_log_normalizer π₀ h₂ (u+log s) (L z)).comp z L.hasFDerivAt
  have d := (hH.add dr).sub ((dn.sub (hasFDerivAt_log_normalizer π₀ h₂ u z)).const_mul ε⁻¹)
  convert d using 1
  · rfl
  · ext v
    dsimp only [C,Pi.sub_apply,id_eq]
    simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,smul_apply,innerSL_apply_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul,nsmul_eq_mul, L, occupation_trace_direction π₀ h₂,
      inner_sub_left,inner_neg_left,real_inner_smul_left,real_inner_smul_right,noisierMeanOffset,
      inner_sub_right]
    rw [real_inner_comm (posteriorSteinVector π₀ u z) v, real_inner_comm (posteriorCovariance π₀ u z v) z,
      real_inner_comm (posteriorCovariance π₀ u z v) (posteriorMean π₀ u z)]
    rw [show ε = 1-s^2 by linarith] at hε ⊢
    field_simp [hs.ne',hε]
    ring

end SqrtDiffusion.November
