import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.LinearAlgebra.Trace

/-! Orthogonal one-query Gaussian update for the adaptive exact-score
preprocessing proof. It is an equality of actual laws, not a conditional
formula on a zero-probability affine subspace. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

namespace DiffusionLower.Revision20261203

noncomputable section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

theorem orthogonal_gaussian_measurement_split (v : V) (hv : ‖v‖=1)
    (L : V →L[ℝ] V) (hLv : L v=0) :
    (stdGaussian V).map (fun z : V => (⟪v,z⟫,L z)) =
      (gaussianReal 0 1).prod ((stdGaussian V).map L) := by
  let μ := stdGaussian V
  let a : StrongDual ℝ V := toDual ℝ V v
  let x := fun z : V => a z
  let y := fun z : V => L z
  have h0 : HasGaussianLaw id μ := IsGaussian.hasGaussianLaw_id
  have hG : HasGaussianLaw (fun z => (x z,y z)) μ := h0.map_fun (a.prod L)
  have hInd : IndepFun x y μ := hG.indepFun_of_covariance_strongDual (by
    intro φ ψ
    let v' := (toDual ℝ V).symm (φ.comp a)
    let w := (toDual ℝ V).symm (ψ.comp L)
    have hV : v' = (φ 1) • v := by
      apply (toDual ℝ V).injective
      ext u
      simp only [v',LinearIsometryEquiv.apply_symm_apply,ContinuousLinearMap.comp_apply,
        a,map_smul,toDual_apply_apply]
      have hφ : φ ⟪v,u⟫ = (φ 1)*⟪v,u⟫ := by
        calc
          φ ⟪v,u⟫ = φ (⟪v,u⟫ • (1:ℝ)) := by simp
          _ = _ := by rw [map_smul,smul_eq_mul,mul_comm]
      exact hφ
    have hLeft : φ ∘ x = fun z : V => ⟪v',z⟫ := by
      ext z
      rw [toDual_symm_apply]
      rfl
    have hRight : ψ ∘ y = fun z : V => ⟪w,z⟫ := by
      ext z
      rw [toDual_symm_apply]
      rfl
    rw [hLeft,hRight,← covarianceBilin_apply_eq_cov h0.memLp_two,
      covarianceBilin_stdGaussian,innerSL_apply_apply,hV,real_inner_smul_left]
    have hzero : ⟪v,w⟫=0 := by rw [real_inner_comm,toDual_symm_apply,ContinuousLinearMap.comp_apply,hLv,map_zero]
    rw [hzero,mul_zero])
  have hA := (h0.map_fun a).map_eq_gaussianReal
  have hNorm : ‖a‖=1 := by simpa only [a,(toDual ℝ V).norm_map] using hv
  change μ.map x = gaussianReal (∫ z, a z ∂stdGaussian V) (Var[a; stdGaussian V]).toNNReal at hA
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian,hNorm,one_pow,Real.toNNReal_one] at hA
  have h := hInd.map_prod_eq_prod_map_map hG.fst.aemeasurable hG.snd.aemeasurable
  rw [hA] at h
  exact h

/-- After one standardized query along a unit vector in the residual range,
the exact new residual linear map removes precisely that direction. -/
def gaussianRemoveDirection (P : V →L[ℝ] V) (v : V) : V →L[ℝ] V :=
  P-(innerSL ℝ v).smulRight v

theorem gaussianRemoveDirection_zero (P : V →L[ℝ] V) (v : V) (hv : ‖v‖=1)
    (hPv : P v=v) : gaussianRemoveDirection P v v=0 := by
  simp [gaussianRemoveDirection,hPv,hv]

theorem gaussian_residual_update (P : V →L[ℝ] V) (v μ : V) (hv : ‖v‖=1)
    (hPv : P v=v) :
    (stdGaussian V).map (fun z : V => (⟪v,z⟫, μ+P z)) =
      ((gaussianReal 0 1).prod ((stdGaussian V).map (gaussianRemoveDirection P v))).map
        (fun p : ℝ × V => (p.1,μ+p.1 • v+p.2)) := by
  let L := gaussianRemoveDirection P v
  have h := orthogonal_gaussian_measurement_split v hv L (gaussianRemoveDirection_zero P v hv hPv)
  rw [← h,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  change (⟪v,z⟫, μ+P z) = (⟪v,z⟫, μ+⟪v,z⟫ • v+L z)
  simp only [L,gaussianRemoveDirection,sub_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
  congr 1
  abel

/-- First-order sufficient statistics of the conditional Gaussian law.
The projection and the mean may have been chosen by the whole earlier
transcript. Here one fixes those data and evaluates the exact next kernel. -/
structure GaussianResidualProjection (P : V →L[ℝ] V) : Prop where
  idem : ∀ x, P (P x)=P x
  symmetric : ∀ x y, ⟪P x,y⟫=⟪x,P y⟫

theorem gaussian_residual_zero_row (P : V →L[ℝ] V) (hP : GaussianResidualProjection P)
    (a μ : V) (ha : P a=0) (z : V) : ⟪a,μ+P z⟫=⟪a,μ⟫ := by
  rw [inner_add_right,← hP.symmetric,ha]
  simp

theorem gaussian_new_projection (P : V →L[ℝ] V) (hP : GaussianResidualProjection P)
    (v : V) (hv : ‖v‖=1) (hPv : P v=v) : GaussianResidualProjection (gaussianRemoveDirection P v) := by
  let L := gaussianRemoveDirection P v
  have hL x : L x=P x-⟪v,x⟫ • v := rfl
  have hOne : ⟪v,v⟫=1 := by simp [hv]
  have hV x : ⟪v,P x⟫=⟪v,x⟫ := by rw [← hP.symmetric,hPv]
  constructor
  · intro x
    change L (L x)=L x
    rw [hL (L x),hL x,map_sub,hP.idem,map_smul,hPv,inner_sub_right,real_inner_smul_right,hV,hOne,mul_one,
      sub_self,zero_smul,sub_zero]
  · intro x y
    change ⟪L x,y⟫=⟪x,L y⟫
    rw [hL x,hL y,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hP.symmetric,real_inner_comm v x]
    ring

theorem gaussian_new_projection_trace (P : V →L[ℝ] V) (v : V) (hv : ‖v‖=1) :
    LinearMap.trace ℝ V (gaussianRemoveDirection P v).toLinearMap =
      LinearMap.trace ℝ V P.toLinearMap-1 := by
  change LinearMap.trace ℝ V
    (P.toLinearMap-((innerSL ℝ v).toLinearMap.smulRight v)) = _
  rw [map_sub,LinearMap.trace_smulRight]
  change LinearMap.trace ℝ V P.toLinearMap-⟪v,v⟫ = _
  simp [hv]

/-- For a nonzero projected row, the standard normal observation has known
location and scale, and the new conditional state is exactly rank one less. -/
theorem gaussian_residual_linear_probe (P : V →L[ℝ] V) (hP : GaussianResidualProjection P)
    (a μ : V) (ha : P a ≠ 0) :
    let v := ‖P a‖⁻¹ • P a
    let L := gaussianRemoveDirection P v
    (stdGaussian V).map (fun z : V => (⟪a,μ+P z⟫, μ+P z)) =
      ((gaussianReal 0 1).prod ((stdGaussian V).map L)).map
        (fun p : ℝ × V => (⟪a,μ⟫+‖P a‖*p.1,μ+p.1 • v+p.2)) ∧
      GaussianResidualProjection L ∧
      LinearMap.trace ℝ V L.toLinearMap = LinearMap.trace ℝ V P.toLinearMap-1 := by
  intro v L
  have hn : 0 < ‖P a‖ := norm_pos_iff.mpr ha
  have hv : ‖v‖=1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hPv : P v=v := by unfold v; rw [map_smul,hP.idem]
  refine ⟨?_,gaussian_new_projection P hP v hv hPv,gaussian_new_projection_trace P v hv⟩
  let g := fun p : ℝ × V => (⟪a,μ⟫+‖P a‖*p.1,p.2)
  have hg : Measurable g := by fun_prop
  have h := congrArg (fun ν : Measure (ℝ × V) => ν.map g) (gaussian_residual_update P v μ hv hPv)
  rw [Measure.map_map hg (by fun_prop),Measure.map_map hg (by fun_prop)] at h
  have hId z : ⟪a,μ+P z⟫=⟪a,μ⟫+‖P a‖*⟪v,z⟫ := by
    unfold v
    rw [inner_add_right,← hP.symmetric,real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
  simp only [g] at h
  simp_rw [hId]
  exact h

theorem gaussian_residual_projection_rank_drop (P : V →L[ℝ] V) (hP : GaussianResidualProjection P)
    (v : V) (hv : ‖v‖=1) (hPv : P v=v) :
    Module.finrank ℝ (LinearMap.range (gaussianRemoveDirection P v).toLinearMap)+1 =
      Module.finrank ℝ (LinearMap.range P.toLinearMap) := by
  let L := gaussianRemoveDirection P v
  have hPr (R : V →L[ℝ] V) (hR : GaussianResidualProjection R) :
      LinearMap.IsProj (LinearMap.range R.toLinearMap) R.toLinearMap := by
    apply (LinearMap.isProj_range_iff_isIdempotentElem _).2
    change R.toLinearMap * R.toLinearMap = R.toLinearMap
    apply LinearMap.ext
    exact hR.idem
  have hI := gaussian_new_projection_trace P v hv
  rw [(hPr P hP).trace,(hPr L (gaussian_new_projection P hP v hv hPv)).trace] at hI
  exact_mod_cast (show (Module.finrank ℝ (LinearMap.range L.toLinearMap):ℝ)+1 =
    Module.finrank ℝ (LinearMap.range P.toLinearMap) by linarith)

/-- The conditional integral one-step used in the adaptive induction. It
holds for all nonnegative measurable continuation payoffs; hence an
arbitrary transcript-dependent choice of the next row can follow it. -/
theorem gaussian_residual_probe_lintegral (P : V →L[ℝ] V) (hP : GaussianResidualProjection P)
    (a μ : V) (ha : P a ≠ 0) (F : ℝ × V → ℝ≥0∞) (hF : Measurable F) :
    let v := ‖P a‖⁻¹ • P a
    let L := gaussianRemoveDirection P v
    (∫⁻ z, F (⟪a,μ+P z⟫,μ+P z) ∂stdGaussian V) =
      ∫⁻ u, ∫⁻ z, F (⟪a,μ⟫+‖P a‖*u,μ+u • v+L z) ∂stdGaussian V ∂gaussianReal 0 1 := by
  intro v L
  let A : V → ℝ × V := fun z => (⟪a,μ+P z⟫,μ+P z)
  let B : ℝ × V → ℝ × V := fun p => (⟪a,μ⟫+‖P a‖*p.1,μ+p.1 • v+p.2)
  have hA : Measurable A := by unfold A; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have hBob : Measurable (F ∘ B) := hF.comp hB
  have hL : Measurable L := L.continuous.measurable
  change (∫⁻ z, F (A z) ∂stdGaussian V) = _
  rw [← lintegral_map hF hA,(gaussian_residual_linear_probe P hP a μ ha).1,
    lintegral_map hF hB]
  change (∫⁻ z, (F ∘ B) z ∂(gaussianReal 0 1).prod ((stdGaussian V).map L)) = _
  rw [lintegral_prod _ hBob.aemeasurable]
  refine lintegral_congr (fun x => ?_)
  have hSec : Measurable (fun y : V => (F ∘ B) (x,y)) := hBob.comp measurable_prodMk_left
  rw [lintegral_map hSec hL]
  rfl

end
end DiffusionLower.Revision20261203
