import SqrtDiffusion.November.PrefixPotentialLocalization

open MeasureTheory Real Set
open scoped ContDiff
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "X" => ℝ × E

/-- Uniform first derivative estimate for the two simultaneous cutoffs. The
value cutoff has a uniformly bounded derivative and the geometric cutoff costs
only a constant times 1/(n+1), even when the uncut value is unbounded. -/
theorem dynkinCut_direction_bound :
    ∃ K : ℝ, 0≤K ∧ ∀ (φ : X → ℝ), ContDiff ℝ 2 φ → ∀ n p v,
      ‖fderiv ℝ (dynkinCut φ n) p v‖ ≤ K*(dynkinCutScale n*‖v‖+‖fderiv ℝ φ p v‖) := by
  let B := unitDynkinBump X
  let S := fun t : ℝ ↦ unitDynkinBump ℝ t*t
  have cs : ContDiff ℝ 2 S := (unitDynkinBump ℝ).contDiff.mul contDiff_id
  have ss : HasCompactSupport S := (unitDynkinBump ℝ).hasCompactSupport.mul_right
  obtain ⟨C,hC⟩ := cs.continuous.bounded_above_of_compact_support ss
  obtain ⟨D,hD⟩ := (cs.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (ss.fderiv ℝ)
  obtain ⟨A,hA⟩ := ((B.contDiff : ContDiff ℝ 2 _).continuous_fderiv (by norm_num)).bounded_above_of_compact_support (B.hasCompactSupport.fderiv ℝ)
  let K := max (A*C) D
  have d0 : 0≤D := (norm_nonneg _).trans (hD 0)
  have a0 : 0≤A := (norm_nonneg _).trans (hA 0)
  have c0 : 0≤C := (norm_nonneg _).trans (hC 0)
  refine ⟨K,d0.trans (le_max_right _ _),?_⟩
  intro φ hf n p v
  let c := dynkinCutScale n
  have pos : 0<c := by dsimp [c,dynkinCutScale]; positivity
  let L := c^2 • ContinuousLinearMap.id ℝ X
  let f := fun x : X ↦ B (L x)
  let g := fun x : X ↦ c⁻¹*S (c*φ x)
  have eq : dynkinCut φ n = fun x ↦ f x*g x := by
    funext x
    dsimp only [dynkinCut,f,g,S,L,B,smul_apply,ContinuousLinearMap.id_apply]
    change unitDynkinBump X (c^2 • x)*(unitDynkinBump ℝ (c*φ x)*φ x) = unitDynkinBump X (c^2 • x)*(c⁻¹*(unitDynkinBump ℝ (c*φ x)*(c*φ x)))
    field_simp
  have df := ((B.contDiff.differentiable (n := 2) (by norm_num) (L p)).hasFDerivAt.comp p L.hasFDerivAt)
  have h := ((cs.differentiable (by norm_num) (c*φ p)).hasFDerivAt.comp p
    (((hf.differentiable (by norm_num) p).hasFDerivAt).const_mul c)).const_mul c⁻¹
  have ef : fderiv ℝ f p v = c^2*(fderiv ℝ B (L p) v) := by
    rw [show fderiv ℝ f p = _ from df.fderiv]
    simp [L]
  have eg : fderiv ℝ g p v = fderiv ℝ S (c*φ p) (fderiv ℝ φ p v) := by
    rw [show fderiv ℝ g p = _ from h.fderiv]
    change c⁻¹*((fderiv ℝ S (c*φ p)) (c • (fderiv ℝ φ p v))) = _
    rw [map_smul,smul_eq_mul]
    field_simp
  have boundf : ‖f p‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (B.nonneg)]; exact B.le_one
  have boundg : ‖g p‖ ≤ c⁻¹*C := by
    rw [show g p = _ from rfl,norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
    exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr pos.le)
  have ub : ‖fderiv ℝ f p v‖ ≤ c^2*(A*‖v‖) := by
    rw [ef,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ B (L p)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _))) (sq_nonneg _)
  have us : ‖fderiv ℝ g p v‖ ≤ D*‖fderiv ℝ φ p v‖ := by
    rw [eg]
    exact ((fderiv ℝ S (c*φ p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
  rw [eq,fderiv_fun_mul (show DifferentiableAt ℝ f p from df.differentiableAt)
    (show DifferentiableAt ℝ g p from h.differentiableAt)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  calc
    _ ≤ ‖f p‖*‖fderiv ℝ g p v‖+‖g p‖*‖fderiv ℝ f p v‖ := by simpa only [norm_mul] using norm_add_le (f p*fderiv ℝ g p v) (g p*fderiv ℝ f p v)
    _ ≤ 1*(D*‖fderiv ℝ φ p v‖)+(c⁻¹*C)*(c^2*(A*‖v‖)) := add_le_add
      (mul_le_mul boundf us (norm_nonneg _) zero_le_one) (mul_le_mul boundg ub (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr pos.le) c0))
    _ = D*‖fderiv ℝ φ p v‖+(A*C)*(c*‖v‖) := by field_simp
    _ ≤ K*(dynkinCutScale n*‖v‖+‖fderiv ℝ φ p v‖) := by
      rw [mul_add,add_comm]; gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _

end SqrtDiffusion.November.SamePathPrefix
