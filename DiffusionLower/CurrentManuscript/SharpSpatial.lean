import DiffusionLower.CurrentManuscript.PosteriorMoments
import DiffusionLower.Model.RevisedScoreDerivative
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Sharp bounded-support and reference spatial bounds for the actual scores. -/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.CurrentManuscript
open SqrtDiffusion.Channel

theorem norm_physicalCovariance_le_sharp {d : ℕ} (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {R t : ℝ} (_hR : 0 ≤ R) (ht : 0 < t) (hπ : ∀ᵐ y ∂π, ‖y‖ ≤ R) (x : Euc d) :
    ‖physicalCovariance π t x‖ ≤ R^2/t := by
  let a := (Real.sqrt t)⁻¹
  let u := Real.log a
  let z := a • x
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hLp : MemLp id 2 π := MemLp.of_bound (by fun_prop) R hπ
  have hpost := channelPosterior_eq_physical π ht x
  have hb : ∀ᵐ y ∂posterior π u z, ‖Real.exp u • y‖^2 ≤ (a*R)^2 := by
    have hp : ∀ᵐ y ∂posterior π u z, ‖y‖ ≤ R := by
      rw [hpost]
      exact (Dense.PhysicalChannel.posterior_absolutelyContinuous π t x).ae_le hπ
    filter_upwards [hp] with y hy
    rw [show Real.exp u=a from Real.exp_log ha, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hy ha.le) 2
  calc
    _ ≤ operatorTrace (posteriorCovariance π u z) := norm_posteriorCovariance_le_trace π u z
    _ = (∫ y, ‖Real.exp u • y‖^2 ∂posterior π u z) - ‖posteriorMean π u z‖^2 :=
      trace_posteriorCovariance π hLp u z
    _ ≤ ∫ y, ‖Real.exp u • y‖^2 ∂posterior π u z := sub_le_self _ (sq_nonneg _)
    _ ≤ ∫ _y, (a*R)^2 ∂posterior π u z :=
      integral_mono_ae ((memLp_posterior_nat π u z 2).const_smul (Real.exp u)).integrable_norm_pow'
        (integrable_const _) hb
    _ = R^2/t := by
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_pow]
      dsimp [a]
      rw [inv_pow, Real.sq_sqrt ht.le]
      ring

theorem norm_fderiv_exactPhysicalScore_le_sharp {d : ℕ} (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (hπ : ∀ᵐ y ∂π, ‖y‖ ≤ R) (x : Euc d) :
    ‖fderiv ℝ (exactScore π t) x‖ ≤ t⁻¹+R^2/t^2 := by
  have hp : MemLp id 2 π := MemLp.of_bound (by fun_prop) R hπ
  rw [(hasFDerivAt_exactPhysicalScore π hp ht x).fderiv, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹*(‖physicalCovariance π t x‖+‖ContinuousLinearMap.id ℝ (Euc d)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr ht.le)
    _ ≤ t⁻¹*(R^2/t+1) := mul_le_mul_of_nonneg_left
      (add_le_add (norm_physicalCovariance_le_sharp π hR ht hπ x) ContinuousLinearMap.norm_id_le)
      (inv_nonneg.mpr ht.le)
    _ = _ := by ring

theorem norm_sub_exactPhysicalScore_le_sharp {d : ℕ} (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (hπ : ∀ᵐ y ∂π, ‖y‖ ≤ R) (x y : Euc d) :
    ‖exactScore π t x-exactScore π t y‖ ≤ (t⁻¹+R^2/t^2)*‖x-y‖ := by
  have hp : MemLp id 2 π := MemLp.of_bound (by fun_prop) R hπ
  exact (convex_univ : Convex ℝ (Set.univ : Set (Euc d))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hasFDerivAt_exactPhysicalScore π hp ht z).differentiableAt)
    (fun z _ => norm_fderiv_exactPhysicalScore_le_sharp π hR ht hπ z) (Set.mem_univ _) (Set.mem_univ _)

theorem reference_physicalCovariance_quadratic {d : ℕ} (hd : 1 ≤ d)
    [IsProbabilityMeasure (Cloud.Revised.reference d)] {t : ℝ} (ht : 0 < t) (x v : Euc d) :
    0 ≤ inner ℝ (physicalCovariance (Cloud.Revised.reference d) t x v) v ∧
      inner ℝ (physicalCovariance (Cloud.Revised.reference d) t x v) v ≤ ‖v‖^2 := by
  let ρ := Cloud.Revised.reference d
  let a := (Real.sqrt t)⁻¹
  let u := Real.log a
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hpost : posterior ρ u (a • x) = Cloud.Revised.posterior d t x :=
    (channelPosterior_eq_physical ρ ht x).trans (Cloud.Revised.physicalPosterior_eq_posterior ht x)
  have hm : posteriorMean ρ u (a • x) = a • SquareRoot.Revised.referenceMean d t x := by
    rw [posteriorMean_eq_smul_integral, Real.exp_log ha, channelPosterior_eq_physical ρ ht x]
    rfl
  refine ⟨posteriorCovariance_nonneg ρ u (a • x) v, ?_⟩
  change inner ℝ (posteriorCovariance ρ u (a • x) v) v ≤ _
  rw [posteriorCovariance_inner_eq_integral ρ u (a • x) (Cloud.Revised.memLp_reference hd), hpost]
  simp only [hm, show Real.exp u=a from Real.exp_log ha, ← smul_sub]
  simpa only [normalizedPosteriorFluctuation, pow_two] using
    normalizedPosteriorFluctuation_covariance hd ht x v

theorem reference_score_derivative_semidefinite {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : 0 < t) (x v : Euc d) :
    -t⁻¹*‖v‖^2 ≤ inner ℝ (fderiv ℝ (exactScore (Cloud.Revised.reference d) t) x v) v ∧
      inner ℝ (fderiv ℝ (exactScore (Cloud.Revised.reference d) t) x v) v ≤ 0 := by
  let := Cloud.Revised.isProbabilityMeasure_reference (show 0 < d by omega)
  have hh := reference_physicalCovariance_quadratic hd ht x v
  rw [(hasFDerivAt_exactPhysicalScore _ (Cloud.Revised.memLp_reference hd) ht x).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq]
  constructor
  · nlinarith [inv_pos.mpr ht]
  · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (sub_nonpos.mpr hh.2)

theorem norm_fderiv_referenceScore_le {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht : 0 < t) (x : Euc d) :
    ‖fderiv ℝ (exactScore (Cloud.Revised.reference d) t) x‖ ≤ t⁻¹ := by
  let := Cloud.Revised.isProbabilityMeasure_reference (show 0 < d by omega)
  let T := fderiv ℝ (exactScore (Cloud.Revised.reference d) t) x
  have hs : T.IsSymmetric := by
    intro v w
    dsimp [T]
    rw [(hasFDerivAt_exactPhysicalScore _ (Cloud.Revised.memLp_reference hd) ht x).fderiv]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_sub_right]
    unfold physicalCovariance
    rw [posteriorCovariance_symmetric]
  rw [show fderiv ℝ (exactScore (Cloud.Revised.reference d) t) x = T from rfl,
    T.norm_eq_iSup_rayleighQuotient hs]
  apply ciSup_le
  intro v
  have hh := reference_score_derivative_semidefinite hd ht x v
  by_cases hv : v = 0
  · simp [hv, inv_nonneg.mpr ht.le]
  · rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
    simp only [RCLike.re_to_real, abs_div, abs_of_nonneg (sq_nonneg ‖v‖)]
    apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))).mpr
    rw [abs_of_nonpos hh.2]
    linarith [hh.1]

theorem reference_score_lipschitz {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (x y : Euc d) :
    ‖exactScore (Cloud.Revised.reference d) t x-exactScore (Cloud.Revised.reference d) t y‖ ≤
      t⁻¹*‖x-y‖ := by
  let := Cloud.Revised.isProbabilityMeasure_reference (show 0 < d by omega)
  exact (convex_univ : Convex ℝ (Set.univ : Set (Euc d))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hasFDerivAt_exactPhysicalScore _ (Cloud.Revised.memLp_reference hd) ht z).differentiableAt)
    (fun z _ => norm_fderiv_referenceScore_le hd ht z) (Set.mem_univ _) (Set.mem_univ _)

end DiffusionLower.CurrentManuscript
