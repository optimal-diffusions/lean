import DiffusionLower.Dense.PhysicalChannel
import SqrtDiffusion.Channel.MomentDomination
import SqrtDiffusion.Channel.CovarianceDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spatial derivative of the actual physical Gaussian score

This is independent of either private codebook construction. The covariance
comes from the actual physical posterior after undoing the channel's scaled
signal convention. A compact radius bound pays both terms with no cutoff
dependent on the number of atoms, public background, score tolerance or x.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower

open SqrtDiffusion.Channel
open Dense.PhysicalChannel

variable {d : ℕ}

def physicalCovariance (π : Measure (Euc d)) [IsFiniteMeasure π]
    (t : ℝ) (x : Euc d) : Euc d →L[ℝ] Euc d :=
  posteriorCovariance π (Real.log (Real.sqrt t)⁻¹) ((Real.sqrt t)⁻¹ • x)

theorem channelPosterior_eq_physical (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    SqrtDiffusion.Channel.posterior π (Real.log (Real.sqrt t)⁻¹) ((Real.sqrt t)⁻¹ • x) =
      Dense.PhysicalChannel.posterior π t x := by
  have h : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  simp only [SqrtDiffusion.Channel.posterior, Dense.PhysicalChannel.posterior, Real.exp_log h, scaledPosterior_apply]

theorem hasFDerivAt_physicalMean (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    HasFDerivAt (Dense.PhysicalChannel.posteriorMean π t) (physicalCovariance π t x) x := by
  let a := (Real.sqrt t)⁻¹
  let u := Real.log a
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hfield : (fun z => a⁻¹ • SqrtDiffusion.Channel.posteriorMean π u (a • z)) =
      Dense.PhysicalChannel.posteriorMean π t := by
    ext z : 1
    rw [SqrtDiffusion.Channel.posteriorMean_eq_smul_integral]
    rw [show Real.exp u = a from Real.exp_log ha]
    rw [show SqrtDiffusion.Channel.posterior π u (a • z) =
      Dense.PhysicalChannel.posterior π t z from channelPosterior_eq_physical π ht z]
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rfl
  have hd := ((SqrtDiffusion.Channel.hasFDerivAt_posteriorMean π hπ u (a • x)).comp x
    ((hasFDerivAt_id x).const_smul a)).const_smul a⁻¹
  change HasFDerivAt (fun z => a⁻¹ • SqrtDiffusion.Channel.posteriorMean π u (a • z))
    _ x at hd
  rw [hfield] at hd
  convert hd using 1
  ext v : 1
  simp only [physicalCovariance, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rfl

theorem hasFDerivAt_exactPhysicalScore (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    HasFDerivAt (exactScore π t)
      (t⁻¹ • (physicalCovariance π t x - ContinuousLinearMap.id ℝ (Euc d))) x := by
  have hf : exactScore π t = fun z => t⁻¹ • (Dense.PhysicalChannel.posteriorMean π t z - z) :=
    funext (exactScore_eq π hπ ht)
  rw [hf]
  exact ((hasFDerivAt_physicalMean π hπ ht x).sub (hasFDerivAt_id x)).const_smul t⁻¹

theorem norm_physicalCovariance_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {R t : ℝ} (_hR : 0 ≤ R) (ht : 0 < t) (hπ : ∀ᵐ y ∂π, ‖y‖ ≤ R) (x : Euc d) :
    ‖physicalCovariance π t x‖ ≤ 4*R^2/t := by
  let a := (Real.sqrt t)⁻¹
  let u := Real.log a
  let z := a • x
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hpost : SqrtDiffusion.Channel.posterior π u z = Dense.PhysicalChannel.posterior π t x :=
    channelPosterior_eq_physical π ht x
  have hmean : SqrtDiffusion.Channel.posteriorMean π u z =
      a • Dense.PhysicalChannel.posteriorMean π t x := by
    rw [SqrtDiffusion.Channel.posteriorMean_eq_smul_integral, show Real.exp u = a from Real.exp_log ha, hpost]
    rfl
  have hbound : ∀ᵐ y ∂SqrtDiffusion.Channel.posterior π u z,
      ‖posteriorFluctuation π u z y‖ ≤ 2*a*R := by
    have hb : ∀ᵐ y ∂SqrtDiffusion.Channel.posterior π u z, ‖y‖ ≤ R := by
      rw [hpost]
      exact (Dense.PhysicalChannel.posterior_absolutelyContinuous π t x).ae_le hπ
    filter_upwards [hb] with y hy
    unfold posteriorFluctuation
    rw [hmean, show Real.exp u = a from Real.exp_log ha]
    have hm := norm_posteriorMean_le π t x hπ
    calc
      _ ≤ ‖a • y‖ + ‖a • Dense.PhysicalChannel.posteriorMean π t x‖ := norm_sub_le _ _
      _ ≤ a*R + a*R := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        exact add_le_add (mul_le_mul_of_nonneg_left hy ha.le) (mul_le_mul_of_nonneg_left hm ha.le)
      _ = _ := by ring
  have hi := (memLp_posteriorFluctuation π u z 2).integrable_norm_pow'
  have ha2 : a^2 = t⁻¹ := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt ht.le]
  calc
    _ ≤ operatorTrace (posteriorCovariance π u z) := norm_posteriorCovariance_le_trace π u z
    _ = ∫ y, ‖posteriorFluctuation π u z y‖^2 ∂SqrtDiffusion.Channel.posterior π u z :=
      (integral_posteriorFluctuation_norm_sq π u z).symm
    _ ≤ ∫ _y, (2*a*R)^2 ∂SqrtDiffusion.Channel.posterior π u z :=
      integral_mono_ae hi (integrable_const _) (hbound.mono fun y hy =>
        pow_le_pow_left₀ (norm_nonneg _) hy 2)
    _ = _ := by
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [mul_pow,mul_pow,ha2]
      ring

theorem norm_fderiv_exactPhysicalScore_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (hπ : ∀ᵐ y ∂π, ‖y‖ ≤ R) (x : Euc d) :
    ‖fderiv ℝ (exactScore π t) x‖ ≤ t⁻¹ + 4*R^2/t^2 := by
  have hp : MemLp id 2 π := MemLp.of_bound (by fun_prop) _ hπ
  rw [(hasFDerivAt_exactPhysicalScore π hp ht x).fderiv, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have hid : ‖ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc
    _ ≤ t⁻¹*(‖physicalCovariance π t x‖+‖ContinuousLinearMap.id ℝ (Euc d)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr ht.le)
    _ ≤ t⁻¹*(4*R^2/t+1) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_physicalCovariance_le π hR ht hπ x) hid)
        (inv_nonneg.mpr ht.le)
    _ = _ := by ring

/-- True global spatial modulus of the physical exact score at fixed t. -/
theorem norm_sub_exactPhysicalScore_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (hπ : ∀ᵐ y ∂π, ‖y‖ ≤ R) (x y : Euc d) :
    ‖exactScore π t x - exactScore π t y‖ ≤ (t⁻¹ + 4*R^2/t^2)*‖x-y‖ := by
  have hp : MemLp id 2 π := MemLp.of_bound (by fun_prop) _ hπ
  apply (convex_univ : Convex ℝ (Set.univ : Set (Euc d))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hasFDerivAt_exactPhysicalScore π hp ht z).differentiableAt)
    (fun z _ => norm_fderiv_exactPhysicalScore_le π hR ht hπ z)
    (Set.mem_univ _) (Set.mem_univ _)

end DiffusionLower
