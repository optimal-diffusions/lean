import SqrtDiffusion.November.FrozenOccupationClockDirection
import SqrtDiffusion.November.FrozenOccupationGamma
open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal NNReal InnerProductSpace Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem zero_all_times (π₀ : Measure E) [IsProbabilityMeasure π₀] {u : ℝ} {z : E}
    (hz : covarianceEnergy π₀ u z=0) (t : ℝ) (y : E) : posteriorCovariance π₀ t y=0 := by
  have zero := occupation_covariance_degeneracy π₀ u z hz z
  have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (memLp_posteriorFluctuation π₀ u z 2).integrable_norm_pow').mp
    (by simpa [zero] using integral_posteriorFluctuation_norm_sq π₀ u z)
  let m := (exp t / exp u) • posteriorMean π₀ u z
  have hx : ∀ᵐ x ∂posterior π₀ t y, exp t • x=m := by
    apply (posterior_absolutelyContinuous π₀ t y).ae_le
    apply (absolutelyContinuous_posterior π₀ u z).ae_le
    filter_upwards [h0] with x h
    have he : exp u • x=posteriorMean π₀ u z := by simpa [posteriorFluctuation,sub_eq_zero] using h
    dsimp only [m]
    rw [←he,smul_smul,div_mul_cancel₀ _ (exp_ne_zero _)]
  have hy : posteriorMean π₀ t y=m := by
    rw [posteriorMean_eq_integral]
    simpa using integral_congr_ae hx
  have ht : operatorTrace (posteriorCovariance π₀ t y)=0 := by
    rw [←integral_posteriorFluctuation_norm_sq]
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with x h
    simp [posteriorFluctuation,hy,h]
  exact norm_eq_zero.mp (le_antisymm ((norm_posteriorCovariance_le_trace π₀ t y).trans_eq ht) (norm_nonneg _))

/-- Riesz vector of the physical Frobenius-speed derivative. -/
def physicalSpeedGradient (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z : E) : E :=
  let e := EuclideanSpace.basisFun ι ℝ
  ∑ i,occupationSpeedDirection π₀ u z (e i) • e i

theorem physical_speed_gradient_pair (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z v : E) :
    ⟪physicalSpeedGradient π₀ u z,v⟫_ℝ=occupationSpeedDirection π₀ u z v := by
  let e := EuclideanSpace.basisFun ι ℝ
  let d := fderiv ℝ (posteriorCovariance π₀ u) z
  let C := posteriorCovariance π₀ u z
  let L : E →L[ℝ] ℝ := (sqrt (covarianceEnergy π₀ u z))⁻¹ •
    ∑ i, (innerSL ℝ (C (e i))).comp ((ContinuousLinearMap.apply ℝ E (e i)).comp d)
  have eval (q : E) : L q=occupationSpeedDirection π₀ u z q := by
    simp [L,occupationSpeedDirection,C,e,d,div_eq_inv_mul]
  change ⟪∑ i,occupationSpeedDirection π₀ u z (e i) • e i,v⟫_ℝ=_
  rw [sum_inner,←eval,←e.sum_repr v]
  conv_rhs => rw [map_sum]
  simp only [map_smul,smul_eq_mul,real_inner_smul_left]
  rw [e.sum_repr]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval,e.repr_apply_apply]
  ring

theorem continuous_physicalSpeedGradient (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀) :
    Continuous (fun p : ℝ × E ↦ physicalSpeedGradient π₀ p.1 p.2) := by
  by_cases h : ∃ (u : ℝ) (z : E),covarianceEnergy π₀ u z=0
  · obtain ⟨u,z,h⟩ := h
    have eq (p : ℝ × E) : physicalSpeedGradient π₀ p.1 p.2=0 := by
      simp [physicalSpeedGradient,occupationSpeedDirection,zero_all_times π₀ h]
    simp_rw [eq]
    exact continuous_const
  push Not at h
  let C := fun p : ℝ × E ↦ posteriorCovariance π₀ p.1 p.2
  have hc := occupation_contDiff_covariance π₀ h₂
  have eq (p : ℝ × E) : fderiv ℝ (posteriorCovariance π₀ p.1) p.2=
      (fderiv ℝ C p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    exact (((hc.differentiable (by simp)) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  have cd : Continuous (fun p : ℝ × E ↦ fderiv ℝ (posteriorCovariance π₀ p.1) p.2) := by
    simp_rw [eq]
    exact (hc.continuous_fderiv (by simp)).clm_comp continuous_const
  let e := EuclideanSpace.basisFun ι ℝ
  apply continuous_finsetSum
  intro i _
  refine Continuous.smul (f := fun p : ℝ × E ↦ occupationSpeedDirection π₀ p.1 p.2 (e i)) ?_ (continuous_const (y := e i))
  apply Continuous.div _ (occupation_continuous_F π₀ h₂) (fun p ↦
    ne_of_gt (sqrt_pos.mpr (lt_of_le_of_ne (covarianceEnergy_nonneg π₀ _ _) (Ne.symm (h _ _)))))
  apply continuous_finsetSum
  intro j _
  exact ((continuous_posteriorCovariance_joint π₀ h₂).clm_apply continuous_const).inner
    ((cd.clm_apply continuous_const).clm_apply continuous_const)

/-- The physical speed is jointly smooth, including priors supported at one point. -/
theorem contDiff_physical_speed (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀) :
    ContDiff ℝ 1 (fun p : ℝ × E ↦ sqrt (covarianceEnergy π₀ p.1 p.2)) := by
  by_cases h : ∃ (u : ℝ) (z : E),covarianceEnergy π₀ u z=0
  · obtain ⟨u,z,h⟩ := h
    simp only [covarianceEnergy_eq_sum_norm_sq,zero_all_times π₀ h,zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,Real.sqrt_zero]
    exact contDiff_const
  push Not at h
  apply ContDiff.sqrt _ (fun p ↦ h _ _)
  simp_rw [covarianceEnergy_eq_sum_norm_sq]
  apply ContDiff.sum
  intro i _
  have cv : ContDiff ℝ 1 (fun p : ℝ × E ↦ posteriorCovariance π₀ p.1 p.2) :=
    (occupation_contDiff_covariance π₀ h₂).of_le (by simp)
  exact (cv.clm_apply (contDiff_const (c := (EuclideanSpace.basisFun ι ℝ) i))).norm_sq ℝ

end SqrtDiffusion.November
