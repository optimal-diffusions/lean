import SqrtDiffusion.November.OccupationHessianTrace

open MeasureTheory Real Set
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A zero of the physical clock speed at one observation forces zero
covariance at every observation of the same Gaussian channel. -/
theorem occupation_covariance_degeneracy (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u : ℝ) (z : E) (hz : covarianceEnergy π₀ u z=0) (y : E) :
    posteriorCovariance π₀ u y=0 := by
  let e := EuclideanSpace.basisFun ι ℝ
  have hs := (covarianceEnergy_eq_sum_norm_sq π₀ u z).symm.trans hz
  have he (i : ι) : posteriorCovariance π₀ u z (e i)=0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hs i (Finset.mem_univ _)
    simpa [e] using hi
  have ht : operatorTrace (posteriorCovariance π₀ u z)=0 := by
    change LinearMap.trace ℝ E (posteriorCovariance π₀ u z).toLinearMap=0
    rw [LinearMap.trace_eq_sum_inner _ e]
    simp [he]
  have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (memLp_posteriorFluctuation π₀ u z 2).integrable_norm_pow').mp
    ((integral_posteriorFluctuation_norm_sq π₀ u z).trans ht)
  have hx : ∀ᵐ x ∂posterior π₀ u y, exp u • x=posteriorMean π₀ u z := by
    apply (posterior_absolutelyContinuous π₀ u y).ae_le
    apply (absolutelyContinuous_posterior π₀ u z).ae_le
    filter_upwards [h0] with x hx
    simpa [posteriorFluctuation,sub_eq_zero] using hx
  have hy : posteriorMean π₀ u y=posteriorMean π₀ u z := by
    rw [posteriorMean_eq_integral]
    simpa using integral_congr_ae hx
  have hy0 : operatorTrace (posteriorCovariance π₀ u y)=0 := by
    rw [←integral_posteriorFluctuation_norm_sq]
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with x h
    simp [posteriorFluctuation,hy,h]
  apply norm_eq_zero.mp
  exact le_antisymm ((norm_posteriorCovariance_le_trace π₀ u y).trans_eq hy0) (norm_nonneg _)

/-- Directional derivative of the Hilbert–Schmidt norm of the physical covariance.
Real division assigns zero at the degenerate channel, consistent with the derivative. -/
def occupationSpeedDirection (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z v : E) : ℝ :=
  let e := EuclideanSpace.basisFun ι ℝ
  (∑ i, ⟪posteriorCovariance π₀ u z (e i),fderiv ℝ (posteriorCovariance π₀ u) z v (e i)⟫_ℝ) /
    sqrt (covarianceEnergy π₀ u z)

theorem occupation_speed_curve_derivative (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) (u : ℝ) (Y : ℝ → E) (v : E) (t : ℝ) (hY : HasDerivAt Y v t) :
    HasDerivAt (fun k ↦ sqrt (covarianceEnergy π₀ u (Y k))) (occupationSpeedDirection π₀ u (Y t) v) t := by
  by_cases h : covarianceEnergy π₀ u (Y t)=0
  · have hx (k : ℝ) : covarianceEnergy π₀ u (Y k)=0 := by
      simp [covarianceEnergy_eq_sum_norm_sq,occupation_covariance_degeneracy π₀ u (Y t) h (Y k)]
    simpa [hx,occupationSpeedDirection] using (hasDerivAt_const t (0:ℝ))
  let e := EuclideanSpace.basisFun ι ℝ
  let C := posteriorCovariance π₀ u
  have d := (hasFDerivAt_posteriorCovariance_centered π₀ h₂ u (Y t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hY
  have dc (i : ι) := (d.clm_apply (hasDerivAt_const t (e i))).norm_sq
  have d2 : HasDerivAt (fun k ↦ covarianceEnergy π₀ u (Y k))
      (2*∑ i, ⟪C (Y t) (e i),fderiv ℝ C (Y t) v (e i)⟫_ℝ) t := by
    simp_rw [covarianceEnergy_eq_sum_norm_sq]
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [Function.comp_apply,Pi.zero_apply,map_zero,add_zero,zero_add,C,e] using dc i
  have out := d2.sqrt h
  convert out using 1
  dsimp [occupationSpeedDirection,e,C]
  ring

end SqrtDiffusion.November
