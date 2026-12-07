import DiffusionLower.Backup.IdealClippedKernel
import DiffusionLower.Backup.IdealGaussianMoment
import DiffusionLower.Backup.ForwardMomentFractional

/-! # Actual true-row moments for ideal clipping
C3 of the reviewed clipping contract. The bound is derived from the genuine
forward pair and its reverse disintegration, before any real conversion. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

def idealClippingTheta (t delta ell : ℝ) : ℝ :=
  384*ell^2*reverseVariance t delta*(t+delta)/t^2

def idealMeanExp (π : Measure (Euc d)) (t delta a : ℝ) (p : Euc d × Euc d) : ℝ :=
  Real.exp (a*‖Dense.PhysicalChannel.posteriorMean π t p.2-
    Dense.PhysicalChannel.posteriorMean π (t+delta) p.1‖^2)

theorem measurable_idealMeanExp (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta a : ℝ) : Measurable (idealMeanExp π t delta a) := by
  have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : Euc d × Euc d => (t,p.2)) by fun_prop)
  have hM := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : Euc d × Euc d => (t+delta,p.1)) by fun_prop)
  exact (measurable_const.mul ((hm.sub hM).norm.pow_const 2)).exp

def idealClippingMoment (π : Measure (Euc d)) (t delta ell : ℝ) (y : Euc d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (idealMeanExp π t delta (12*ell^2*reverseVariance t delta/t^2) (y,x))
    ∂reverseKernel π t delta y

theorem measurable_idealClippingMoment (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (ell : ℝ) :
    Measurable (idealClippingMoment π t delta ell) := by
  let := reverseKernel_isMarkov π ht hd
  exact (measurable_idealMeanExp π t delta _).ennreal_ofReal.lintegral_kernel_prod_right'

theorem lintegral_idealClippingMoment_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hgate : idealClippingTheta t delta ell ≤ 1) :
    (∫⁻ y, idealClippingMoment π t delta ell y ∂smoothed π (t+delta)) ≤
      ENNReal.ofReal (Real.exp (16*idealClippingTheta t delta ell*
        SqrtDiffusion.Channel.intrinsicDimension d (t+delta) π.support)) := by
  let θ := idealClippingTheta t delta ell
  have hv := (reverseVariance_pos ht hd).le
  have hθ : 0 ≤ θ := by dsimp [θ,idealClippingTheta]; positivity
  obtain ⟨hi,hb⟩ := forward_scaled_mean_exp_integrable_and_bound π ht hd hθ hgate
  have hm := (measurable_idealMeanExp π t delta (12*ell^2*reverseVariance t delta/t^2)).ennreal_ofReal
  let := reverseKernel_isMarkov π ht hd
  let := isProbabilityMeasure_smoothed π (t+delta)
  have he (p : Euc d × Euc d) :
      idealMeanExp π t delta (12*ell^2*reverseVariance t delta/t^2) p.swap =
        forwardScaledMeanExp π t delta θ p := by
    unfold idealMeanExp forwardScaledMeanExp θ idealClippingTheta
    dsimp only [Prod.swap]
    congr 1
    field_simp [ht.ne', (add_pos ht hd).ne']
    ring
  calc
    _ = ∫⁻ p, ENNReal.ofReal (idealMeanExp π t delta
        (12*ell^2*reverseVariance t delta/t^2) p)
        ∂((smoothed π (t+delta)) ⊗ₘ reverseKernel π t delta) :=
      (Measure.lintegral_compProd hm).symm
    _ = ∫⁻ p, ENNReal.ofReal (forwardScaledMeanExp π t delta θ p) ∂forwardPairLaw π t delta := by
      rw [reverseKernel_disintegration π ht hd,lintegral_map hm (by fun_prop)]
      exact lintegral_congr (fun p => congrArg ENNReal.ofReal (he p))
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun p =>
        (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hb

theorem idealClippingMoment_finite_ae (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hgate : idealClippingTheta t delta ell ≤ 1) :
    ∀ᵐ y ∂smoothed π (t+delta), idealClippingMoment π t delta ell y ≠ ∞ := by
  exact ae_lt_top (measurable_idealClippingMoment π ht hd ell)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_idealClippingMoment_le π ht hd hgate)) |>.mono
      (fun _ h => h.ne)

end DiffusionLower.Backup
