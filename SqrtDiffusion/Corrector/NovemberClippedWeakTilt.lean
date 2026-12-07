import SqrtDiffusion.Corrector.NovemberBoundedTiltLoss
import SqrtDiffusion.Diffusion.FilteredBoundedGirsanov
import SqrtDiffusion.Diffusion.RelativeBorelWeakDrift

/-! The bounded displacement tilt constructs a genuine weak law on the same
coordinate path, with the compensated driver. This applies to the clipped
exact-score drift; it does not assert the stopped-reverted unbounded law. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ ι
variable {h η : ℝ} {hh : 0 ≤ h} {x : EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B Z : Ω → VectorPath 0 h ι}
variable {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

def normalizedClippedField (η : ℝ) (f : ℝ → E → E) (Z : Ω → VectorPath 0 h ι)
    (t : Icc 0 h) (w : Ω) : E :=
  (Real.sqrt (2*η))⁻¹ • f t (Z w t)

theorem normalizedClippedField_progressive
    (hZ : IsWeakAdditiveSolution hh η x b F Q B Z)
    (f : ℝ → E → E) (hf : Measurable (fun p : Icc 0 h × E => f p.1 p.2)) :
    IsProgressive F (normalizedClippedField η f Z) := by
  have hg : IsStronglyProgressive F (fun t w => Z w t) :=
    hZ.adapted.isStronglyProgressive_of_continuous (fun w => (Z w).continuous)
  intro t
  let : MeasurableSpace Ω := F t
  have ht : Measurable (fun p : Iic t × Ω => (p.1 : Icc 0 h)) :=
    measurable_subtype_coe.comp measurable_fst
  have hx : Measurable (fun p : Iic t × Ω => Z p.2 p.1) := (hg t).measurable
  change Measurable (fun p : Iic t × Ω => (Real.sqrt (2*η))⁻¹ • f p.1 (Z p.2 p.1))
  exact (hf.comp (ht.prodMk hx)).const_smul (Real.sqrt (2*η))⁻¹

omit [MeasurableSpace Ω] in
theorem normalizedClippedField_bound (hη : 0 < η) (f : ℝ → E → E)
    (R : ℝ) (hf : ∀ t : Icc 0 h, ∀ y, ‖f t y‖ ≤ R) :
    ∀ t w, ‖normalizedClippedField η f Z t w‖ ≤ R/Real.sqrt (2*η) := by
  intro t w
  unfold normalizedClippedField
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hf t (Z w t)) (by positivity)

set_option maxHeartbeats 1400000 in
/-- Actual weak solution after adding a bounded relative-Borel perturbation.
Underlying coordinate path and filtration are unchanged. -/
theorem weakSolution_of_clipped_tilt
    (hη : 0 < η) (hZ : IsWeakAdditiveSolution hh η x b F Q B Z)
    (f : ℝ → E → E) (hf : Measurable (fun p : Icc 0 h × E => f p.1 p.2))
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ t : Icc 0 h, ∀ y, ‖f t y‖ ≤ R) :
    let Θ := normalizedClippedField η f Z
    let hΘ := normalizedClippedField_progressive hZ f hf
    let hK : 0 ≤ R/Real.sqrt (2*η) := by positivity
    let hΘK := normalizedClippedField_bound (Z := Z) hη f R hbound
    IsWeakAdditiveSolution hh η x (fun t y => b t y+f t y) F
      (filteredEndpointTiltedMeasure hZ.brownian Θ hΘ hK hΘK 1)
      (filteredCompensatedPath (hab := hh) (B := B) Θ hΘ hK hΘK 1) Z := by
  dsimp only
  let Θ := normalizedClippedField η f Z
  let hΘ := normalizedClippedField_progressive hZ f hf
  let K := R/Real.sqrt (2*η)
  let hK : 0 ≤ K := by dsimp [K]; positivity
  let hΘK := normalizedClippedField_bound (Z := Z) hη f R hbound
  let T := filteredEndpointTiltedMeasure hZ.brownian Θ hΘ hK hΘK 1
  let W := filteredCompensatedPath (hab := hh) (B := B) Θ hΘ hK hΘK 1
  have hs : 0 < Real.sqrt (2*η) := Real.sqrt_pos.2 (by positivity)
  have hac : T ≪ Q := (filteredEndpointTiltedMeasure_equivalent hZ.brownian Θ hΘ hK hΘK 1).1
  have hfun (w : Ω) (t : ℝ) (ht : t ∈ Icc 0 h) :
      Real.sqrt (2*η) • intervalZero Θ t w = f t (forcingExtension hh (Z w) t) := by
    rw [forcingExtension_of_mem hh _ ht]
    simp only [intervalZero, ht, dite_true, Θ, normalizedClippedField, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul]
  have hi (w : Ω) : IntervalIntegrable (fun t => f t (forcingExtension hh (Z w) t)) volume 0 h := by
    have hp : IntervalIntegrable (fun t => Real.sqrt (2*η) • intervalZero Θ t w) volume 0 h :=
      (Integrable.smul (Real.sqrt (2*η))
        (integrable_intervalZero Θ (measurable_process F hh Θ hΘ) hK hΘK w)).intervalIntegrable
    apply hp.congr
    intro t ht
    rw [uIoc_of_le hh] at ht
    exact hfun w t ⟨ht.1.le,ht.2⟩
  refine ⟨hZ.brownian.compensated_under_endpointTilt Θ hΘ hK hΘK 1,
    hZ.measurable,hZ.adapted,?_,?_⟩
  · filter_upwards [hac.ae_le hZ.drift_integrable] with w hw
    exact hw.add (hi w)
  · filter_upwards [hac.ae_le hZ.drift_integrable, hac.ae_le hZ.equation] with w hw heq
    intro t
    rw [intervalIntegral.integral_add
      (hw.mono_set (by simpa [uIcc_of_le t.2.1, uIcc_of_le hh] using Icc_subset_Icc_right t.2.2))
      ((hi w).mono_set (by simpa [uIcc_of_le t.2.1, uIcc_of_le hh] using Icc_subset_Icc_right t.2.2))]
    change Z w t = x + Real.sqrt (2*η) • W w t +
      ((∫ u in 0..t.val,b u (forcingExtension hh (Z w) u)) +
       (∫ u in 0..t.val,f u (forcingExtension hh (Z w) u)))
    rw [show W w t = B w t - (∫ u in Icc 0 t.val, intervalZero Θ u w) by
      simpa only [one_smul] using filteredCompensatedPath_apply Θ hΘ hK hΘK (B := B) 1 w t]
    have hpert : (∫ u in 0..t.val, f u (forcingExtension hh (Z w) u)) =
        Real.sqrt (2*η) • (∫ u in Icc 0 t.val, intervalZero Θ u w) := by
      rw [intervalIntegral.integral_of_le t.2.1, ← integral_Icc_eq_integral_Ioc,
        ← integral_smul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      exact (hfun w u ⟨hu.1,hu.2.trans t.2.2⟩).symm
    rw [heq t, hpert, smul_sub]
    abel

omit [MeasurableSpace Ω] in
theorem locallyBounded_add_bounded
    (hb : IsLocallyBoundedDrift h b) (f : ℝ → E → E)
    (R : ℝ) (hR : 0 ≤ R) (hf : ∀ t : Icc 0 h, ∀ y, ‖f t y‖ ≤ R) :
    IsLocallyBoundedDrift h (fun t y => b t y + f t y) := by
  intro p
  obtain ⟨U,hU,hp,C,hC,hbound⟩ := hb p
  exact ⟨U,hU,hp,C+R,add_nonneg hC hR,fun q hq =>
    (norm_add_le _ _).trans (add_le_add (hbound q hq) (hf q.1 q.2))⟩

set_option maxHeartbeats 1400000 in
/-- The actual bounded-perturbation path law satisfies the clipped
bounded-loss comparison against its actual reference weak law. The tilted
coordinate process is identified by relative-Borel weak uniqueness. -/
theorem weakClipped_path_bounded_loss
    (hη : 0 < η) (hZ : IsWeakAdditiveSolution hh η x b F Q B Z)
    (hb : Measurable (fun p : Icc 0 h × E => b p.1 p.2))
    (hbLocal : IsLocallyBoundedDrift h b)
    (f : ℝ → E → E) (hf : Measurable (fun p : Icc 0 h × E => f p.1 p.2))
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ t : Icc 0 h, ∀ y, ‖f t y‖ ≤ R)
    {Ξ : Type*} [MeasurableSpace Ξ]
    {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
    {P : Measure Ξ} {C Y : Ξ → VectorPath 0 h ι}
    (hY : IsWeakAdditiveSolution hh η x (fun t y => b t y+f t y) G P C Y)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hcap : h*R^2/(2*η) ≤ boundedLossEnergyThreshold ρ)
    (ψ : VectorPath 0 h ι → ℝ≥0∞) (hψ : Measurable ψ) (hψ1 : ∀ w, ψ w ≤ 1) :
    (∫⁻ w, ψ w ∂P.map Y) ≤ ENNReal.ofReal (Real.exp 1)*(∫⁻ w, ψ w ∂Q.map Z) + ENNReal.ofReal ρ := by
  let Θ := normalizedClippedField η f Z
  let hΘ := normalizedClippedField_progressive hZ f hf
  let K := R/Real.sqrt (2*η)
  let hK : 0 ≤ K := by dsimp [K]; positivity
  let hΘK := normalizedClippedField_bound (Z := Z) hη f R hbound
  let T := filteredEndpointTiltedMeasure hZ.brownian Θ hΘ hK hΘK 1
  let W := filteredCompensatedPath (hab := hh) (B := B) Θ hΘ hK hΘK 1
  have ht : IsWeakAdditiveSolution hh η x (fun t y => b t y+f t y) F T W Z :=
    weakSolution_of_clipped_tilt hη hZ f hf R hR hbound
  have hlaw : T.map Z = P.map Y :=
    ht.uniqueness_in_law_relativeBorel hη (hb.add hf)
      (locallyBounded_add_bounded hbLocal f R hR hbound) hY
  have henergy : K^2*(h-0) ≤ boundedLossEnergyThreshold ρ := by
    dsimp [K]
    rwa [sub_zero, clipped_noise_energy_budget hη]
  rw [← hlaw]
  exact filteredTilt_path_bounded_loss hZ.brownian Θ hΘ hK hΘK hρ hρ1 henergy
    Z hZ.measurable ψ hψ hψ1

end SqrtDiffusion.Corrector.November
