import SqrtDiffusion.November.StoppedEnergyExpectation
import SqrtDiffusion.November.UnitDiffusionRange
import Mathlib.Probability.Martingale.Basic

open MeasureTheory Set Real

namespace SqrtDiffusion.November

/-- Take expectations in the forward weighted Itô identity. A genuine
martingale is sufficient; its increments cancel without any independence
assumption involving the reverse-flow noise. -/
theorem forward_ito_mean_balance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (M : ℝ → Ω → ℝ)
    (hM : Martingale M ℱ P) (B₀ Bₜ : Ω → ℝ) (drift : ℝ → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h₀ : Integrable B₀ P) (hₜ : Integrable Bₜ P)
    (hi : Integrable (Function.uncurry drift) ((volume.restrict (uIoc 0 t)).prod P))
    (hito : ∀ᵐ ω ∂P, Bₜ ω-B₀ ω = (∫ u in 0..t, drift u ω)+(M t ω - M 0 ω)) :
    (∫ z, Function.uncurry drift z ∂((volume.restrict (uIoc 0 t)).prod P)) =
      (∫ ω, Bₜ ω ∂P) - ∫ ω, B₀ ω ∂P := by
  have mart : (∫ ω, M 0 ω ∂P) = ∫ ω, M t ω ∂P := by
    simpa using hM.setIntegral_eq ht (s := univ) MeasurableSet.univ
  have pathInt : Integrable (fun ω ↦ ∫ u in 0..t, drift u ω) P := by
    simp_rw [intervalIntegral.integral_of_le ht]
    simpa [uIoc_of_le ht] using hi.integral_prod_right
  have H := integral_congr_ae hito
  rw [integral_sub hₜ h₀,integral_add (g := fun ω ↦ M t ω-M 0 ω) pathInt ((hM.integrable t).sub (hM.integrable 0)),
    integral_sub (hM.integrable t) (hM.integrable 0),mart,sub_self,add_zero,
    ← intervalIntegral_integral_swap hi,intervalIntegral.integral_of_le ht] at H
  rw [integral_prod _ hi,uIoc_of_le ht]
  exact H.symm

/-- Integrate a pointwise weighted drift estimate. The two physical inputs
are the forward mean balance and the deterministic-time posterior moment
budget. The coefficients are uniform in t. -/
theorem integrated_weighted_energy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e drift moment : ℝ → Ω → ℝ) (G : ℝ → ℝ)
    {t D C b E₀ Eₜ : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (cG : Continuous G)
    (ie : Integrable (Function.uncurry e) ((volume.restrict (uIoc 0 t)).prod P))
    (idrift : Integrable (Function.uncurry drift) ((volume.restrict (uIoc 0 t)).prod P))
    (im : Integrable (Function.uncurry moment) ((volume.restrict (uIoc 0 t)).prod P))
    (row : ∀ u ∈ Ioc 0 t, ∀ ω, e u ω ≤ 8*(b*moment u ω-drift u ω))
    (marg : ∀ u ∈ Icc 0 t, (∫ ω, moment u ω ∂P) ≤ C*D*G u)
    (balance : (∫ z, Function.uncurry drift z ∂((volume.restrict (uIoc 0 t)).prod P)) = Eₜ-E₀)
    (endpoint : E₀-Eₜ ≤ C*D*G t) :
    (∫ ω, (∫ u in 0..t, e u ω) ∂P) ≤
      8*C*D*(G t+b*(∫ u in 0..t, G u)) := by
  let ν := volume.restrict (uIoc 0 t)
  let μ := ν.prod P
  have hmem : ∀ᵐ z ∂μ, z.1 ∈ Ioc 0 t := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    have H : ∀ᵐ u ∂ν, u ∈ Ioc 0 t := by simpa [ν,uIoc_of_le ht] using
      (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := t)))
    filter_upwards [H] with u hu using ae_of_all _ fun _ ↦ hu
  have sum := integral_mono_ae ie (((im.const_mul b).sub idrift).const_mul 8)
    (hmem.mono (fun z hz ↦ row z.1 hz z.2))
  simp only [Pi.sub_apply] at sum
  rw [integral_const_mul,integral_sub (im.const_mul b) idrift,integral_const_mul,balance] at sum
  have mInt : IntervalIntegrable (fun u ↦ ∫ ω, moment u ω ∂P) volume 0 t :=
    intervalIntegrable_iff.mpr im.integral_prod_left
  have HB := intervalIntegral.integral_mono_on (μ := volume) ht mInt
    ((continuous_const.mul cG).intervalIntegrable 0 t) marg
  change (∫ u in 0..t, ∫ ω, moment u ω ∂P) ≤ ∫ u in 0..t, (C*D)*G u at HB
  rw [intervalIntegral.integral_const_mul] at HB
  have eqn (f : ℝ → Ω → ℝ) (h : Integrable (Function.uncurry f) μ) :
      (∫ z, Function.uncurry f z ∂μ) = ∫ u in 0..t, ∫ ω, f u ω ∂P := by
    rw [integral_prod _ h,intervalIntegral.integral_of_le ht]
    simp [ν,uIoc_of_le ht]
  rw [eqn e ie,eqn moment im,intervalIntegral_integral_swap ie] at sum
  linarith [mul_le_mul_of_nonneg_left HB hb]

/-- On the large-diffusion branch a single fixed-time moment supplies all
positive drift terms. This form matches integrated_weighted_energy. -/
theorem direct_covariance_row {w slope rate V H F gen k Θ D : ℝ}
    (hw : 0 ≤ w) (hs : 0 ≤ slope) (hs' : slope ≤ rate*w) (hH : 0 ≤ H)
    (hF : 0 ≤ F) (hV : V ≤ H/2) (hΘ : 0 ≤ Θ) (hk : 1 ≤ k) (hD : 0 < D)
    (hgen : gen ≤ -(1/2)*F^2+k*Θ) :
    w*F^2 ≤ 8*((k+1)*(1+rate^2*D)*(w*(Θ+H^2/D))-(w*gen+V*slope*F)) := by
  have H₁ := large_diffusion_weighted_drift hw hs hs' hH hF hV hgen
  have d : H^2/D*D = H^2 := by field_simp
  have M : 0 ≤ w*(Θ+H^2/D) := mul_nonneg hw (add_nonneg hΘ (div_nonneg (sq_nonneg _) hD.le))
  have a : w*Θ ≤ w*(Θ+H^2/D) := by nlinarith [mul_nonneg hw (div_nonneg (sq_nonneg H) hD.le)]
  have b : w*H^2 ≤ D*(w*(Θ+H^2/D)) := by
    nlinarith [mul_nonneg hD.le (mul_nonneg hw hΘ),congrArg (fun z : ℝ ↦ w*z) d]
  have b0 : 0 ≤ (rate^2*D)*(w*(Θ+H^2/D)) := mul_nonneg (mul_nonneg (sq_nonneg _) hD.le) M
  nlinarith only [H₁,mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ k),
    mul_le_mul_of_nonneg_left b (sq_nonneg rate),mul_nonneg (by linarith : 0 ≤ k) b0,
    M,mul_nonneg hw (sq_nonneg F)]

end SqrtDiffusion.November
