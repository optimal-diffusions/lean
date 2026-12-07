import SqrtDiffusion.Tests.CovarianceProbePrecision

/-! Use a *single* truncation radius chosen at the maximum moment order for
all smaller orders of the normalized selector residual. At the coarse
query floor, the required precision is linear in that maximum order times
the effective dimension. The high-order one-probe estimate alone must not
be used as a high-probability RMS estimate at this precision. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Tests
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A radius chosen at order `k` serves every `p ∈ [2,k]`. The divided
truncation remainder decays at order `k`, even in the low moments. -/
theorem normalizedCovarianceProbeError_shared_radius
    (prior : Measure E) [IsProbabilityMeasure prior]
    (s a p k c K C₀ rate D : ℝ) (z anchor : E)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hp : 2 ≤ p) (hpk : p ≤ k)
    (hc : 0 < c) (hrate : 0 ≤ rate) (hD : 1 ≤ D) (hK : 1 ≤ K) (hKD : K ≤ C₀*D)
    (hExpInt : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hExp : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    let R := conditioningChosenRadius c C₀ rate D k a
    a*k*R^2 ≤ 1/32 → a*k^2 ≤ c/8 →
    ‖anchor-Channel.posteriorMean prior s z‖ ≤ R →
    MemLp (normalizedCovarianceProbeError prior s a z anchor) (ENNReal.ofReal p) (stdGaussian E) ∧
      eLpNorm (normalizedCovarianceProbeError prior s a z anchor) (ENNReal.ofReal p)
        (stdGaussian E) ≤ ENNReal.ofReal (72*Real.sqrt a*p*R*
          Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) + Real.exp (-rate*k)) := by
  dsimp only
  intro hprec hgauss hAnchor
  let C := conditioningRadiusCoefficient c C₀ rate
  let R := conditioningChosenRadius c C₀ rate D k a
  let β := anchor-Channel.posteriorMean prior s z
  let U := Channel.posteriorFluctuation prior s z
  let A := channelCovarianceMatrix prior s z
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hk₀ : 0 ≤ k := hp₀.trans hpk
  have hD₀ : 0 ≤ D := by linarith only [hD]
  obtain ⟨hC,hC₁,_,_,_⟩ := conditioningRadiusCoefficient_control (C₀ := C₀) (rate := rate) hc
  have hx := conditioningFineRadiusSq_ge_one hC hD hk₀ ha ha₁
  have hR₂ : R^2 = conditioningFineRadiusSq C D k a := Real.sq_sqrt (by linarith only [hx])
  have hR : 1 ≤ R := (Real.le_sqrt zero_le_one (by linarith only [hx])).2
    (by simpa only [one_pow] using hx)
  have hlog := log_inverse_precision_nonneg ha ha₁
  have hKR : K ≤ R^2 := by
    rw [hR₂]
    unfold conditioningFineRadiusSq
    exact hKD.trans ((mul_le_mul_of_nonneg_right hC₁ hD₀).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hlog,hk₀]) (by linarith only [hC])))
  have hpR : p ≤ R^2 := by
    rw [hR₂]
    unfold conditioningFineRadiusSq
    exact hpk.trans ((show k ≤ D+k+Real.log (1/a) by linarith only [hD₀,hlog]).trans
      (le_mul_of_one_le_left (by positivity) hC))
  have hsmall : a*p*R^2 ≤ 1/32 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk ha.le) (sq_nonneg R)).trans hprec
  have hg : a*p^2 ≤ c/8 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₀ hpk 2) ha.le).trans hgauss
  have he := conditioningChosenRadius_envelope_le_one hc hrate hD hk₀ ha ha₁ hKD
  have hE : conditioningTailFactor c K R ≤ 1/2 := by
    change conditioningRawEnvelopeConstant c * (1+R^2)^2 * conditioningTailFactor c K R ≤ 1 at he
    have hb : (30:ℝ) ≤ conditioningRawEnvelopeConstant c * (1+R^2)^2 :=
      (conditioningRawEnvelopeConstant_lower_bounds hc).1.trans
        (le_mul_of_one_le_right (conditioningRawEnvelopeConstant_pos hc).le (by
          nlinarith only [sq_nonneg R, sq_nonneg (R^2)]))
    have hpos : 0 ≤ conditioningTailFactor c K R := by unfold conditioningTailFactor; positivity
    have h := mul_le_mul_of_nonneg_right hb hpos
    linarith only [h,he]
  have hβ₂ : ‖β‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) hAnchor 2
  have hRaw := (div_le_div_of_nonneg_right
    (conditioningRawErrorSum_le hc hK hKR hR hp hpR ha ha₁ (sq_nonneg ‖β‖) hβ₂ hsmall)
    (Real.sqrt_nonneg a)).trans
    (conditioningChosenRadius_envelope_div_sqrt_le (rate := rate) hc hD hk₀ ha ha₁ hKD)
  have hU : Measurable U := by unfold U Channel.posteriorFluctuation; fun_prop
  have h := gaussianTiltMean_unbounded_linear_rawEnvelope a p c K R ha hp hc hK hR
    β (z-Channel.posteriorMean prior s z) U hU hAnchor hExpInt hExp hE
    (Channel.integral_posteriorFluctuation prior s z) hsmall hg
  rw [← channelCovarianceMatrix_eq_secondMomentMatrix prior s z] at h
  let F := fun g => gaussianTiltMean (Channel.posterior prior s z) a (Real.sqrt a) β U g -
    Real.sqrt a • gaussianMatrixLinearMap A g
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hEq : (Real.sqrt a)⁻¹ • F = normalizedCovarianceProbeError prior s a z anchor := by
    funext g
    unfold normalizedCovarianceProbeError
    rw [Oracle.exactEstimateAtAnchor_sub_eq_gaussianTiltMean prior s a ha]
    simp only [F, β, U, A, Pi.smul_apply, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [← hEq]
  refine ⟨h.1.const_smul _, ?_⟩
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_pos.mpr hs).le]
  apply (mul_le_mul' le_rfl h.2).trans
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hs).le]
  apply ENNReal.ofReal_le_ofReal
  have hcancel : (Real.sqrt a)⁻¹*a = Real.sqrt a := by
    calc
      _ = (Real.sqrt a)⁻¹*(Real.sqrt a*Real.sqrt a) := by rw [Real.mul_self_sqrt ha.le]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  change (Real.sqrt a)⁻¹*(72*a*p*R*Real.sqrt (frobeniusSq A)+
      conditioningRawErrorSum c K R a p (‖β‖^2)) ≤ _
  calc
    _ = 72*((Real.sqrt a)⁻¹*a)*p*R*Real.sqrt (frobeniusSq A)+
        conditioningRawErrorSum c K R a p (‖β‖^2)/Real.sqrt a := by ring
    _ ≤ _ := by rw [hcancel]; exact add_le_add le_rfl hRaw

/-- At the scheduled coarse floor, (a k D) suffices for both analytic
precision inequalities, with a fixed constant when (kle bD). -/
theorem shared_probe_precision_of_coarse_budget
    {a k c C₀ rate D b floor : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hk : 2 ≤ k) (hD : 1 ≤ D)
    (hc : 0 < c) (hb : 0 < b) (hkD : k ≤ b*D)
    (hfloor₀ : 0 ≤ floor) (hfloor : Real.exp (-floor*k) ≤ a) :
    let C := conditioningRadiusCoefficient c C₀ rate
    let R := conditioningChosenRadius c C₀ rate D k a
    a*k*D ≤ min (1/(32*C*(1+floor)*(1+b))) (c/(8*b)) →
      a*k*R^2 ≤ 1/32 ∧ a*k^2 ≤ c/8 ∧ R^2 ≤ C*(1+floor)*(1+b)*D := by
  dsimp only
  intro hPrec
  let C := conditioningRadiusCoefficient c C₀ rate
  let R := conditioningChosenRadius c C₀ rate D k a
  let A := C*(1+floor)*(1+b)
  have hC : 1 ≤ C := (conditioningRadiusCoefficient_control hc).1
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hD₀ : 0 ≤ D := by linarith only [hD]
  have hA : 0 < A := by unfold A; positivity
  have hR₂ : R^2 = conditioningFineRadiusSq C D k a :=
    Real.sq_sqrt (conditioningFineRadiusSq_nonneg hC₀ hD₀ hk₀ ha ha₁)
  have hR : R^2 ≤ A*D := by
    rw [hR₂]
    refine (conditioningFineRadiusSq_le_coarse_scale hC₀ hD₀ hk₀ hfloor₀ hfloor).trans ?_
    calc
      _ ≤ C*(1+floor)*(D+b*D) := mul_le_mul_of_nonneg_left (by linarith only [hkD]) (by positivity)
      _ = _ := by unfold A; ring
  have h1 : a*k*D ≤ (1/32)/A := by
    have h : a*k*D ≤ 1/(32*C*(1+floor)*(1+b)) := hPrec.trans (min_le_left _ _)
    refine h.trans_eq ?_
    rw [show 32*C*(1+floor)*(1+b) = 32*A by unfold A; ring, div_mul_eq_div_div]
  have h2 : a*k*D ≤ (c/8)/b := by
    have h := hPrec.trans (min_le_right _ _)
    convert h using 1
    ring
  refine ⟨?_,?_,hR⟩
  · calc
      _ ≤ (a*k)*(A*D) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = a*k*D*A := by ring
      _ ≤ _ := (le_div_iff₀ hA).1 h1
  · calc
      _ ≤ (a*k)*(b*D) := by rw [pow_two, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hkD (by positivity)
      _ = a*k*D*b := by ring
      _ ≤ _ := (le_div_iff₀ hb).1 h2

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
