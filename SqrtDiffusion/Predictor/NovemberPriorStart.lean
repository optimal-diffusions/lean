import SqrtDiffusion.Predictor.NovemberPriorAnalytic

/-! The common prior representation of centered velocities at different starts. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

/-- Translate the quadratic coefficient form without changing its damping. -/
theorem priorGaussianForm_translate (Y m : EuclideanSpace ℝ ι)
    (a : ℂ) (b : EuclideanSpace ℂ ι) :
    priorGaussianForm (Y-m) (a,b) =
      priorGaussianForm Y (a,b+(2*a)•realEuclideanComplexification m) +
      priorGaussianForm m (a,-b) := by
  have hsub : complexBilinearRealDot b (Y-m) =
      complexBilinearRealDot b Y-complexBilinearRealDot b m := by
    simp only [complexBilinearRealDot,PiLp.sub_apply,Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib]
  have hneg : complexBilinearRealDot (-b) m = -complexBilinearRealDot b m :=
    (complexBilinearRealDotCLM m).map_neg b
  rw [priorGaussianForm_apply,priorGaussianForm_apply,priorGaussianForm_apply]
  simp only [hsub,hneg,complexBilinearRealDot_add,complexBilinearRealDot_smul,
    complexBilinearRealDot_complexification,norm_sub_sq_real,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [real_inner_comm Y m]
  ring

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The absolute complex Euler point while the old start remains real. -/
def channelComplexEulerPoint (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) : EuclideanSpace ℂ ι :=
  realEuclideanComplexification z +
    (Complex.exp p.1-1) • realEuclideanComplexification (Channel.posteriorMean prior s z) + p.2

def channelAbsolutePriorCoefficients (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) : EulerTiltParameter ι :=
  ((Complex.exp p.1)^2/2,Complex.exp p.1 • channelComplexEulerPoint prior s z p)

/-- Posterior exponent difference for two starts has only the physical
difference of evaluation points in its linear coefficient. -/
theorem channelAbsolutePriorForm_sub (s : ℝ) (z₀ z₁ : EuclideanSpace ℝ ι)
    (t : ℂ) (Δ₀ Δ₁ : EuclideanSpace ℂ ι) (Y : EuclideanSpace ℝ ι) :
    priorGaussianForm Y (channelAbsolutePriorCoefficients prior s z₁ (t,Δ₁)) -
      priorGaussianForm Y (channelAbsolutePriorCoefficients prior s z₀ (t,Δ₀)) =
      complexBilinearRealDot
        (Complex.exp t • (channelComplexEulerPoint prior s z₁ (t,Δ₁) -
          channelComplexEulerPoint prior s z₀ (t,Δ₀))) Y := by
  rw [priorGaussianForm_apply,priorGaussianForm_apply]
  dsimp only [channelAbsolutePriorCoefficients]
  rw [complexBilinearRealDot_smul,complexBilinearRealDot_smul,
    complexBilinearRealDot_smul]
  have h := (complexBilinearRealDotCLM Y).map_sub
    (channelComplexEulerPoint prior s z₁ (t,Δ₁)) (channelComplexEulerPoint prior s z₀ (t,Δ₀))
  change complexBilinearRealDot _ Y = complexBilinearRealDot
    (channelComplexEulerPoint prior s z₁ (t,Δ₁)) Y -
    complexBilinearRealDot (channelComplexEulerPoint prior s z₀ (t,Δ₀)) Y at h
  rw [h]
  ring

theorem channelPriorCoefficients_translate (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (x : EuclideanSpace ℝ ι) :
    let r := z-Channel.posteriorMean prior s z
    let m := Channel.posteriorMean prior s z
    let Y := Real.exp s • x
    let q := channelPriorCoefficients r p
    priorGaussianForm (Channel.posteriorFluctuation prior s z x) q =
      priorGaussianForm Y (channelAbsolutePriorCoefficients prior s z p) +
        priorGaussianForm m (q.1,-q.2) := by
  let m := Channel.posteriorMean prior s z
  let r := z-m
  let Y := Real.exp s • x
  let q := channelPriorCoefficients r p
  change priorGaussianForm (Y-m) (q.1,q.2) =
      priorGaussianForm Y (channelAbsolutePriorCoefficients prior s z p) +
        priorGaussianForm m (q.1,-q.2)
  rw [priorGaussianForm_translate]
  have he : (q.1,q.2+(2*q.1)•realEuclideanComplexification m) =
      channelAbsolutePriorCoefficients prior s z p := by
    apply Prod.ext
    · rfl
    · change Complex.exp p.1 • (realEuclideanComplexification (z-m)+p.2) +
          (2*((Complex.exp p.1)^2/2)) • realEuclideanComplexification m =
        Complex.exp p.1 • (realEuclideanComplexification z +
          (Complex.exp p.1-1) • realEuclideanComplexification m + p.2)
      rw [map_sub]
      module
  rw [he]


def channelAbsolutePriorWeight (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (x : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (priorGaussianForm (Real.exp s • x) (channelAbsolutePriorCoefficients prior s z p))

private def channelPriorShiftFactor (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) : ℂ :=
  let r := z-Channel.posteriorMean prior s z
  let q := channelPriorCoefficients r p
  ((Real.exp (-‖r‖^2/2) / Channel.normalizer prior s z : ℝ) : ℂ) *
    Complex.exp (priorGaussianForm (Channel.posteriorMean prior s z) (q.1,-q.2))

private theorem channelPriorShiftFactor_ne_zero (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) : channelPriorShiftFactor prior s z p ≠ 0 := by
  unfold channelPriorShiftFactor
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _) (Channel.normalizer_pos prior s z)).ne')
    (Complex.exp_ne_zero _)

private theorem channelComplexMoment_eq_absolutePrior (s : ℝ) (z : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℝ ι → ℂ) (p : EulerTiltParameter ι) :
    (∫ x, Complex.exp (channelComplexTiltExponent prior s z p x)*V x ∂Channel.posterior prior s z) =
      channelPriorShiftFactor prior s z p * ∫ x, channelAbsolutePriorWeight prior s z p x*V x ∂prior := by
  rw [channelComplexMoment_eq_prior]
  simp_rw [channelPriorCoefficients_translate, Complex.exp_add]
  unfold channelPriorShiftFactor channelAbsolutePriorWeight
  let r := z-Channel.posteriorMean prior s z
  let q := channelPriorCoefficients r p
  let c₀ : ℂ := ((Real.exp (-‖r‖^2/2)/Channel.normalizer prior s z : ℝ):ℂ)
  let c₁ := Complex.exp (priorGaussianForm (Channel.posteriorMean prior s z) (q.1,-q.2))
  let F := channelAbsolutePriorWeight prior s z p
  change c₀ * (∫ x, F x*c₁*V x ∂prior) = (c₀*c₁)*∫ x, F x*V x ∂prior
  rw [mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- The normalized moment may be evaluated on the original prior with
absolute evaluation coordinates. The two normalizers cancel exactly. -/
theorem channelComplexNormalizedMoment_eq_absolutePrior (s : ℝ) (z : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℝ ι → ℂ) (p : EulerTiltParameter ι) :
    (∫ x, channelComplexTiltDensity prior s z p x*V x ∂Channel.posterior prior s z) =
      ∫ x, normalizedDensity prior (channelAbsolutePriorWeight prior s z p) x*V x ∂prior := by
  have h (μ : Measure (EuclideanSpace ℝ ι)) (w : EuclideanSpace ℝ ι → ℂ) :
      (∫ x, normalizedDensity μ w x*V x ∂μ) = (∫ x, w x*V x ∂μ)/partition μ w := by
    rw [div_eq_inv_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold normalizedDensity
    ring
  have hZ : channelComplexTiltPartition prior s z p =
      channelPriorShiftFactor prior s z p * partition prior (channelAbsolutePriorWeight prior s z p) := by
    simpa only [mul_one,channelComplexTiltPartition,partition] using
      channelComplexMoment_eq_absolutePrior prior s z (fun _ => 1) p
  unfold channelComplexTiltDensity
  rw [h,h]
  change _ / channelComplexTiltPartition prior s z p = _
  rw [channelComplexMoment_eq_absolutePrior,hZ]
  exact mul_div_mul_left _ _ (channelPriorShiftFactor_ne_zero prior s z p)


theorem channelComplexTiltPartition_ne_zero_iff_absolute (s : ℝ)
    (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    channelComplexTiltPartition prior s z p ≠ 0 ↔
      partition prior (channelAbsolutePriorWeight prior s z p) ≠ 0 := by
  have hz : channelComplexTiltPartition prior s z p =
      channelPriorShiftFactor prior s z p * partition prior (channelAbsolutePriorWeight prior s z p) := by
    simpa only [mul_one,channelComplexTiltPartition,partition] using
      channelComplexMoment_eq_absolutePrior prior s z (fun _ => 1) p
  rw [hz]
  constructor
  · intro h h'
    exact h (by rw [h',mul_zero])
  · exact mul_ne_zero (channelPriorShiftFactor_ne_zero prior s z p)

theorem integrable_channelAbsolutePriorWeight_mul (s : ℝ)
    (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι)
    (hp : 0 < ((Complex.exp p.1)^2).re)
    {V : EuclideanSpace ℝ ι → ℂ} (hV : AEStronglyMeasurable V prior)
    {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ᵐ x ∂prior, ‖V x‖ ≤ C*(1+‖Real.exp s • x‖^2)) :
    Integrable (fun x => channelAbsolutePriorWeight prior s z p x * V x) prior := by
  let q := channelAbsolutePriorCoefficients prior s z p
  have hq : 0 < q.1.re := by
    change 0 < (((Complex.exp p.1)^2)/2).re
    rw [show (2:ℂ)=(↑(2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    positivity
  have hX : Measurable (fun x : EuclideanSpace ℝ ι => Real.exp s • x) := by fun_prop
  simpa only [channelAbsolutePriorWeight,smul_eq_mul] using
    (hasFDerivAt_priorGaussianIntegral hX hV hC hGrowth hq).1

theorem integrable_channelAbsolutePriorNormalized_mul (s : ℝ)
    (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι)
    {V : EuclideanSpace ℝ ι → ℂ}
    (hV : Integrable (fun x => channelAbsolutePriorWeight prior s z p x * V x) prior) :
    Integrable (fun x => normalizedDensity prior (channelAbsolutePriorWeight prior s z p) x * V x) prior := by
  have he : (fun x => normalizedDensity prior (channelAbsolutePriorWeight prior s z p) x * V x) =
      fun x => (partition prior (channelAbsolutePriorWeight prior s z p))⁻¹ *
        (channelAbsolutePriorWeight prior s z p x * V x) := by
    funext x
    unfold normalizedDensity
    ring
  rw [he]
  exact hV.const_mul _

/-- The absolute normalized tilt on the prior equals the complex posterior
tilt times the genuine positive Gaussian-channel Radon–Nikodym factor. -/
theorem channelAbsolutePriorNormalized_eq_posteriorWeight (s : ℝ)
    (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι)
    (x : EuclideanSpace ℝ ι) :
    normalizedDensity prior (channelAbsolutePriorWeight prior s z p) x =
      (↑(Real.exp (-‖z-Real.exp s • x‖^2/2)/Channel.normalizer prior s z) : ℂ) *
        channelComplexTiltDensity prior s z p x := by
  let w := channelAbsolutePriorWeight prior s z p
  let f := channelPriorShiftFactor prior s z p
  have hZ : channelComplexTiltPartition prior s z p = f * partition prior w := by
    simpa only [mul_one,channelComplexTiltPartition,partition] using
      channelComplexMoment_eq_absolutePrior prior s z (fun _ => 1) p
  let m := Channel.posteriorMean prior s z
  let r := z-m
  let U := Channel.posteriorFluctuation prior s z x
  have hU : z-Real.exp s • x = r-U := by
    dsimp [r,U,Channel.posteriorFluctuation,m]
    abel
  have hE : ((↑(Real.exp (-‖z-Real.exp s • x‖^2/2)/Channel.normalizer prior s z) : ℂ) *
      Complex.exp (channelComplexTiltExponent prior s z p x)) = f*w x := by
    have h := congrArg Complex.exp (priorGaussianForm_channelPriorCoefficients p r U)
    rw [channelPriorCoefficients_translate prior s z p x] at h
    simp only [Complex.exp_add] at h
    change Complex.exp (Complex.ofReal (-‖r-U‖^2/2)) *
        Complex.exp (channelComplexTiltExponent prior s z p x) =
      Complex.exp (Complex.ofReal (-‖r‖^2/2)) *
        (w x * Complex.exp (priorGaussianForm m
          ((channelPriorCoefficients r p).1,-(channelPriorCoefficients r p).2))) at h
    dsimp only [f,channelPriorShiftFactor]
    rw [hU,Complex.ofReal_div,Complex.ofReal_exp]
    calc
      _ = (↑(Channel.normalizer prior s z):ℂ)⁻¹ *
          (Complex.exp (Complex.ofReal (-‖r-U‖^2/2)) *
            Complex.exp (channelComplexTiltExponent prior s z p x)) := by ring
      _ = _ := by
        rw [h]
        change _ = (((Real.exp (-‖r‖^2/2) / Channel.normalizer prior s z : ℝ):ℂ) *
          Complex.exp (priorGaussianForm m ((channelPriorCoefficients r p).1,
            -(channelPriorCoefficients r p).2))) * w x
        simp only [Complex.ofReal_div,Complex.ofReal_exp]
        ring
  change w x / partition prior w = _
  unfold channelComplexTiltDensity normalizedDensity
  change _ = _ * (Complex.exp (channelComplexTiltExponent prior s z p x) /
    channelComplexTiltPartition prior s z p)
  rw [← mul_div_assoc,hE,hZ]
  exact (mul_div_mul_left _ _ (channelPriorShiftFactor_ne_zero prior s z p)).symm

/-- Push any absolute tilted real moment between prior and posterior without
using an absolute value of its integrated signed value. -/
theorem integral_channelAbsolutePriorNorm_eq_posterior (s : ℝ)
    (z : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) (V : EuclideanSpace ℝ ι → ℝ) :
    (∫ x, ‖normalizedDensity prior (channelAbsolutePriorWeight prior s z p) x‖*V x ∂prior) =
      ∫ x, ‖channelComplexTiltDensity prior s z p x‖*V x ∂Channel.posterior prior s z := by
  symm
  change (∫ x, _ ∂prior.tilted (fun x => -‖z-Real.exp s • x‖^2/2)) = _
  rw [integral_tilted]
  apply integral_congr_ae
  filter_upwards with x
  rw [channelAbsolutePriorNormalized_eq_posteriorWeight, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (Channel.normalizer_pos prior s z).le)]
  change (Real.exp (-‖z-Real.exp s • x‖^2/2)/Channel.normalizer prior s z : ℝ) •
    (‖channelComplexTiltDensity prior s z p x‖*V x) = _
  rw [smul_eq_mul,mul_assoc]


end SqrtDiffusion.Posterior

namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Posterior
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The physical velocity uses a single absolute prior normalized mean
minus the real start mean. This representation works across starts. -/
theorem centeredVelocity_eq_absolutePrior (s : ℝ) (z : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) (hp : 0 < ((Complex.exp p.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z p ≠ 0) :
    let ρ := normalizedDensity prior (channelAbsolutePriorWeight prior s z p)
    let Y := fun x : EuclideanSpace ℝ ι => Real.exp s • x
    let m := Channel.posteriorMean prior s z
    centeredVelocity prior s z p =
      Complex.exp p.1 • (WithLp.toLp 2 (complexWeightedMean prior ρ Y) -
        realEuclideanComplexification m) := by
  let ρ := normalizedDensity prior (channelAbsolutePriorWeight prior s z p)
  let Y := fun x : EuclideanSpace ℝ ι => Real.exp s • x
  let m := Channel.posteriorMean prior s z
  have hn : (∫ x, ρ x ∂prior)=1 :=
    integral_normalizedDensity ((channelComplexTiltPartition_ne_zero_iff_absolute prior s z p).1 hZ)
  have hρ : Integrable ρ prior := by
    have h := integrable_channelAbsolutePriorWeight_mul prior s z p hp
      (V := fun _ => (1:ℂ)) aestronglyMeasurable_const (C := 1) (by norm_num)
      (Filter.Eventually.of_forall fun _ => by simp)
    simpa only [ρ,mul_one] using integrable_channelAbsolutePriorNormalized_mul prior s z p h
  have hi (i : ι) : Integrable (fun x => ρ x*(Y x i:ℂ)) prior := by
    have hYm : Measurable (fun x => (Y x i:ℂ)) := by unfold Y; fun_prop
    apply integrable_channelAbsolutePriorNormalized_mul prior s z p
    apply integrable_channelAbsolutePriorWeight_mul prior s z p hp hYm.aestronglyMeasurable
      (C := 1) (by norm_num)
    filter_upwards with x
    rw [Complex.norm_real,one_mul]
    exact (PiLp.norm_apply_le (Y x) i).trans (by nlinarith [sq_nonneg (‖Y x‖-1)])
  change centeredVelocity prior s z p =
    Complex.exp p.1 • (WithLp.toLp 2 (complexWeightedMean prior ρ Y) -
      realEuclideanComplexification m)
  unfold centeredVelocity
  congr 1
  apply PiLp.ext
  intro i
  change (∫ x, channelComplexTiltDensity prior s z p x *
      (Channel.posteriorFluctuation prior s z x i:ℂ) ∂Channel.posterior prior s z) =
    (∫ x, ρ x*(Y x i:ℂ) ∂prior)-(m i:ℂ)
  rw [channelComplexNormalizedMoment_eq_absolutePrior]
  change (∫ x, ρ x*(Channel.posteriorFluctuation prior s z x i:ℂ) ∂prior) = _
  have hEq (x : EuclideanSpace ℝ ι) :
      ρ x*(Channel.posteriorFluctuation prior s z x i:ℂ) =
        ρ x*(Y x i:ℂ)-(m i:ℂ)*ρ x := by
    change ρ x*((Y x-m) i:ℂ) = _
    rw [PiLp.sub_apply,Complex.ofReal_sub]
    ring
  simp_rw [hEq]
  rw [integral_sub (hi i) (hρ.const_mul (m i:ℂ)),integral_const_mul,hn,mul_one]

end SqrtDiffusion.Predictor.NovemberCausal
