import SqrtDiffusion.Posterior.AnalyticExponentialIntegral
import SqrtDiffusion.Posterior.ExponentialMoments

/-! # Genuine dominated differentiation around an arbitrary complex weighted base
The weighted exponential moment pays all four neighboring weighted integrals.
-/
noncomputable section
open MeasureTheory
open scoped Topology
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Explicit bound for each of the four zero-centered complex vertices. -/
theorem norm_exponentialRectangleVertex_zero_le {r : ℝ} (hr : 0≤r) (ε δ : Bool) :
    ‖exponentialRectangleVertex 0 r ε δ‖≤4*r := by
  have hs (b : Bool) : ‖(rectangleSign b : ℂ)‖=1 := by cases b <;> norm_num [rectangleSign]
  simp only [exponentialRectangleVertex,zero_add,norm_mul,Complex.norm_real,
    Real.norm_eq_abs]
  norm_num only [Complex.norm_ofNat,abs_of_nonneg hr]
  have ht := norm_add_le ((rectangleSign ε:ℂ)) (Complex.I*(rectangleSign δ:ℂ))
  rw [norm_mul,Complex.norm_I,hs ε,hs δ] at ht
  nlinarith

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
/-- Polynomial observable growth is paid by the weighted exponential moment, at every
sufficiently small complex exponent. This is genuine weighted integrability. -/
theorem integrable_weighted_affine_exponential {W D : Ω → ℂ} {V : Ω → E} {Θ : Ω → ℝ}
    (hW : Measurable W) (hD : Measurable D) (hV : AEStronglyMeasurable V μ)
    (hΘ : ∀ x,0≤Θ x) {c K a : ℝ} (hc : 0<c) (_hK : 0<K) (ha : 0≤a)
    (hDbound : ∀ x,‖D x‖≤K*(1+Θ x))
    (hVbound : ∀ x,‖V x‖≤a*(1+Θ x))
    (hexp : Integrable (fun x => ‖W x‖*Real.exp (c*Θ x)) μ)
    {ζ : ℂ} (hζ : ‖ζ‖*K≤c/2) :
    Integrable (fun x => Complex.exp (ζ*D x) • (W x • V x)) μ := by
  have hm : AEStronglyMeasurable (fun x => Complex.exp (ζ*D x) • (W x • V x)) μ :=
    (Complex.continuous_exp.measurable.comp (measurable_const.mul hD)).aestronglyMeasurable.smul
    (hW.aestronglyMeasurable.smul hV)
  apply (hexp.const_mul (a*momentFactor 1 (c/2)*Real.exp c)).mono' hm
  apply Filter.Eventually.of_forall
  intro x
  have hT : 0≤1+Θ x := by linarith [hΘ x]
  have he : (ζ*D x).re≤c/2*(1+Θ x) := by
    calc
      _ ≤ ‖ζ*D x‖ := Complex.re_le_norm _
      _ = ‖ζ‖*‖D x‖ := norm_mul _ _
      _ ≤ ‖ζ‖*(K*(1+Θ x)) := mul_le_mul_of_nonneg_left (hDbound x) (norm_nonneg _)
      _ = (‖ζ‖*K)*(1+Θ x) := by ring
      _ ≤ c/2*(1+Θ x) := mul_le_mul_of_nonneg_right hζ hT
  have hp := rpow_mul_exp_le (x := 1+Θ x) (p := 1) (a := c/2) (b := c/2)
    hT (by norm_num) (by positivity)
  simp only [Real.rpow_one,show c/2+c/2=c by ring] at hp
  rw [norm_smul,norm_smul,Complex.norm_exp]
  calc
    _ ≤ Real.exp (c/2*(1+Θ x))*(‖W x‖*(a*(1+Θ x))) :=
      mul_le_mul (Real.exp_le_exp.mpr he)
        (mul_le_mul_of_nonneg_left (hVbound x) (norm_nonneg _)) (by positivity) (by positivity)
    _ = (a*‖W x‖)*((1+Θ x)*Real.exp (c/2*(1+Θ x))) := by ring
    _ ≤ (a*‖W x‖)*(momentFactor 1 (c/2)*Real.exp (c*(1+Θ x))) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg ha (norm_nonneg _))
    _ = (a*momentFactor 1 (c/2)*Real.exp c)*(‖W x‖*Real.exp (c*Θ x)) := by
      rw [show c*(1+Θ x)=c+c*Θ x by ring,Real.exp_add]
      ring

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
/-- A genuine positive local rectangle is derived, not assumed. -/
theorem exists_weighted_affine_rectangle {W D : Ω → ℂ} {V : Ω → E} {Θ : Ω → ℝ}
    (hW : Measurable W) (hD : Measurable D) (hV : AEStronglyMeasurable V μ)
    (hΘ : ∀ x,0≤Θ x) {c K a : ℝ} (hc : 0<c) (hK : 0<K) (ha : 0≤a)
    (hDbound : ∀ x,‖D x‖≤K*(1+Θ x)) (hVbound : ∀ x,‖V x‖≤a*(1+Θ x))
    (hexp : Integrable (fun x => ‖W x‖*Real.exp (c*Θ x)) μ) :
    ∃ r : ℝ,0<r ∧ ∀ ε δ : Bool,
      Integrable (fun x => Complex.exp (exponentialRectangleVertex 0 r ε δ*D x) •
        (W x • V x)) μ := by
  refine ⟨c/(8*K),by positivity,?_⟩
  intro ε δ
  apply integrable_weighted_affine_exponential hW hD hV hΘ hc hK ha hDbound hVbound hexp
  calc
    _ ≤ (4*(c/(8*K)))*K := mul_le_mul_of_nonneg_right
      (norm_exponentialRectangleVertex_zero_le (by positivity) ε δ) hK.le
    _ = c/2 := by field_simp;ring

/-- Genuine complex differentiation at zero, with the actual weighted derivative integral. -/
theorem hasDerivAt_weighted_affine_zero {W D : Ω → ℂ} {V : Ω → E} {Θ : Ω → ℝ}
    (hW : Measurable W) (hD : Measurable D) (hV : AEStronglyMeasurable V μ)
    (hΘ : ∀ x,0≤Θ x) {c K a : ℝ} (hc : 0<c) (hK : 0<K) (ha : 0≤a)
    (hDbound : ∀ x,‖D x‖≤K*(1+Θ x)) (hVbound : ∀ x,‖V x‖≤a*(1+Θ x))
    (hexp : Integrable (fun x => ‖W x‖*Real.exp (c*Θ x)) μ) :
    Integrable (fun x => D x • (W x • V x)) μ ∧
      HasDerivAt (fun ζ : ℂ => ∫ x, Complex.exp (ζ*D x) • (W x • V x) ∂μ)
        (∫ x, D x • (W x • V x) ∂μ) 0 := by
  obtain ⟨r,hr,hv⟩ := exists_weighted_affine_rectangle hW hD hV hΘ hc hK ha hDbound hVbound hexp
  have hd := hasDerivAt_weightedExponentialIntegral_of_rectangle (θ := 0)
    (V := fun x => W x • V x) hD
    (hW.aestronglyMeasurable.smul hV) hr (by simpa using hr) hv
  have hf : weightedExponentialIntegral μ D (fun x => W x • V x)=
      (fun ζ : ℂ => ∫ x, Complex.exp (ζ*D x) • (W x • V x) ∂μ) := rfl
  rw [hf] at hd
  simpa only [zero_mul,Complex.exp_zero,mul_one] using hd

end SqrtDiffusion.Posterior
