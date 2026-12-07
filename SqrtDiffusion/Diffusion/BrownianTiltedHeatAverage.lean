import SqrtDiffusion.Diffusion.BrownianTiltedWeakGenerator
import SqrtDiffusion.Channel.CompactTestGaussian

/-! # Actual-Q weak generator averaged over genuine translated compact tests -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

private theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ ω, ‖f ω‖ ≤ C) : Integrable f P :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

private theorem laplacian_translate (f : EuclideanSpace ℝ ι → ℝ) (c x : EuclideanSpace ℝ ι) :
    Channel.compactTestLaplacian (fun z => f (z+c)) x = Channel.compactTestLaplacian f (x+c) := by
  have hd : fderiv ℝ (fun z => f (z+c)) = fun z => fderiv ℝ f (z+c) := funext (fun z => fderiv_comp_add_right c)
  simp only [← Channel.compactTest_hessian_trace,hd,fderiv_comp_add_right]

variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma r : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "Y" => brownianScaledExtendedValue hab sigma
local notation "D" => brownianTiltedDriftOnTime Theta sigma lambda
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

/-- A fixed Gaussian heat average of compact tests obeys the actual generator
identity by translation and genuine Fubini. Compact support of f is retained;
no compact support of its Gaussian average is asserted. -/
theorem brownianEndpointTiltedMeasure_gaussian_average_generator (s t : Icc a b) (hst : s ≤ t) :
    (∫ ω, ∫ g, f (sigma • brownianValue t ω+Real.sqrt (2*r) • g) ∂G ∂Q) -
      (∫ ω, ∫ g, f (sigma • brownianValue s ω+Real.sqrt (2*r) • g) ∂G ∂Q) =
      ∫ u in s.val..t.val, ∫ ω, ∫ g,
        fderiv ℝ f (Y u ω+Real.sqrt (2*r) • g) (D u ω) +
        (sigma^2/2)*Channel.compactTestLaplacian f (Y u ω+Real.sqrt (2*r) • g) ∂G ∂Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let T := volume.restrict (Icc s.val t.val)
  let F := fun (p : ℝ × (H × VectorPath a b ι)) (g : EuclideanSpace ℝ ι) =>
    fderiv ℝ f (Y p.1 p.2+Real.sqrt (2*r) • g) (D p.1 p.2) +
      (sigma^2/2)*Channel.compactTestLaplacian f (Y p.1 p.2+Real.sqrt (2*r) • g)
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hz : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
      Y p.1.1 p.1.2+Real.sqrt (2*r) • p.2) :=
    ((measurable_brownianScaledExtendedValue hab sigma).comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt (2*r)))
  have hd : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι => D p.1.1 p.1.2) :=
    (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp measurable_fst
  have hm : Measurable (Function.uncurry F) := by
    have he : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι => p.1 p.2) := by fun_prop
    exact (he.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hz).prodMk hd)).add
      (((Channel.continuous_compactTestLaplacian hf).measurable.comp hz).const_mul (sigma^2/2))
  let M := C1*(|sigma*lambda| *K)+(sigma^2/2)*(Fintype.card ι:ℝ)*C2
  have hb (p : ℝ × (H × VectorPath a b ι)) (g : EuclideanSpace ℝ ι) : ‖F p g‖ ≤ M := by
    have hg := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (Y p.1 p.2+Real.sqrt (2*r) • g)) (D p.1 p.2)).trans
      (mul_le_mul (b1 _) (brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma p.1 p.2) (norm_nonneg _) h1)
    have hl := (Channel.compactTestLaplacian_norm_le f (Y p.1 p.2+Real.sqrt (2*r) • g)).trans (mul_le_mul_of_nonneg_left (b2 _) (Nat.cast_nonneg _))
    apply (norm_add_le _ _).trans
    dsimp [M]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ sigma^2/2)]
    rw [Real.norm_eq_abs] at hg hl
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ sigma^2/2)]
  have hi : Integrable (Function.uncurry F) ((T.prod Q).prod G) := integrable_bounded hm (fun p => hb p.1 p.2)
  have hiF (g : EuclideanSpace ℝ ι) : Integrable (fun p => F p g) (T.prod Q) :=
    integrable_bounded hm.of_uncurry_right (fun p => hb p g)
  have hiEndpoint (u : Icc a b) : Integrable
      (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι => f (sigma • brownianValue u p.1+Real.sqrt (2*r) • p.2)) ((Q).prod G) :=
    integrable_bounded (hf.continuous.measurable.comp
      ((((ContinuousMap.measurable_eval u).comp measurable_fst.snd).const_smul sigma).add (measurable_snd.const_smul (Real.sqrt (2*r)))))
      (fun p => b0 _)
  have he (g : EuclideanSpace ℝ ι) :
      (∫ ω, f (sigma • brownianValue t ω+Real.sqrt (2*r) • g) ∂Q) -
      (∫ ω, f (sigma • brownianValue s ω+Real.sqrt (2*r) • g) ∂Q) =
      ∫ p, F p g ∂T.prod Q := by
    have htest : ContDiff ℝ 2 (fun z => f (z+Real.sqrt (2*r) • g)) := hf.comp (contDiff_id.add contDiff_const)
    have hcompact : HasCompactSupport (fun z => f (z+Real.sqrt (2*r) • g)) := hc.comp_homeomorph (Homeomorph.addRight (Real.sqrt (2*r) • g))
    have hs := brownianEndpointTiltedMeasure_weak_generator hab μ Theta hTheta hK hbound lambda sigma
      htest hcompact s t hst
    simp only [fderiv_comp_add_right,laplacian_translate] at hs
    rw [integral_prod _ (hiF g)]
    simpa only [F,T,intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc] using hs
  conv_lhs =>
    lhs
    rw [integral_integral_swap (hiEndpoint t)]
  conv_lhs =>
    rhs
    rw [integral_integral_swap (hiEndpoint s)]
  rw [← integral_sub (hiEndpoint t).integral_prod_right (hiEndpoint s).integral_prod_right]
  simp_rw [he]
  rw [← integral_integral_swap hi]
  have houter : Integrable (fun p : ℝ × (H × VectorPath a b ι) => ∫ g, F p g ∂G) (T.prod Q) := hi.integral_prod_left
  rw [integral_prod _ houter]
  simp only [T,intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc,F]


/-- The heat parameter may tend to zero while the actual raw state moves.
The proof uses the original actual Q and a uniform compact-test bound. -/
theorem continuous_integral_tilted_remaining_heat (T : ℝ) :
    Continuous (fun u : ℝ => ∫ ω, ∫ g,
      f (Y u ω+Real.sqrt (2*(T-u)) • g) ∂G ∂Q) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C0,_,_,_,_,_,hb,_,_⟩ := Channel.compactTest_bounds hf hc
  have hm (u : ℝ) : Measurable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
      f (Y u p.1+Real.sqrt (2*(T-u)) • p.2)) :=
    hf.continuous.measurable.comp (((measurable_brownianScaledExtendedValue_fixed hab sigma u).comp measurable_fst).add
      (measurable_snd.const_smul (Real.sqrt (2*(T-u)))))
  have hi (u : ℝ) : Integrable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
      f (Y u p.1+Real.sqrt (2*(T-u)) • p.2)) ((Q).prod G) := integrable_bounded (hm u) (fun p => hb _)
  have he : Continuous (fun u : ℝ => ∫ p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι,
      f (Y u p.1+Real.sqrt (2*(T-u)) • p.2) ∂(Q).prod G) := by
    apply continuous_of_dominated (bound := fun _ => C0)
    · intro u; exact (hm u).aestronglyMeasurable
    · intro u; exact Eventually.of_forall (fun p => hb _)
    · exact integrable_const _
    · exact Eventually.of_forall (fun p => hf.continuous.comp
        ((continuous_brownianScaledExtendedValue hab sigma p.1).add
          ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul continuous_const)))
  simpa only [integral_prod _ (hi _)] using he

/-- The genuine terminal value of the moving-state heat average, approached
from nonnegative remaining times. No zero-variance derivative is assumed. -/
theorem tendsto_integral_tilted_remaining_heat (T : ℝ) :
    Tendsto (fun u : ℝ => ∫ ω, ∫ g,
      f (Y u ω+Real.sqrt (2*(T-u)) • g) ∂G ∂Q)
      (𝓝[≤] T) (𝓝 (∫ ω, f (Y T ω) ∂Q)) := by
  have he := (continuous_integral_tilted_remaining_heat hab μ Theta hTheta hK hbound lambda sigma hf hc T).continuousAt (x := T) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (a := T) (s := Iic T))
  simpa only [sub_self,mul_zero,Real.sqrt_zero,zero_smul,add_zero,integral_const,probReal_univ,one_smul] using he

end SqrtDiffusion.Diffusion
