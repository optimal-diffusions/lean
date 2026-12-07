import SqrtDiffusion.Legacy.Diffusion.ReverseDriftIncrement
import SqrtDiffusion.Legacy.Diffusion.ReverseBrownianContractions
import SqrtDiffusion.Channel.CompactTestTaylor

/-! # The actual finite-cell expectation identity before taking mesh limits -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]

private theorem integrable_hessian_apply_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : (EuclideanSpace ℝ ι) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {z v w : Ω → (EuclideanSpace ℝ ι)} (hz : Measurable z) (hv : MemLp v 2 P) (hw : MemLp w 2 P) :
    Integrable (fun ω => fderiv ℝ (fderiv ℝ f) (z ω) (v ω) (w ω)) P := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hA := ((Channel.continuous_compactTest_hessian hf).measurable.comp hz).aestronglyMeasurable (μ := P)
  have he : Continuous (fun p : (((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ) × (EuclideanSpace ℝ ι)) × (EuclideanSpace ℝ ι) => p.1.1 p.1.2 p.2) := by fun_prop
  have hm := he.comp_aestronglyMeasurable ((hA.prodMk hv.aestronglyMeasurable).prodMk hw.aestronglyMeasurable)
  apply ((hv.norm.integrable_mul hw.norm).const_mul C₂).mono' hm
  filter_upwards [] with ω
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) (z ω) (v ω)‖*‖w ω‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) (z ω)‖*‖v ω‖)*‖w ω‖ := by
      gcongr
      exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
      change _≤C₂*(‖v ω‖*‖w ω‖)
      nlinarith [mul_le_mul_of_nonneg_right (b₂ (z ω)) (mul_nonneg (norm_nonneg (v ω)) (norm_nonneg (w ω)))]

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

def reverseTaylorCellError (f : (EuclideanSpace ℝ ι) → ℝ) (s t : Icc a b) (ω : H × VectorPath a b ι) : ℝ :=
  let z := reverseHistoryValue prior hD hm heta hab x s ω
  let d := reverseHistoryValue prior hD hm heta hab x t ω-z
  (1/2)*fderiv ℝ (fderiv ℝ f) z d d-
    eta*fderiv ℝ (fderiv ℝ f) z (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω)+
    Channel.compactTestTaylorRemainder f z d

omit [MeasurableSpace H] in
theorem reverseTaylorCell_identity (f : (EuclideanSpace ℝ ι) → ℝ) (s t : Icc a b) (ω : H × VectorPath a b ι) :
    f (reverseHistoryValue prior hD hm heta hab x t ω)-f (reverseHistoryValue prior hD hm heta hab x s ω)=
      fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω) (reverseDriftIncrement prior hD hm heta hab x s t ω)+
      fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω) (Real.sqrt (2*eta) • brownianVectorIncrement s t ω)+
      eta*fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
        (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω)+
      reverseTaylorCellError prior hD hm heta hab x f s t ω := by
  have hd := congrArg (fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω))
    (reverseHistoryValue_sub prior hD hm heta hab x s t ω)
  simp only [map_add] at hd
  dsimp only [reverseTaylorCellError,Channel.compactTestTaylorRemainder]
  rw [show reverseHistoryValue prior hD hm heta hab x s ω+
      (reverseHistoryValue prior hD hm heta hab x t ω-reverseHistoryValue prior hD hm heta hab x s ω)=
      reverseHistoryValue prior hD hm heta hab x t ω by abel]
  linarith

omit [MeasurableSpace H] in
theorem reverseTaylorCellError_expansion (f : EuclideanSpace ℝ ι → ℝ) (s t : Icc a b) (ω : H × VectorPath a b ι) :
    reverseTaylorCellError prior hD hm heta hab x f s t ω=
      (1/2)*fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
        (reverseDriftIncrement prior hD hm heta hab x s t ω) (reverseDriftIncrement prior hD hm heta hab x s t ω)+
      (Real.sqrt (2*eta)/2)*(fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
        (reverseDriftIncrement prior hD hm heta hab x s t ω) (brownianVectorIncrement s t ω)+
        fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
          (brownianVectorIncrement s t ω) (reverseDriftIncrement prior hD hm heta hab x s t ω))+
      Channel.compactTestTaylorRemainder f (reverseHistoryValue prior hD hm heta hab x s ω)
        (reverseHistoryValue prior hD hm heta hab x t ω-reverseHistoryValue prior hD hm heta hab x s ω) := by
  dsimp only [reverseTaylorCellError]
  rw [reverseHistoryValue_sub prior hD hm heta hab x s t ω]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  have he := congrArg (fun θ : ℝ => θ*fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
      (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω))
    (Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) heta))
  nlinarith [he]

variable (μ : Measure H) [IsProbabilityMeasure μ]
variable {f : (EuclideanSpace ℝ ι) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

theorem integrable_reverseTaylorCellError (hx : Measurable x) (hx2 : MemLp x 2 μ)
    {s t : Icc a b} (hst : s≤t) :
    Integrable (reverseTaylorCellError prior hD hm heta hab x f s t) (μ.prod (vectorPathLaw hab ι)) := by
  let Z := reverseHistoryValue prior hD hm heta hab x
  have hZ (r : Icc a b) : Measurable (Z r) :=
    (adapted_reverseHistoryValue prior hD hm heta hab x hx r).mono ((brownianHistoryFiltration hab).le r) (le_refl _)
  have hd := (memLp_reverseHistoryValue_two prior hD hm heta hab x μ hx hx2 t).sub
    (memLp_reverseHistoryValue_two prior hD hm heta hab x μ hx hx2 s)
  have hQ := integrable_hessian_apply_two hf hc (hZ s) hd hd
  have hB := (reverseHistory_hessian_brownian_increment prior hD hm heta hab x μ hf hc hx hst).1
  obtain ⟨K,hK,hbound⟩ := Channel.compactTestTaylorRemainder_global_bound hf hc
  have hR : Integrable (fun ω : H × VectorPath a b ι =>
      Channel.compactTestTaylorRemainder f (Z s ω) (Z t ω-Z s ω)) (μ.prod (vectorPathLaw hab ι)) := by
    have hmeas := (Channel.continuous_compactTestTaylorRemainder hf).measurable.comp ((hZ s).prodMk ((hZ t).sub (hZ s)))
    apply ((hd.integrable_norm_pow (by norm_num : (2:ℕ)≠0)).const_mul K).mono' hmeas.aestronglyMeasurable
    filter_upwards [] with ω
    exact hbound (Z s ω) (Z t ω-Z s ω)
  convert ((hQ.const_mul (1/2:ℝ)).sub (hB.const_mul eta)).add hR using 1
  funext ω
  rfl

theorem integral_reverseTaylorCell (hx : Measurable x) (hx2 : MemLp x 2 μ)
    {s t : Icc a b} (hst : s≤t) :
    (∫ ω,f (reverseHistoryValue prior hD hm heta hab x t ω) ∂μ.prod (vectorPathLaw hab ι))-
      (∫ ω,f (reverseHistoryValue prior hD hm heta hab x s ω) ∂μ.prod (vectorPathLaw hab ι))=
      (∫ ω,fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω)
        (reverseDriftIncrement prior hD hm heta hab x s t ω) ∂μ.prod (vectorPathLaw hab ι))+
      eta*(t.val-s.val)*(∫ ω,Channel.compactTestLaplacian f (reverseHistoryValue prior hD hm heta hab x s ω)
        ∂μ.prod (vectorPathLaw hab ι))+
      (∫ ω,reverseTaylorCellError prior hD hm heta hab x f s t ω ∂μ.prod (vectorPathLaw hab ι)) := by
  have hZ (r : Icc a b) : Measurable (reverseHistoryValue prior hD hm heta hab x r) :=
    (adapted_reverseHistoryValue prior hD hm heta hab x hx r).mono ((brownianHistoryFiltration hab).le r) (le_refl _)
  have hfZ (r : Icc a b) := Channel.integrable_compactTest_comp (μ := μ.prod (vectorPathLaw hab ι)) hf hc (hZ r)
  have hA := Channel.integrable_compactTest_fderiv_apply hf hc (hZ s)
    ((memLp_reverseDriftIncrement_two prior hD hm heta hab x μ hx hx2 s t).integrable (by norm_num))
  have hB := reverseHistory_gradient_scaled_brownian_increment prior hD hm heta hab x μ hf hc hx hst
  have hQ := reverseHistory_hessian_brownian_increment prior hD hm heta hab x μ hf hc hx hst
  have hR := integrable_reverseTaylorCellError prior hD hm heta hab x μ hf hc hx hx2 hst
  rw [← integral_sub (hfZ t) (hfZ s)]
  have he := integral_congr_ae (μ := μ.prod (vectorPathLaw hab ι)) (Filter.Eventually.of_forall (reverseTaylorCell_identity prior hD hm heta hab x f s t))
  have hAB : Integrable (fun ω =>
      fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω) (reverseDriftIncrement prior hD hm heta hab x s t ω)+
      fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω) (Real.sqrt (2*eta) • brownianVectorIncrement s t ω))
      (μ.prod (vectorPathLaw hab ι)) := hA.add hB.1
  have hABQ : Integrable (fun ω =>
      fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω) (reverseDriftIncrement prior hD hm heta hab x s t ω)+
      fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x s ω) (Real.sqrt (2*eta) • brownianVectorIncrement s t ω)+
      eta*fderiv ℝ (fderiv ℝ f) (reverseHistoryValue prior hD hm heta hab x s ω)
        (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω))
      (μ.prod (vectorPathLaw hab ι)) := hAB.add (hQ.1.const_mul eta)
  rw [he,integral_add hABQ hR,integral_add hAB (hQ.1.const_mul eta),integral_add hA hB.1,
    hB.2,integral_const_mul,hQ.2]
  ring

end SqrtDiffusion.Diffusion
