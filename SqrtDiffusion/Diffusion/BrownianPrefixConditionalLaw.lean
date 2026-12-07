import SqrtDiffusion.Algorithm.Execution.CorrectorSignedConditionalDensity
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda

private theorem conditional_zero_of_prefix_tests (s : Icc a b)
    (F : H × VectorPath a b ι → ℝ) (hmF : Measurable F) (hF : Integrable F Q)
    (htest : ∀ S : Set (H × VectorPath a s.val ι), MeasurableSet S →
      ∫ ω, S.indicator (fun _ => (1:ℝ)) (prefixObservation s ω) * F ω ∂Q = 0) :
    let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    ∀ᵐ z ∂(Q).map (prefixObservation s),
      (∫ p, F (z.1,p) ∂condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι)
        (prefixObservation s) Q z) = 0 := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let X := prefixObservation (H := H) (ι := ι) s
  let κ := condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) X Q
  let J := fun z : (H × VectorPath a s.val ι) × VectorPath a b ι => F (z.1.1,z.2)
  have hX : Measurable X := measurable_prefixObservation s
  have hJ : Integrable J ((Q).map (fun ω => (X ω,ω.2))) := by
    apply (integrable_map_measure (hmF.comp (measurable_fst.fst.prodMk measurable_snd)).aestronglyMeasurable
      (hX.prodMk measurable_snd).aemeasurable).mpr
    simpa only [Function.comp_def,X,prefixObservation,Prod.eta] using hF
  have hi := hJ.integral_condDistrib_map hX.aemeasurable measurable_snd.aemeasurable
  have he : ((Q).map X) ⊗ₘ κ = (Q).map (fun ω => (X ω,ω.2)) :=
    compProd_map_condDistrib hX.aemeasurable measurable_snd.aemeasurable
  apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro S hS _
  have h := Measure.setIntegral_compProd (κ := κ) hS MeasurableSet.univ
    (show IntegrableOn J (S ×ˢ univ) (((Q).map X) ⊗ₘ κ) by rw [he];exact hJ.integrableOn)
  simp only [Measure.restrict_univ] at h
  rw [← h]
  rw [← integral_indicator (hS.prod MeasurableSet.univ),he]
  rw [integral_map (hX.prodMk measurable_snd).aemeasurable
    (hJ.indicator (hS.prod MeasurableSet.univ)).aestronglyMeasurable]
  have hz := htest S hS
  convert hz using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    change (S ×ˢ univ).indicator J (X ω,ω.2) = S.indicator (fun _ => (1:ℝ)) (X ω)*F ω
    by_cases hs : X ω ∈ S
    · simp only [Set.indicator,Set.mem_prod,Set.mem_univ,and_true,hs,ite_true,one_mul]
      rfl
    · simp only [Set.indicator,Set.mem_prod,Set.mem_univ,and_true,hs,ite_false,zero_mul]

/-- Genuine fixed-test Duhamel identity conditional on the entire original raw prefix. -/
theorem brownianEndpointTiltedMeasure_prefix_conditional_duhamel
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (sigma : ℝ) (s t : Icc a b) (hst : s ≤ t) :
    let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    ∀ᵐ z ∂(Q).map (prefixObservation s), (∫ p : VectorPath a b ι,
      (f (sigma • p t) - Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • p s)) -
      (∫ u, ∫ g,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u (z.1,p) +
          Real.sqrt (2*((sigma^2/2)*(t.val-u))) • g)
          (brownianTiltedDriftOnTime Theta sigma lambda u (z.1,p)) ∂stdGaussian (EuclideanSpace ℝ ι) ∂volume.restrict (Icc s.val t.val))
      ∂condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z) = 0 := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let T := volume.restrict (Icc s.val t.val)
  let G := stdGaussian (EuclideanSpace ℝ ι)
  let J := fun (u : ℝ) (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) =>
    fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω +
      Real.sqrt (2*((sigma^2/2)*(t.val-u))) • g) (brownianTiltedDriftOnTime Theta sigma lambda u ω)
  let R := fun ω : H × VectorPath a b ι =>
    (f (sigma • brownianValue t ω) - Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) -
      (∫ u, ∫ g, J u ω g ∂G ∂T)
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hmJ : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι => J p.1.1 p.1.2 p.2) := by
    have hz : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
        brownianScaledExtendedValue hab sigma p.1.1 p.1.2 + Real.sqrt (2*((sigma^2/2)*(t.val-p.1.1))) • p.2) :=
      ((measurable_brownianScaledExtendedValue hab sigma).comp measurable_fst).add
        ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.mul
          (measurable_const.sub measurable_fst.fst)))).smul measurable_snd)
    have hd : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
        brownianTiltedDriftOnTime Theta sigma lambda p.1.1 p.1.2) :=
      (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp measurable_fst
    have he : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι => p.1 p.2) := by fun_prop
    exact he.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hz).prodMk hd)
  have hbJ (u : ℝ) (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) :
      ‖J u ω g‖ ≤ C1*(|sigma*lambda| *K) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (b1 _)
      (brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma u ω) (norm_nonneg _) h1)
  have hiJ : Integrable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι => J p.1.1 p.1.2 p.2)
      ((T.prod Q).prod G) := (integrable_const _).mono' hmJ.aestronglyMeasurable (Eventually.of_forall (fun p => hbJ p.1.1 p.1.2 p.2))
  have hiF : Integrable (fun ω => f (sigma • brownianValue t ω)) Q :=
    Channel.integrable_compactTest_comp hf hc (((ContinuousMap.measurable_eval t).comp measurable_snd).const_smul sigma)
  have hiHeat : Integrable (fun ω => Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) Q := by
    have hi : Integrable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
        f (sigma • brownianValue s p.1 + Real.sqrt (2*((sigma^2/2)*(t.val-s.val))) • p.2)) ((Q).prod G) :=
      (integrable_const C0).mono' (hf.continuous.measurable.comp
        ((((ContinuousMap.measurable_eval s).comp measurable_fst.snd).const_smul sigma).add
          (measurable_snd.const_smul (Real.sqrt (2*((sigma^2/2)*(t.val-s.val))))))).aestronglyMeasurable (Eventually.of_forall (fun p => b0 _))
    exact hi.integral_prod_left
  have hiR : Integrable R Q := (hiF.sub hiHeat).sub hiJ.integral_prod_left.integral_prod_right
  have hmD : Measurable (fun ω => ∫ u, ∫ g, J u ω g ∂G ∂T) := by
    exact (hmJ.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hmHeat : Measurable (fun ω : H × VectorPath a b ι =>
      Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) := by
    have hm : Measurable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
      f (sigma • brownianValue s p.1 + Real.sqrt (2*((sigma^2/2)*(t.val-s.val))) • p.2)) :=
      hf.continuous.measurable.comp ((((ContinuousMap.measurable_eval s).comp measurable_fst.snd).const_smul sigma).add
        (measurable_snd.const_smul (Real.sqrt (2*((sigma^2/2)*(t.val-s.val))))))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hmR : Measurable R := ((hf.continuous.measurable.comp
    (((ContinuousMap.measurable_eval t).comp measurable_snd).const_smul sigma)).sub hmHeat).sub hmD
  apply conditional_zero_of_prefix_tests hab μ Theta hTheta hK hbound lambda s R hmR hiR
  intro S hS
  let w := fun ω : H × VectorPath a b ι => S.indicator (fun _ => (1:ℝ)) (prefixObservation s ω)
  have hw : Measurable[brownianHistoryFiltration hab s] w :=
    (measurable_const.indicator hS).comp (measurable_prefixObservation_at hab s)
  have hwm : Measurable w := hw.mono ((brownianHistoryFiltration hab).le s) le_rfl
  have hwb (ω : H × VectorPath a b ι) : ‖w ω‖ ≤ 1 := by
    dsimp [w]
    by_cases hs : prefixObservation s ω ∈ S <;> simp [hs]
  have hwAE : ∀ᵐ ω ∂Q, ‖w ω‖ ≤ 1 := Eventually.of_forall hwb
  have hJw : Integrable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι => w p.1.2 * J p.1.1 p.1.2 p.2)
      ((T.prod Q).prod G) := hiJ.bdd_mul (hwm.comp measurable_fst.snd).aestronglyMeasurable
        (Eventually.of_forall (fun p => hwb p.1.2))
  have hswap : (∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
      w p.1.2 * J p.1.1 p.1.2 p.2 ∂((T.prod Q).prod G)) = ∫ ω, w ω * (∫ u, ∫ g, J u ω g ∂G ∂T) ∂Q := by
    rw [integral_prod _ hJw]
    have he := integral_integral_swap (f := fun u ω => ∫ g, w ω * J u ω g ∂G) hJw.integral_prod_left
    rw [integral_prod _ hJw.integral_prod_left,he]
    simp_rw [integral_const_mul]
  have hd := brownianEndpointTiltedMeasure_weighted_duhamel_product hab μ Theta hTheta hK hbound lambda hf hc sigma s t hst w hw (by norm_num : (0:ℝ) ≤ 1) hwb
  change (∫ ω, w ω * f (sigma • brownianValue t ω) ∂Q) -
    (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω) ∂Q) =
    ∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι, w p.1.2 * J p.1.1 p.1.2 p.2 ∂((T.prod Q).prod G) at hd
  rw [hswap] at hd
  change (∫ ω, w ω * R ω ∂Q) = 0
  have he (ω : H × VectorPath a b ι) : w ω * R ω =
      (w ω * f (sigma • brownianValue t ω) -
       w ω * Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) -
       w ω * (∫ u, ∫ g, J u ω g ∂G ∂T) := by dsimp [R]; ring
  simp_rw [he]
  have hiDiff : Integrable (fun ω => w ω * f (sigma • brownianValue t ω) -
      w ω * Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) Q :=
    (hiF.bdd_mul hwm.aestronglyMeasurable hwAE).sub (hiHeat.bdd_mul hwm.aestronglyMeasurable hwAE)
  have hiDrift : Integrable (fun ω => w ω * (∫ u, ∫ g, J u ω g ∂G ∂T)) Q :=
    hiJ.integral_prod_left.integral_prod_right.bdd_mul hwm.aestronglyMeasurable hwAE
  rw [integral_sub hiDiff hiDrift,
    integral_sub (hiF.bdd_mul hwm.aestronglyMeasurable hwAE) (hiHeat.bdd_mul hwm.aestronglyMeasurable hwAE),hd,sub_self]

/-- The actual conditional raw path retains every value in the observed prefix. -/
theorem brownianEndpointTiltedMeasure_conditional_prefix_support (s : Icc a b) :
    let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    ∀ᵐ z ∂(Q).map (prefixObservation s),
      ∀ᵐ p ∂condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z,
        vectorPast s.property.2 p = z.2 := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let X := prefixObservation (H := H) (ι := ι) s
  let κ := condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) X Q
  have hm : MeasurableSet {z : (H × VectorPath a s.val ι) × VectorPath a b ι |
      vectorPast s.property.2 z.2 = z.1.2} :=
    measurableSet_eq_fun ((measurable_vectorPast s.property.2).comp measurable_snd) measurable_fst.snd
  have he : ((Q).map X) ⊗ₘ κ = (Q).map (fun ω => (X ω,ω.2)) :=
    compProd_map_condDistrib (measurable_prefixObservation s).aemeasurable measurable_snd.aemeasurable
  apply (Measure.ae_compProd_iff hm).mp
  rw [he]
  apply (ae_map_iff ((measurable_prefixObservation s).prodMk measurable_snd).aemeasurable hm).mpr
  exact Eventually.of_forall fun _ => rfl
end SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "Y" => brownianScaledExtendedValue hab sigma
local notation "D" => brownianTiltedDriftOnTime Theta sigma lambda
local notation "R" => boundedDuhamelResidual hab Theta lambda sigma
include hTheta hK hbound in
private theorem prefix_integrable_gradient {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (ω : H × VectorPath a b ι) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ ι =>
      fderiv ℝ f (Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(t.val-p.1))) • p.2) (D p.1 ω))
      ((volume.restrict (Icc s.val t.val)).prod G) := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hz : Measurable (fun p : ℝ × EuclideanSpace ℝ ι =>
      Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(t.val-p.1))) • p.2) :=
    (((continuous_brownianScaledExtendedValue hab sigma ω).measurable).comp measurable_fst).add
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.mul
        (measurable_const.sub measurable_fst)))).smul measurable_snd)
  have hd : Measurable (fun p : ℝ × EuclideanSpace ℝ ι => D p.1 ω) :=
    (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp (measurable_fst.prodMk measurable_const)
  have he : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι => p.1 p.2) := by fun_prop
  apply (integrable_const (C1*(|sigma*lambda| * K))).mono'
    (he.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hz).prodMk hd)).aestronglyMeasurable
  exact Eventually.of_forall (fun p => (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (b1 _) (brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma p.1 ω) (norm_nonneg _) h1))

 theorem integrable_prefix_boundedDuhamelResidual {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (hst : s ≤ t) (z : H × VectorPath a s.val ι) :
    Integrable (fun p => R f s t (z.1,p)) ((condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z)) := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hz (ω : H × VectorPath a b ι) : R (fun _ => 0) s t ω = 0 := by
    simp [boundedDuhamelResidual,Channel.heatCompactTest,Channel.gaussianScaleCompactTest]
  have hb (ω : H × VectorPath a b ι) := boundedDuhamelResidual_sub_norm_le hab Theta hTheta hK hbound lambda sigma hf hc
    (contDiff_const (c := (0:ℝ))) (HasCompactSupport.zero : HasCompactSupport (fun _ : EuclideanSpace ℝ ι => (0:ℝ)))
    s t hst h0 h1 (fun x => by simpa using b0 x) (fun x => by simpa using b1 x) ω
  apply (integrable_const (2*C0+(t.val-s.val)*(C1*(|sigma*lambda| *K)))).mono'
    ((measurable_boundedDuhamelResidual hab Theta hTheta lambda sigma hf s t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall (fun p => by simpa only [hz,sub_zero,Function.comp_apply,id_eq] using hb (z.1,p))

 theorem prefix_boundedDuhamelResidual_eq_zero {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (hst : s ≤ t) :
    ∀ᵐ z ∂(Q).map (prefixObservation s), (∫ p, R f s t (z.1,p) ∂(condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z)) = 0 := by
  have h := brownianEndpointTiltedMeasure_prefix_conditional_duhamel hab μ Theta hTheta hK hbound lambda hf hc sigma s t hst
  filter_upwards [h] with z hz
  have he (ω : H × VectorPath a b ι) : R f s t ω =
      f (sigma • brownianValue t ω) - Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω) -
      (∫ u, ∫ g,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(t.val-u))) • g)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω) ∂G ∂volume.restrict (Icc s.val t.val)) := by
    exact integral_prod _ (prefix_integrable_gradient hab Theta hTheta hK hbound lambda sigma hf hc s t ω) |>.symm ▸ rfl
  simp_rw [he]
  exact hz

 theorem prefix_boundedDuhamelResidual_sub_norm_le {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (s t : Icc a b) (hst : s ≤ t) {e0 e1 : ℝ} (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (h0 : ∀ x, ‖f x-g x‖ ≤ e0) (h1 : ∀ x, ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ e1) (z : H × VectorPath a s.val ι) :
    ‖(∫ p, R f s t (z.1,p) ∂(condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z))-(∫ p, R g s t (z.1,p) ∂(condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z))‖ ≤
      2*e0+(t.val-s.val)*(e1*(|sigma*lambda| *K)) := by
  rw [← integral_sub (integrable_prefix_boundedDuhamelResidual hab μ Theta hTheta hK hbound lambda sigma hf hfc s t hst z)
    (integrable_prefix_boundedDuhamelResidual hab μ Theta hTheta hK hbound lambda sigma hg hgc s t hst z)]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := (condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z))
    (Eventually.of_forall (fun p => boundedDuhamelResidual_sub_norm_le hab Theta hTheta hK hbound lambda sigma hf hfc hg hgc s t hst he0 he1 h0 h1 (z.1,p)))

 theorem prefix_boundedDuhamelResidual_all_ball_tests (s t : Icc a b) (hst : s ≤ t) (N : ℕ) :
    ∀ᵐ z ∂(Q).map (prefixObservation s), ∀ f : Channel.BallCompactC2Test (ι := ι) N, (∫ p, R f.1 s t (z.1,p) ∂(condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z)) = 0 := by
  obtain ⟨S,hS,happrox⟩ := Channel.exists_countable_uniformC1_ballCompactC2Tests (ι := ι) N
  have hAE : ∀ᵐ z ∂(Q).map (prefixObservation s), ∀ g ∈ S, (∫ p, R g.1 s t (z.1,p) ∂(condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z)) = 0 :=
    (ae_ball_iff hS).mpr (fun g _ => prefix_boundedDuhamelResidual_eq_zero hab μ Theta hTheta hK hbound lambda sigma g.2.1 g.hasCompactSupport s t hst)
  filter_upwards [hAE] with z hz
  intro f
  apply norm_eq_zero.mp
  apply le_antisymm ?_ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let C := 2+(t.val-s.val)*(|sigma*lambda| *K)
  have hdt : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨g,hg,h0,h1⟩ := happrox f (ε/C) (div_pos hε hC)
  have hb := prefix_boundedDuhamelResidual_sub_norm_le hab μ Theta hTheta hK hbound lambda sigma
    f.2.1 f.hasCompactSupport g.2.1 g.hasCompactSupport s t hst (div_pos hε hC).le (div_pos hε hC).le
    (fun x => (h0 x).le) (fun x => (h1 x).le) z
  rw [hz g hg,sub_zero] at hb
  have he : 2*(ε/C)+(t.val-s.val)*((ε/C)*(|sigma*lambda| *K)) = ε := by
    calc
      _ = (ε/C)*C := by dsimp [C]; ring
      _ = ε := div_mul_cancel₀ ε hC.ne'
  simpa only [he,zero_add] using hb

/-- One full-measure set works for every actual compact C2 test at these fixed
times. This does not yet assert a common exceptional set across all real times. -/
theorem prefix_boundedDuhamelResidual_all_tests (s t : Icc a b) (hst : s ≤ t) :
    ∀ᵐ z ∂(Q).map (prefixObservation s), ∀ f : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ p, R f s t (z.1,p) ∂(condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z)) = 0 := by
  have hAE : ∀ᵐ z ∂(Q).map (prefixObservation s), ∀ N : ℕ, ∀ f : Channel.BallCompactC2Test (ι := ι) N,
      (∫ p, R f.1 s t (z.1,p) ∂(condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z)) = 0 :=
    ae_all_iff.mpr (fun N => prefix_boundedDuhamelResidual_all_ball_tests hab μ Theta hTheta hK hbound lambda sigma s t hst N)
  filter_upwards [hAE] with z hz
  intro f hf hc
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall (0:EuclideanSpace ℝ ι)
  obtain ⟨N,hN⟩ := exists_nat_ge r
  exact hz N ⟨f,hf,hr.trans (Metric.closedBall_subset_closedBall hN)⟩

end SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "Y" => brownianScaledExtendedValue hab sigma
local notation "D" => brownianTiltedDriftOnTime Theta sigma lambda
local notation "R" => boundedDuhamelResidual hab Theta lambda sigma
 theorem continuous_prefix_boundedDuhamelResidual_times {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (r : Icc a b) (z : H × VectorPath a r.val ι) :
    Continuous (fun q : DuhamelTimePairs a b =>
      ∫ p, boundedDuhamelResidual hab Theta lambda sigma f q.val.1 q.val.2 (z.1,p) ∂(condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation r) Q z)) := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  let C := C1*(|sigma*lambda| * K)
  have hC : 0 ≤ C := mul_nonneg h1 (mul_nonneg (abs_nonneg _) hK)
  have hz0 (s t : Icc a b) (ω : H × VectorPath a b ι) :
      boundedDuhamelResidual hab Theta lambda sigma (fun _ => 0) s t ω = 0 := by
    simp [boundedDuhamelResidual,Channel.heatCompactTest,Channel.gaussianScaleCompactTest]
  apply continuous_of_dominated (bound := fun _ => 2*C0+(b-a)*C)
  · intro q
    exact ((measurable_boundedDuhamelResidual hab Theta hTheta lambda sigma hf q.val.1 q.val.2).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · intro q
    apply Eventually.of_forall
    intro p
    have hb := boundedDuhamelResidual_sub_norm_le hab Theta hTheta hK hbound lambda sigma hf hc
      (contDiff_const (c := (0:ℝ))) (HasCompactSupport.zero : HasCompactSupport (fun _ : EuclideanSpace ℝ ι => (0:ℝ)))
      q.val.1 q.val.2 q.property h0 h1 (fun x => by simpa using b0 x) (fun x => by simpa using b1 x) (z.1,p)
    simp only [hz0,sub_zero] at hb
    exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (sub_le_sub q.val.2.property.2 q.val.1.property.1) hC) _)
  · exact integrable_const _
  · exact Eventually.of_forall (fun p =>
      (continuous_boundedDuhamelResidual_times hab Theta hTheta hK hbound lambda sigma hf hc (z.1,p)).comp continuous_subtype_val)


/-- At a fixed deterministic cut, one good-prefix set works for all later times
and every compact C2 test. The full observed prefix is retained. -/
theorem prefix_boundedDuhamelResidual_all_future_tests (s : Icc a b) :
    ∀ᵐ z ∂(Q).map (prefixObservation s), ∀ t : Icc a b, s ≤ t →
      ∀ f : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ p, R f s t (z.1,p) ∂condDistrib
        (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z) = 0 := by
  let T := {t : Icc a b // s ≤ t}
  obtain ⟨S,hS,hDense⟩ := TopologicalSpace.exists_countable_dense T
  have hAE : ∀ᵐ z ∂(Q).map (prefixObservation s), ∀ t ∈ S,
      ∀ f : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ p, R f s t.val (z.1,p) ∂condDistrib
        (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z) = 0 := by
    apply (ae_ball_iff hS).mpr
    intro t _
    exact prefix_boundedDuhamelResidual_all_tests hab μ Theta hTheta hK hbound lambda sigma s t.val t.property
  filter_upwards [hAE] with z hz
  intro t hst f hf hc
  have hcont : Continuous (fun v : T => ∫ p, R f s v.val (z.1,p) ∂condDistrib
      (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z) :=
    (continuous_prefix_boundedDuhamelResidual_times hab μ Theta hTheta hK hbound lambda sigma hf hc s z).comp
      (show Continuous (fun v : T => (⟨(s,v.val),v.property⟩ : DuhamelTimePairs a b)) by fun_prop)
  exact hDense.induction (P := fun v : T => (∫ p, R f s v.val (z.1,p) ∂condDistrib
      (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z) = 0)
    (fun v hv => hz v hv f hf hc) (isClosed_eq hcont continuous_const) ⟨t,hst⟩
end SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "Y" => brownianScaledExtendedValue hab sigma
local notation "D" => brownianTiltedDriftOnTime Theta sigma lambda
local notation "R" => boundedDuhamelResidual hab Theta lambda sigma
/-- Conditional raw future increments under the actual tilt are equivalent to
the original Brownian path law. The exceptional prefix set is independent of evaluation time. -/
theorem brownianEndpointTiltedMeasure_prefix_future_equivalent (s : Icc a b) :
    ∀ᵐ z ∂(Q).map (prefixObservation s),
      let κ := condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z
      let ν := κ.map (vectorFuture s.property.1 s.property.2)
      ν ≪ vectorPathLaw s.property.2 ι ∧ vectorPathLaw s.property.2 ι ≪ ν := by
  let P := μ.prod (vectorPathLaw hab ι)
  let X := prefixObservation (H := H) (ι := ι) s
  let Fut := futureObservation (H := H) (ι := ι) s
  let ν0 := μ.prod (vectorPathLaw s.property.1 ι)
  let W := vectorPathLaw s.property.2 ι
  let κ := condDistrib Fut X Q
  have hX : Measurable X := measurable_prefixObservation s
  have hY : Measurable Fut := measurable_futureObservation s
  have he := brownianEndpointTiltedMeasure_equivalent hab μ Theta hTheta hK hbound lambda
  have hprefix : (Q).map X ≪ ν0 := by
    have h := he.1.map hX
    rwa [brownianHistory_prefix_law hab μ s] at h
  have hjoint : ((Q).map X) ⊗ₘ κ = (Q).map (fun ω => (X ω,Fut ω)) :=
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable
  have h1 : ((Q).map X) ⊗ₘ κ ≪ ν0 ⊗ₘ Kernel.const _ W := by
    rw [hjoint,Measure.compProd_const]
    have h := he.1.map (hX.prodMk hY)
    rwa [brownianHistory_factorization hab μ s] at h
  have h2 : ν0 ⊗ₘ Kernel.const _ W ≪ ((Q).map X) ⊗ₘ κ := by
    rw [hjoint,Measure.compProd_const]
    have h := he.2.map (hX.prodMk hY)
    rwa [brownianHistory_factorization hab μ s] at h
  have hcomp := condDistrib_comp (μ := Q) hX.aemeasurable (measurable_snd : Measurable (Prod.snd : H × VectorPath a b ι → _)).aemeasurable
    (measurable_vectorFuture s.property.1 s.property.2)
  filter_upwards [h1.kernel_of_compProd,hprefix.ae_le h2.kernel_of_compProd,hcomp] with z hz1 hz2 hz3
  rw [Kernel.map_apply _ (measurable_vectorFuture s.property.1 s.property.2)] at hz3
  change κ z = _ at hz3
  change _ ≪ W ∧ W ≪ _
  rw [← hz3]
  exact ⟨hz1,hz2⟩

/-- All future increment evaluation laws on a common good-prefix set, including
zero elapsed time and zero scale. -/
theorem brownianEndpointTiltedMeasure_prefix_increment_equivalent (s : Icc a b) :
    ∀ᵐ z ∂(Q).map (prefixObservation s), ∀ (t : Icc s.val b) (c : ℝ),
      let ν := (condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι)
        (prefixObservation s) Q z).map (fun p => c • vectorFuture s.property.1 s.property.2 p t)
      let γ := (stdGaussian (EuclideanSpace ℝ ι)).map (fun g => (c*Real.sqrt (t.val-s.val)) • g)
      ν ≪ γ ∧ γ ≪ ν := by
  filter_upwards [brownianEndpointTiltedMeasure_prefix_future_equivalent hab μ Theta hTheta hK hbound lambda s] with z hz
  intro t c
  have hm : Measurable (fun p : VectorPath s.val b ι => c • p t) :=
    (ContinuousMap.measurable_eval t).const_smul c
  have he := congrArg (Measure.map (fun x : EuclideanSpace ℝ ι => c • x))
    (vectorPathLaw_value s.property.2 t)
  rw [Measure.map_map (by fun_prop) (ContinuousMap.measurable_eval t),
    Measure.map_map (by fun_prop) (by fun_prop)] at he
  simp only [Function.comp_def,smul_smul] at he
  have h1 := hz.1.map hm
  have h2 := hz.2.map hm
  rw [Measure.map_map hm (measurable_vectorFuture s.property.1 s.property.2),he] at h1 h2
  exact ⟨h1,h2⟩

/-- Actual future increment laws have Lebesgue densities at every positive
elapsed time and nonzero scale, on one common good-prefix set. -/
theorem brownianEndpointTiltedMeasure_prefix_increment_absolutelyContinuous_volume (s : Icc a b) :
    ∀ᵐ z ∂(Q).map (prefixObservation s), ∀ (t : Icc s.val b), s.val < t.val →
      ∀ c : ℝ, c ≠ 0 →
      (condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι)
        (prefixObservation s) Q z).map (fun p => c • vectorFuture s.property.1 s.property.2 p t)
          ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
  filter_upwards [brownianEndpointTiltedMeasure_prefix_increment_equivalent hab μ Theta hTheta hK hbound lambda s] with z hz
  intro t ht c hc
  have hg : stdGaussian (EuclideanSpace ℝ ι) ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
    rw [Channel.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hscale : c*Real.sqrt (t.val-s.val) ≠ 0 :=
    mul_ne_zero hc (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne'
  have hm : Measurable (fun g : EuclideanSpace ℝ ι => (c*Real.sqrt (t.val-s.val)) • g) := by fun_prop
  have hmap := hg.map hm
  rw [Measure.map_addHaar_smul volume hscale] at hmap
  exact ((hz t c).1.trans hmap).trans Measure.smul_absolutelyContinuous
end SqrtDiffusion.Diffusion
