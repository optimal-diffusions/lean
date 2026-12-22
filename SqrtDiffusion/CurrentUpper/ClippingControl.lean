import SqrtDiffusion.CurrentUpper.ClippingSharp
import SqrtDiffusion.CurrentUpper.ClippingEvent
import SqrtDiffusion.CurrentUpper.ClippingExactLaw

/-! Primitive, proved ingredients of the source clipping comparison. The
source theorem constructs this record; no clipping conclusion is a field. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Corrector.November
open scoped ENNReal

theorem locallyBounded_add {ι : Type*} [Fintype ι] {h : ℝ}
    {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g) :
    IsLocallyBoundedDrift h (fun t y => f t y+g t y) := by
  intro p
  obtain ⟨U,hU,hp,C,hC,hb⟩:=hf p
  obtain ⟨V,hV,hp',D,hD,hb'⟩:=hg p
  exact ⟨U∩V,hU.inter hV,⟨hp,hp'⟩,C+D,add_nonneg hC hD,
    fun q hq => (norm_add_le _ _).trans (add_le_add (hb q hq.1) (hb' q hq.2))⟩

structure ClippingControl {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {h eta : ℝ} (hh : 0≤h) (x : EuclideanSpace ℝ ι) (R p : ℝ)
    (b g learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω))
    (μ : Measure Ω) (B Z : Ω → VectorPath 0 h ι) : Prop where
  etaPos : 0<eta
  radiusPos : 0<R
  orderFour : 4≤p
  referenceWeak : IsWeakAdditiveSolution hh eta x b F μ B Z
  referenceBorel : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ ι => b q.1 q.2)
  residualBorel : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ ι => g q.1 q.2)
  learnedBorel : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ ι => learned q.1 q.2)
  referenceLocal : IsLocallyBoundedDrift h b
  residualLocal : IsLocallyBoundedDrift h g
  entropyEnergy : h*R^2/eta≤1
  densityEnergy : h*R^2/(2*eta)≤Real.log 2
  moment : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) h),
    MemLp (clippingPathNorm g t) (ENNReal.ofReal p) (μ.map Z) ∧
      lpNorm (clippingPathNorm g t) (ENNReal.ofReal p) (μ.map Z)≤R/16

theorem ClippingControl.sharp {ι Ω ΩC ΩP : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace ΩC] [MeasurableSpace ΩP]
    {h eta R p : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
    {b g learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {μ : Measure Ω} {B Z : Ω → VectorPath 0 h ι}
    (A : ClippingControl (eta:=eta) hh x R p b g learned F μ B Z)
    {FC : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩC)}
    {FP : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩP)}
    {μC : Measure ΩC} {μP : Measure ΩP}
    {BC ZC : ΩC → VectorPath 0 h ι} {BP ZP : ΩP → VectorPath 0 h ι}
    (hC : IsWeakAdditiveSolution hh eta x (driftPlus b (clipField R learned)) FC μC BC ZC)
    (hP : IsWeakAdditiveSolution hh eta x (clippingPerturbedDrift R b g learned) FP μP BP ZP) :
    let _ : IsProbabilityMeasure μC:=hC.brownian.probability
    let _ : IsProbabilityMeasure μP:=hP.brownian.probability
    let _ : IsProbabilityMeasure (μC.map ZC):=(Measure.isProbabilityMeasure_map_iff hC.measurable.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (μP.map ZP):=(Measure.isProbabilityMeasure_map_iff hP.measurable.aemeasurable).mpr inferInstance
    klDiv (μC.map ZC) (μP.map ZP)≤ENNReal.ofReal ((h*R^2/eta)*(4:ℝ)^(-p)) ∧
      SqrtDiffusion.totalVariationDistance (μC.map ZC) (μP.map ZP)≤(2:ℝ)^(-p) :=
  weakClipped_trueOverflow_sharp hh A.etaPos x R A.radiusPos b g learned A.referenceBorel A.residualBorel
    A.learnedBorel A.referenceLocal (locallyBounded_add A.referenceLocal A.residualLocal)
    A.referenceWeak hC hP A.densityEnergy A.orderFour A.entropyEnergy A.residualLocal A.moment

end SqrtDiffusion.CurrentUpper
