import SqrtDiffusion.CurrentUpper.ClippingControl

/-! The other two literal clipping conclusions use the same constructed
reference and the same actual clipped and perturbed laws. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Corrector.November

theorem ClippingControl.event {ι Ω ΩC : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace ΩC]
    {h eta R p : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
    {b g learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {μ : Measure Ω} {B Z : Ω → VectorPath 0 h ι}
    (A : ClippingControl (eta:=eta) hh x R p b g learned F μ B Z)
    {FC : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩC)}
    {μC : Measure ΩC} {BC ZC : ΩC → VectorPath 0 h ι}
    (hC : IsWeakAdditiveSolution hh eta x (driftPlus b (clipField R learned)) FC μC BC ZC)
    (E : Set (VectorPath 0 h ι)) (hE : MeasurableSet E) :
    (μC.map ZC).real E≤Real.sqrt (2*(μ.map Z).real E) :=
  weakClipped_path_event_sqrt A.etaPos A.referenceWeak A.referenceBorel A.referenceLocal
    (clipField R learned) (measurable_radialClip measurable_const A.learnedBorel)
    R A.radiusPos.le (fun _ _ => norm_radialClip_le A.radiusPos.le _) hC A.densityEnergy E hE

theorem ClippingControl.exact_law {ι Ω ΩP ΩT : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace ΩP] [MeasurableSpace ΩT]
    {h eta R p : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
    {b g learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {F : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {μ : Measure Ω} {B Z : Ω → VectorPath 0 h ι}
    (A : ClippingControl (eta:=eta) hh x R p b g learned F μ B Z)
    {FP : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩP)}
    {FT : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩT)}
    {μP : Measure ΩP} {μT : Measure ΩT}
    {BP ZP : ΩP → VectorPath 0 h ι} {BT ZT : ΩT → VectorPath 0 h ι}
    (hP : IsWeakAdditiveSolution hh eta x (clippingPerturbedDrift R b g learned) FP μP BP ZP)
    (hT : IsWeakAdditiveSolution hh eta x (driftPlus b g) FT μT BT ZT)
    (hExact : learned=g) : μP.map ZP=μT.map ZT :=
  clipping_exact_pathLaw A.etaPos R b g learned A.referenceBorel A.residualBorel
    (locallyBounded_add A.referenceLocal A.residualLocal) hP hT hExact

end SqrtDiffusion.CurrentUpper
