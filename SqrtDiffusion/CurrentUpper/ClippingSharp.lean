import SqrtDiffusion.CurrentUpper.ClippingKL
import SqrtDiffusion.CurrentUpper.ClippingPathOverflow
import SqrtDiffusion.CurrentUpper.ClippingScalar

/-! Sharp true-overflow KL and TV for the actual approximate-score clipped
and perturbed weak laws. Every pathwise integrability gate is derived. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Corrector.November
open scoped ENNReal

set_option maxHeartbeats 1800000 in
theorem weakClipped_trueOverflow_sharp {ι ΩG ΩC ΩP : Type*} [Fintype ι]
    [MeasurableSpace ΩG] [MeasurableSpace ΩC] [MeasurableSpace ΩP]
    {h eta : ℝ} (hh : 0≤h) (heta : 0<eta) (x : EuclideanSpace ℝ ι)
    {FG : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩG)}
    {FC : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩC)}
    {FP : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩP)}
    {μG : Measure ΩG} {μC : Measure ΩC} {μP : Measure ΩP}
    {BG ZG : ΩG → VectorPath 0 h ι} {BC ZC : ΩC → VectorPath 0 h ι}
    {BP ZP : ΩP → VectorPath 0 h ι}
    (R : ℝ) (hR : 0<R) (b g learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => b p.1 p.2))
    (hg : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => g p.1 p.2))
    (hl : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => learned p.1 p.2))
    (hbLocal : IsLocallyBoundedDrift h b) (htrueLocal : IsLocallyBoundedDrift h (driftPlus b g))
    (hG : IsWeakAdditiveSolution hh eta x b FG μG BG ZG)
    (hC : IsWeakAdditiveSolution hh eta x (driftPlus b (clipField R learned)) FC μC BC ZC)
    (hP : IsWeakAdditiveSolution hh eta x (clippingPerturbedDrift R b g learned) FP μP BP ZP)
    (hcap : h*R^2/(2*eta)≤Real.log 2)
    {p : ℝ} (hp : 4≤p) (hbudget : h*R^2/eta≤1) (hgLocal : IsLocallyBoundedDrift h g)
    (hMom : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) h),
      MemLp (clippingPathNorm g t) (ENNReal.ofReal p) (μG.map ZG) ∧
        lpNorm (clippingPathNorm g t) (ENNReal.ofReal p) (μG.map ZG)≤R/16) :
    let _ : IsProbabilityMeasure μC:=hC.brownian.probability
    let _ : IsProbabilityMeasure μP:=hP.brownian.probability
    let _ : IsProbabilityMeasure (μC.map ZC):=(Measure.isProbabilityMeasure_map_iff hC.measurable.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (μP.map ZP):=(Measure.isProbabilityMeasure_map_iff hP.measurable.aemeasurable).mpr inferInstance
    klDiv (μC.map ZC) (μP.map ZP)≤ENNReal.ofReal ((h*R^2/eta)*(4:ℝ)^(-p)) ∧
      SqrtDiffusion.totalVariationDistance (μC.map ZC) (μP.map ZP)≤(2:ℝ)^(-p) := by
  let : IsProbabilityMeasure μG:=hG.brownian.probability
  let : IsProbabilityMeasure μC:=hC.brownian.probability
  let : IsProbabilityMeasure μP:=hP.brownian.probability
  let : IsProbabilityMeasure (μG.map ZG):=(Measure.isProbabilityMeasure_map_iff hG.measurable.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μC.map ZC):=(Measure.isProbabilityMeasure_map_iff hC.measurable.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μP.map ZP):=(Measure.isProbabilityMeasure_map_iff hP.measurable.aemeasurable).mpr inferInstance
  let loss:=fun w : VectorPath 0 h ι => ∫ t in Icc (0:ℝ) h,(max (clippingPathNorm g t w-R) 0)^2
  have H:=clipping_path_overflow_secondMoment (μG.map ZG) hh hR hp g hg hgLocal hMom
  have heq : exactClippingOverflow (h:=h) 1 R b g=loss := by
    funext w
    rw [exactClippingOverflow_eq hh 1 R hR.le b g w]
    simp only [one_div,inv_one,one_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [forcingExtension_of_mem hh w ht]
    dsimp only [clippingPathNorm,intervalZero]
    rw [dite_eq_left ht]
  have hmem : MemLp (exactClippingOverflow (h:=h) 1 R b g) 2 (μG.map ZG):=by rw [heq]; exact H.1
  have hsquare : (∫ w,(exactClippingOverflow 1 R b g w)^2 ∂μG.map ZG)≤h^2*R^4*(16:ℝ)^(-p):=by
    rw [heq]
    exact H.2
  have hkl:=weakClipped_trueOverflow_KL hh heta x R hR.le b g learned hb hg hl hbLocal htrueLocal hG hC hP hcap hmem
  have hbound:=hkl.trans (ENNReal.ofReal_le_ofReal (clipping_KL_scalar hh heta hsquare))
  exact ⟨hbound,clipping_TV_of_KL (μC.map ZC) (μP.map ZP) heta hh hbudget hbound⟩

end SqrtDiffusion.CurrentUpper
