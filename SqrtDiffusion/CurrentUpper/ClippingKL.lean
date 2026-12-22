import SqrtDiffusion.CurrentUpper.ClippingAlgebra
import SqrtDiffusion.CurrentUpper.ClippingPathMoment

/-! Sharp KL comparison of the actual approximate clipped law with the
reverse law carrying exactly the bounded clipping difference V. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Corrector.November
open scoped ENNReal

set_option maxHeartbeats 1800000 in
theorem weakClipped_trueOverflow_KL {ι ΩG ΩC ΩP : Type*} [Fintype ι]
    [MeasurableSpace ΩG] [MeasurableSpace ΩC] [MeasurableSpace ΩP]
    {h eta : ℝ} (hh : 0≤h) (heta : 0<eta) (x : EuclideanSpace ℝ ι)
    {FG : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩG)}
    {FC : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩC)}
    {FP : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩP)}
    {μG : Measure ΩG} {μC : Measure ΩC} {μP : Measure ΩP}
    {BG ZG : ΩG → VectorPath 0 h ι} {BC ZC : ΩC → VectorPath 0 h ι}
    {BP ZP : ΩP → VectorPath 0 h ι}
    (R : ℝ) (hR : 0≤R) (b g learned : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hb : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => b p.1 p.2))
    (hg : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => g p.1 p.2))
    (hl : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => learned p.1 p.2))
    (hbLocal : IsLocallyBoundedDrift h b) (htrueLocal : IsLocallyBoundedDrift h (driftPlus b g))
    (hG : IsWeakAdditiveSolution hh eta x b FG μG BG ZG)
    (hC : IsWeakAdditiveSolution hh eta x (driftPlus b (clipField R learned)) FC μC BC ZC)
    (hP : IsWeakAdditiveSolution hh eta x (clippingPerturbedDrift R b g learned) FP μP BP ZP)
    (hcap : h*R^2/(2*eta)≤Real.log 2)
    (hMom : MemLp (exactClippingOverflow 1 R b g) 2 (μG.map ZG)) :
    klDiv (μC.map ZC) (μP.map ZP)≤ENNReal.ofReal ((1/(4*eta))*
      Real.sqrt (2*(∫ w,(exactClippingOverflow 1 R b g w)^2 ∂μG.map ZG))) := by
  let ψ:=exactClippingOverflow (h:=h) 1 R b g
  have hψ:=exactClippingOverflow_measurable (η:=1) (R:=R) b g hb hg
  have hψ0 (w : VectorPath 0 h ι) : 0≤ψ w:=by
    dsimp only [ψ,exactClippingOverflow]
    exact mul_nonneg (by positivity) (pathDriftEnergyReal_nonneg _ _ _)
  have hclip : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => clipField R learned p.1 p.2):=
    measurable_radialClip measurable_const hl
  have hclipg : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => clipField R g p.1 p.2):=
    measurable_radialClip measurable_const hg
  have hV : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => clippingExtraDrift R g learned p.1 p.2):=
    hclip.sub hclipg
  have hclBound (t : Icc (0:ℝ) h) (y : EuclideanSpace ℝ ι) : ‖clipField R learned t y‖≤R:=norm_radialClip_le hR _
  have hshift:=weakClipped_path_moment_sqrt heta hG hb hbLocal (clipField R learned) hclip R hR hclBound
    hC hcap ψ hψ hψ0 hMom
  have henergy : pathDriftEnergyReal (h:=h) (driftPlus b (clipField R learned))
      (clippingPerturbedDrift R b g learned)=ψ :=
    funext (clipping_energy_eq_trueOverflow R b g learned)
  have hPmeas : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι =>
      clippingPerturbedDrift R b g learned p.1 p.2):=(hb.add hg).add hV
  have hPlocal : IsLocallyBoundedDrift h (clippingPerturbedDrift R b g learned):=
    locallyBounded_add_bounded htrueLocal (clippingExtraDrift R g learned) (2*R) (by positivity)
      (fun t y => clippingExtraDrift_bound hR g learned t y)
  change pathDriftEnergyReal (h:=h) (fun t y => b t y+clipField R learned t y)
    (clippingPerturbedDrift R b g learned)=ψ at henergy
  have hiEnergy : Integrable (pathDriftEnergyReal (h:=h) (fun t y => b t y+clipField R learned t y)
      (clippingPerturbedDrift R b g learned)) (μC.map ZC) := by
    rw [henergy]
    exact hshift.1
  have hkl:=drift_comparison_weak_solutions_relativeBorel_finite_energy heta (hb.add hclip) hPmeas
    (locallyBounded_add_bounded hbLocal (clipField R learned) R hR hclBound) hPlocal hC hP
    hiEnergy
  rw [henergy] at hkl
  exact hkl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hshift.2 (by positivity)))

end SqrtDiffusion.CurrentUpper
