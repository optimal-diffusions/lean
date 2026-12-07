import SqrtDiffusion.Diffusion.CanonicalLocalBounds
import SqrtDiffusion.Diffusion.CanonicalStoppedContinuation

/-! Source-facing actual local weak laws. The original locally bounded Borel
weak equation supplies every stopped-agreement and exhaustion field; none is
assumed. The same actual stopped tilts also yield full uniqueness in law. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
open scoped Topology
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {h eta : ℝ} {hh : 0≤h}
variable {x : EuclideanSpace ℝ ι} {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}

/-- An arbitrary original locally bounded Borel weak solution supplies the
literal actual local solution-law predicate. Both stopped agreement and
nonexplosion are derived; the original source weak equation is the only
stochastic hypothesis. -/
theorem IsWeakAdditiveSolution.isLocalSolutionLaw
    (heta : 0<eta) (hfm : Measurable (Function.uncurry f)) (hf : IsLocallyBoundedDrift h f)
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    IsLocalSolutionLaw hh (Measure.dirac ())
      (fun n : ℕ => isStoppingTime_canonicalSpatialExit hh (by positivity : 0<(n : ℝ)+1))
      (isProgressive_canonicalDriftCoefficient hh eta x f hfm)
      (canonicalDriftLocalBound hh eta heta x f hf)
      (Q.map (fun omega => ((),normalizedWeakSolutionPath eta x X omega))) := by
  let Theta := canonicalDriftCoefficient (h := h) eta x f
  let hTheta := isProgressive_canonicalDriftCoefficient hh eta x f hfm
  let hi := integrable_canonicalDriftCoefficient hh eta x f hfm hf
  let lb := canonicalDriftLocalBound hh eta heta x f hf
  let Qc := Q.map (fun omega => ((),normalizedWeakSolutionPath eta x X omega))
  have hB : IsFilteredBrownianPath hh (brownianHistoryFiltration hh) Qc
      (fun omega => omega.2-progressiveDriftPath Theta hi omega) :=
    hsol.canonical_filteredBrownian hh eta heta x f hfm hf
  let : IsProbabilityMeasure Qc := hB.probability
  constructor
  · intro n A hA
    exact canonical_weakLaw_eq_stoppedTilt_on_event hh Theta hTheta hi
      (canonicalSpatialExit hh ((n : ℝ)+1))
      (isStoppingTime_canonicalSpatialExit hh (by positivity : 0<(n : ℝ)+1))
      (lb.K_nonneg n) (lb.norm_stopCoeff_le n) Qc hB A hA
  · exact tendsto_measure_canonicalSpatialExit_ne_top hh Qc

/-- Original locally bounded Borel additive weak solutions on arbitrary two
filtered spaces have identical full path laws. Actual bounded stopped tilts
and continuous-path exhaustion supply the uniqueness, with no prior uniqueness
or strong-representation hypothesis. -/
theorem IsWeakAdditiveSolution.uniqueness_in_law_locallyBounded
    (heta : 0<eta) (hfm : Measurable (Function.uncurry f)) (hf : IsLocallyBoundedDrift h f)
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X)
    {Ξ : Type*} [MeasurableSpace Ξ]
    {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
    {R : Measure Ξ} {C Y : Ξ → VectorPath 0 h ι}
    (hother : IsWeakAdditiveSolution hh eta x f G R C Y) : Q.map X=R.map Y := by
  let Qc := Q.map (fun omega => ((),normalizedWeakSolutionPath eta x X omega))
  let Rc := R.map (fun omega => ((),normalizedWeakSolutionPath eta x Y omega))
  let Theta := canonicalDriftCoefficient (h := h) eta x f
  let hTheta := isProgressive_canonicalDriftCoefficient hh eta x f hfm
  let lb := canonicalDriftLocalBound hh eta heta x f hf
  let hτ := fun n : ℕ => isStoppingTime_canonicalSpatialExit (H := Unit) (ι := ι) hh
    (by positivity : 0<(n : ℝ)+1)
  have hBQ := hsol.canonical_filteredBrownian hh eta heta x f hfm hf
  have hBR := hother.canonical_filteredBrownian hh eta heta x f hfm hf
  let : IsProbabilityMeasure Qc := hBQ.probability
  let : IsProbabilityMeasure Rc := hBR.probability
  have hlocalQ := hsol.isLocalSolutionLaw heta hfm hf
  have hlocalR := hother.isLocalSolutionLaw heta hfm hf
  have heq : Qc=Rc := by
    apply Measure.ext
    intro A hA
    let v : Unit × VectorPath 0 h ι → ℝ := A.indicator (fun _ => 1)
    have hv : Measurable v := measurable_const.indicator hA
    have hvb : ∀ omega,‖v omega‖≤1 := by
      intro omega
      by_cases homega : omega∈A <;> simp [v,homega]
    have hQ := tendsto_integral_stoppedTilt hh (Measure.dirac ()) hτ hTheta lb Qc hlocalQ v hv 1 hvb
    have hR := tendsto_integral_stoppedTilt hh (Measure.dirac ()) hτ hTheta lb Rc hlocalR v hv 1 hvb
    have hlim := tendsto_nhds_unique hQ hR
    have hreal : Qc.real A=Rc.real A := by simpa only [v,integral_indicator_const (1 : ℝ) hA,smul_eq_mul,mul_one] using hlim
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Qc A) (measure_ne_top Rc A)).mp hreal
  let Phi := fun omega : Unit × VectorPath 0 h ι => canonicalStatePath eta x omega.2
  have hm : Measurable Phi := measurable_const.add (measurable_snd.const_smul (Real.sqrt (2*eta)))
  have hQmap : Qc.map Phi=Q.map X := by
    rw [Measure.map_map hm (measurable_const.prodMk hsol.measurable_normalizedPath)]
    congr 1
    funext omega
    exact canonicalStatePath_normalized eta heta x X omega
  have hRmap : Rc.map Phi=R.map Y := by
    rw [Measure.map_map hm (measurable_const.prodMk hother.measurable_normalizedPath)]
    congr 1
    funext omega
    exact canonicalStatePath_normalized eta heta x Y omega
  rw [← hQmap,← hRmap,heq]

end SqrtDiffusion.Diffusion
