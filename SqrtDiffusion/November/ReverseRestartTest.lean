import SqrtDiffusion.Diffusion.ReverseCutLaw
import SqrtDiffusion.Diffusion.BrownianHistoryFiltration

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

/-- An integrable suffix observable whose restarted expectation vanishes from every
point has zero integral on every event in the original labelled Brownian past. -/
theorem reverse_restart_setIntegral_zero (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a b : ℝ} (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (x : H → E) (hx : Measurable x) (s : Icc a b) (G : VectorPath s.val b ι → ℝ) (hG : Measurable G)
    (hzero : ∀ z : E, (∫ w, G (reverseSolutionPath π₀ hD hm hη s.2.2 (z,w)) ∂vectorPathLaw s.2.2 ι)=0) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Y := fun p : H × VectorPath a b ι ↦ G (forcingRestriction s.2.1 le_rfl
      (reverseSolutionPath π₀ hD hm hη hab (x p.1,p.2)))
    Integrable Y P → ∀ A : Set (H × VectorPath a b ι), MeasurableSet[brownianHistoryFiltration hab s] A →
      ∫ ω in A, Y ω ∂P = 0 := by
  intro P Y hi A hA
  obtain ⟨B,hB,rfl⟩ := hA
  let K := μ.prod (vectorPathLaw s.2.1 ι)
  let N := vectorPathLaw s.2.2 ι
  let cut := fun p : H × VectorPath a b ι ↦ (prefixObservation s p,vectorFuture s.2.1 s.2.2 p.2)
  have mc : Measurable cut := (measurable_prefixObservation s).prodMk ((measurable_vectorFuture s.2.1 s.2.2).comp measurable_snd)
  have law : P.map cut = K.prod N := reverseBrownianHistory_cut s.2.1 s.2.2 μ
  let z := fun r : H × VectorPath a s.val ι ↦ reverseSolutionPath π₀ hD hm hη s.2.1 (x r.1,r.2) ⟨s.val,s.2.1,le_rfl⟩
  have mz : Measurable z := (ContinuousMap.measurable_eval _).comp ((measurable_reverseSolutionPath π₀ hD hm hη s.2.1).comp
    ((hx.comp measurable_fst).prodMk measurable_snd))
  let U := fun p : (H × VectorPath a s.val ι) × VectorPath s.val b ι ↦
    G (reverseSolutionPath π₀ hD hm hη s.2.2 (z p.1,p.2))
  have mU : Measurable U := hG.comp ((measurable_reverseSolutionPath π₀ hD hm hη s.2.2).comp
    ((mz.comp measurable_fst).prodMk measurable_snd))
  have eq : Y = U ∘ cut := by
    funext p
    exact congrArg G (reverseSolutionPath_future π₀ hD hm hη s.2.1 s.2.2 (x p.1) p.2)
  let M := (Prod.fst ⁻¹' B).indicator U
  have mB : MeasurableSet (Prod.fst ⁻¹' B : Set ((H × VectorPath a s.val ι) × VectorPath s.val b ι)) := hB.preimage measurable_fst
  have mM : Measurable M := mU.indicator mB
  have iU : Integrable U (K.prod N) := by
    rw [←law,integrable_map_measure mU.aestronglyMeasurable mc.aemeasurable,←eq]
    exact hi
  rw [←integral_indicator (hB.preimage (measurable_prefixObservation s))]
  change (∫ ω, ((prefixObservation s ⁻¹' B).indicator Y) ω ∂P)=0
  have e : (prefixObservation s ⁻¹' B).indicator Y = M ∘ cut := by
    funext p
    by_cases h : prefixObservation s p ∈ B
    · exact (indicator_of_mem (show p ∈ prefixObservation s ⁻¹' B from h) Y).trans ((congrFun eq p).trans (indicator_of_mem (show cut p ∈ Prod.fst ⁻¹' B from h) U).symm)
    · exact (indicator_of_notMem (show p ∉ prefixObservation s ⁻¹' B from h) Y).trans (indicator_of_notMem (show cut p ∉ Prod.fst ⁻¹' B from h) U).symm
  rw [e]
  change (∫ p, M (cut p) ∂P)=0
  rw [←integral_map mc.aemeasurable mM.aestronglyMeasurable,law,integral_prod M (iU.indicator mB)]
  apply integral_eq_zero_of_ae
  filter_upwards with r
  change (∫ n, M (r,n) ∂N) = (0:ℝ)
  by_cases hr : r ∈ B
  · simpa only [M,Set.indicator,mem_preimage,hr,ite_true,U,N] using hzero (z r)
  · simp only [M,Set.indicator,mem_preimage,hr,ite_false,integral_zero]

end SqrtDiffusion.November
