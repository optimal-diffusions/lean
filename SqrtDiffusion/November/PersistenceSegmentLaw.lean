import SqrtDiffusion.Diffusion.ReverseCutLaw
import SqrtDiffusion.Channel.MomentDomination

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀] {D η a r v b : ℝ}
variable (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D)
variable (hη : 0 ≤ η)

/-- State marginal obtained by actually running the reverse diffusion from
the channel law at a through time r. -/
def visitStateLaw (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a r : ℝ}
    (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D)
    (hη : 0 ≤ η) (har : a ≤ r) : Measure E :=
  ((outputLaw π₀ a).prod (vectorPathLaw har ι)).map
    (fun p ↦ reverseSolutionPath π₀ hD hm hη har p ⟨r,har,le_rfl⟩)

instance visitStateLaw_probability (har : a ≤ r) : IsProbabilityMeasure (visitStateLaw π₀ hD hm hη har) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_reverseSolutionPath_eval π₀ hD hm hη har _).aemeasurable).mpr inferInstance

/-- Each state evaluation on the same full path has exactly the marginal
obtained by constructing its deterministic prefix. -/
theorem physical_visit_state_law (har : a ≤ r) (hrb : r ≤ b) :
    ((outputLaw π₀ a).prod (vectorPathLaw (har.trans hrb) ι)).map
      (fun p ↦ reverseSolutionPath π₀ hD hm hη (har.trans hrb) p ⟨r,har,hrb⟩) =
      visitStateLaw π₀ hD hm hη har := by
  let μ := (outputLaw π₀ a).prod (vectorPathLaw (har.trans hrb) ι)
  let trim := Prod.map (id : E → E) (vectorPast (ι := ι) (a := a) hrb)
  have mt : Measurable trim := measurable_id.prodMap (measurable_vectorPast hrb)
  have law : μ.map trim = (outputLaw π₀ a).prod (vectorPathLaw har ι) := by
    rw [show μ.map trim = _ from (Measure.map_prod_map _ _ measurable_id (measurable_vectorPast hrb)).symm,
      Measure.map_id]
    exact congrArg (fun ν : Measure (VectorPath a r ι) ↦ (outputLaw π₀ a).prod ν) (vectorPathLaw_prefix hrb har)
  unfold visitStateLaw
  rw [←law, Measure.map_map (measurable_reverseSolutionPath_eval π₀ hD hm hη har _) mt]
  congr 1
  funext p
  exact reverseSolutionPath_cut_value π₀ hD hm hη har hrb p.1 p.2

private theorem state_and_suffix (har : a ≤ r) (hrb : r ≤ b) :
    ((outputLaw π₀ a).prod (vectorPathLaw (har.trans hrb) ι)).map
      (fun p ↦
        let z := reverseSolutionPath π₀ hD hm hη (har.trans hrb) p
        (z ⟨r,har,hrb⟩, forcingRestriction har le_rfl z)) =
      visitStateLaw π₀ hD hm hη har ⊗ₘ reversePathKernel π₀ hD hm hη hrb := by
  let μ := outputLaw π₀ a
  let endPast := fun p : E × VectorPath a r ι ↦
    reverseSolutionPath π₀ hD hm hη har p ⟨r,har,le_rfl⟩
  have mend : Measurable endPast := measurable_reverseSolutionPath_eval π₀ hD hm hη har _
  let cut := fun p : E × VectorPath a b ι ↦
    ((p.1, vectorPast (a := a) hrb p.2), vectorFuture har hrb p.2)
  have mc : Measurable cut := (measurable_fst.prodMk ((measurable_vectorPast hrb).comp measurable_snd)).prodMk
    ((measurable_vectorFuture har hrb).comp measurable_snd)
  let input := Prod.map endPast (id : VectorPath r b ι → _)
  have mi : Measurable input := mend.prodMap measurable_id
  have hInputs : ((μ.prod (vectorPathLaw (har.trans hrb) ι)).map cut).map input =
      (visitStateLaw π₀ hD hm hη har).prod (vectorPathLaw hrb ι) := by
    rw [show (μ.prod (vectorPathLaw (har.trans hrb) ι)).map cut = _ from reverseBrownianHistory_cut har hrb μ]
    rw [show input = Prod.map endPast id from rfl, ← Measure.map_prod_map _ _ mend measurable_id,
      Measure.map_id]
    rfl
  let restart := reverseHistoryRun π₀ hD hm hη hrb (id : E → E)
  have ms : Measurable restart := measurable_reverseHistoryRun π₀ hD hm hη hrb _ measurable_id
  calc
    _ = ((((μ.prod (vectorPathLaw (har.trans hrb) ι)).map cut).map input).map restart) := by
      rw [Measure.map_map ms mi, Measure.map_map (ms.comp mi) mc]
      congr 1
      funext p
      exact Prod.ext (reverseSolutionPath_cut_value π₀ hD hm hη har hrb p.1 p.2)
        (reverseSolutionPath_future π₀ hD hm hη har hrb p.1 p.2)
    _ = reverseHistoryLaw π₀ hD hm hη hrb (visitStateLaw π₀ hD hm hη har) id := by rw [hInputs]; rfl
    _ = _ := by simpa using reverseHistoryLaw_eq_compProd π₀ hD hm hη hrb (visitStateLaw π₀ hD hm hη har) id measurable_id

/-- The actual state at r and the entire exact segment on [r,v], inside one
fixed reverse path on [a,b]. Its first marginal is the law of the actual prefix. -/
theorem physical_persistence_segment_law (har : a ≤ r) (hrv : r ≤ v) (hvb : v ≤ b) :
    let hab := (har.trans hrv).trans hvb
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    P.map (fun p ↦
      let z := reverseSolutionPath π₀ hD hm hη hab p
      (z ⟨r,har,hrv.trans hvb⟩, forcingRestriction har hvb z)) =
      visitStateLaw π₀ hD hm hη har ⊗ₘ reversePathKernel π₀ hD hm hη hrv := by
  intro hab P
  let hav := har.trans hrv
  let trim := Prod.map (id : E → E) (vectorPast (ι := ι) (a := a) hvb)
  have mt : Measurable trim := measurable_id.prodMap (measurable_vectorPast hvb)
  have law : P.map trim = (outputLaw π₀ a).prod (vectorPathLaw hav ι) := by
    rw [show P.map trim = _ from (Measure.map_prod_map _ _ measurable_id (measurable_vectorPast hvb)).symm,
      Measure.map_id]
    exact congrArg (fun ν : Measure (VectorPath a v ι) ↦ (outputLaw π₀ a).prod ν) (vectorPathLaw_prefix hvb hav)
  let observe := fun p : E × VectorPath a v ι ↦
    let z := reverseSolutionPath π₀ hD hm hη hav p
    (z ⟨r,har,hrv⟩, forcingRestriction har le_rfl z)
  have mo : Measurable observe := (measurable_reverseSolutionPath_eval π₀ hD hm hη hav _).prodMk
    ((measurable_forcingRestriction har le_rfl).comp (measurable_reverseSolutionPath π₀ hD hm hη hav))
  calc
    _ = (P.map trim).map observe := by
      rw [Measure.map_map mo mt]
      congr 1
      funext p
      have hp := reverseSolutionPath_past π₀ hD hm hη hav hvb p.1 p.2
      exact Prod.ext (congrArg (fun z : VectorPath a v ι ↦ z ⟨r,har,hrv⟩) hp)
        (congrArg (forcingRestriction har (le_refl v)) hp)
    _ = _ := by rw [law]; exact state_and_suffix π₀ hD hm hη har hrv

end SqrtDiffusion.November
