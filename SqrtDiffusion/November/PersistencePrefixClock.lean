import SqrtDiffusion.November.RebuiltReverseIdentities

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The interval-subtype evaluation law used in the published grid marginal
implies the absolute-clock law at every physical deterministic time. -/
theorem persistence_marginal_clock (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a b : ℝ} (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let path := reverseSolutionPath π₀ hD hm hη hab
    (∀ u : Icc a b,P.map (fun ω => path ω u)=outputLaw π₀ u) →
    ∀ u∈Icc a b,P.map (fun ω => forcingExtension hab (path ω) u)=outputLaw π₀ u := by
  intro P path law u hu
  simpa only [forcingExtension_of_mem hab _ hu] using law ⟨u,hu⟩

/-- Translate the product measure on the same probability coordinate. -/
theorem persistence_prefix_clock_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a t : ℝ) (f : ℝ × Ω → ℝ) :
    (∫ y,f (a+y.1,y.2) ∂(volume.restrict (Ioc 0 t)).prod P)=
      ∫ y,f y ∂(volume.restrict (Ioc a (a+t))).prod P := by
  have pre : (fun r : ℝ => a+r) ⁻¹' Ioc a (a+t)=Ioc 0 t := by
    ext r;change (a<a+r ∧ a+r≤a+t) ↔ 0<r ∧ r≤t
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  have shift := (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
    (s:=Ioc a (a+t)) measurableSet_Ioc
  rw [pre] at shift
  have joint := shift.prod (MeasurePreserving.id P)
  exact joint.integral_comp ((MeasurableEquiv.addLeft a).prodCongr
    (MeasurableEquiv.refl Ω)).measurableEmbedding f

/-- Convert the exact forward and Fisher suppliers, keeping their respective
absolute and elapsed clocks and the physical covarianceEnergy in the latter. -/
theorem persistence_physical_prefix_clock (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D₀ η a b : ℝ} (hD : 0≤D₀)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D₀) (hη : 0≤η) (hab : a≤b)
    (t : Icc a b) (rate q D : ℝ) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let τ := t.val-a
    let Z := fun r p => forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab p) r
    let f := rebuiltPhysicalFields π₀ hD hm hη hab (sqrt (1-1/64))
    let W := f.weight rate q
    let absDrift := fun y : ℝ × (E × VectorPath a b ι) => f.drift rate q (y.1-a) y.2
    let μ := (volume.restrict (uIoc 0 τ)).prod P
    ((∫ p,W τ p*f.potential τ p ∂P)-(∫ p,W 0 p*f.potential 0 p ∂P)=
      ∫ y,absDrift y ∂(volume.restrict (Ioc a t.val)).prod P) →
    ((1-η)^2*(∫ y,W y.1 y.2*covarianceEnergy π₀ (a+y.1) (Z (a+y.1) y.2) ∂μ)/2-
      (3*rate*q*D*(∫ p,W τ p ∂P))/8≤
      (1-η)^2*(∫ y,W y.1 y.2*posteriorFisherInformation π₀ (a+y.1) (Z (a+y.1) y.2) ∂μ)) →
    f.PrefixIdentities P η rate q D τ := by
  intro P τ Z f W absDrift μ forward frozen
  constructor
  · have shift := persistence_prefix_clock_integral P a τ absDrift
    have stop : a+τ=t.val := by dsimp [τ];ring
    simpa only [stop,absDrift,add_sub_cancel_left,Function.uncurry] using shift.trans (stop.symm ▸ forward.symm)
  · have nonneg : 0≤τ := sub_nonneg.mpr t.property.1
    have energy (r : ℝ) (p : E × VectorPath a b ι) :
        (f.speed r p)^2=covarianceEnergy π₀ (a+r) (Z (a+r) p) :=
      sq_sqrt (covarianceEnergy_nonneg π₀ _ _)
    have fish (r : ℝ) (p : E × VectorPath a b ι) : f.fisher r p=posteriorFisherInformation π₀ (a+r) (Z (a+r) p) := rfl
    simpa only [energy,fish,W,μ,uIoc_of_le nonneg] using frozen

end SqrtDiffusion.November
