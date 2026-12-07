import SqrtDiffusion.Diffusion.FilteredCanonicalEndpoint

/-! A genuine bounded canonical weak equation determines its full law.
The recovered driver is Brownian in the coordinate filtration; neither a
Wiener law nor an endpoint density identity is assumed. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter

variable {ι : Type*} [Fintype ι] {a b K : ℝ}

private theorem endpointTilt_congr {Ω : Type*} [MeasurableSpace Ω] {hab : a≤b}
    {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
    {Q R : Measure Ω} {B C : Ω → VectorPath a b ι}
    (hB : IsFilteredBrownianPath hab F Q B) (hC : IsFilteredBrownianPath hab F R C)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K) (lambda : ℝ)
    (hQR : Q=R) (hBC : B=C) :
    filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda =
      filteredEndpointTiltedMeasure hC Theta hTheta hK hb lambda := by
  subst R
  subst C
  rfl

/-- A bounded progressive canonical drift with an actual recovered Brownian
driver has the existing canonical forward-tilt law. The Unit label is essential:
a driver marginal alone does not determine a nontrivial joint label law. -/
theorem canonical_bounded_weakLaw_eq_endpointTilt
    (hab : a≤b) (Q : Measure (Unit × VectorPath a b ι))
    (Theta : Icc a b → Unit × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K)
    (hB : IsFilteredBrownianPath hab (brownianHistoryFiltration hab) Q
      (fun omega => omega.2-filteredDriftPath (hab := hab) Theta hTheta hK hb omega)) :
    Q = brownianEndpointTiltedMeasure hab (Measure.dirac ()) Theta hTheta hK hb 1 := by
  let C := filteredCompensatedPath (hab := hab)
    (B := fun omega => omega.2-filteredDriftPath (hab := hab) Theta hTheta hK hb omega)
    Theta hTheta hK hb (-1)
  let R := filteredEndpointTiltedMeasure hB Theta hTheta hK hb (-1)
  have hC : IsFilteredBrownianPath hab (brownianHistoryFiltration hab) R C :=
    hB.compensated_under_endpointTilt Theta hTheta hK hb (-1)
  have hpath : C=(Prod.snd : Unit × VectorPath a b ι → VectorPath a b ι) := by
    funext omega
    apply ContinuousMap.ext
    intro t
    change (omega.2 t-filteredDriftPath (hab := hab) Theta hTheta hK hb omega t)-
      (-1 : ℝ) • filteredDriftPath (hab := hab) Theta hTheta hK hb omega t = omega.2 t
    simp only [neg_smul,one_smul,sub_neg_eq_add,sub_add_cancel]
  have hR : R=(Measure.dirac ()).prod (vectorPathLaw hab ι) := by
    have hm := hC.canonicalDriver_measurePreserving.map_eq
    have hid : (fun omega : Unit × VectorPath a b ι => ((),C omega))=id := by
      funext omega
      rw [hpath]
      exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [hid,Measure.map_id] at hm
    exact hm
  have hreverse : filteredEndpointTiltedMeasure hC Theta hTheta hK hb 1=Q := by
    simpa only [neg_neg] using
      filteredEndpointTiltedMeasure_compensated_reverse hB Theta hTheta hK hb (-1)
  calc
    Q = filteredEndpointTiltedMeasure hC Theta hTheta hK hb 1 := hreverse.symm
    _ = filteredEndpointTiltedMeasure (isFilteredBrownianPath_canonical (ι := ι) hab (Measure.dirac ()))
        Theta hTheta hK hb 1 := endpointTilt_congr hC _ Theta hTheta hK hb 1 hR hpath
    _ = _ := filteredEndpointTiltedMeasure_canonical hab (Measure.dirac ()) Theta hTheta hK hb 1

end SqrtDiffusion.Diffusion
