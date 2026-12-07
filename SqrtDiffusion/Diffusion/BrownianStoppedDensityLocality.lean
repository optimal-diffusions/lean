import SqrtDiffusion.Diffusion.BrownianEndpointItoEventLocality
import SqrtDiffusion.Diffusion.BrownianEndpointTiltedMeasure
import SqrtDiffusion.Probability.StoppedEventSplice

/-! Stopped-event equality of actual bounded Brownian endpoint tilts.
The density identity is proved from Ito locality and literal pathwise energy;
restriction equality uses normalization of the two fields and their progressive
splice. No stopped conditional-density or stopped-law hypothesis is assumed. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open SqrtDiffusion.Probability
open scoped Topology
attribute [local instance] Classical.propDecidable
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K L : ℝ}

omit [MeasurableSpace H] in
/-- The actual pathwise energy is local on any event, pointwise. -/
theorem brownianFieldEnergy_eq_on_event
    (theta psi : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (A : Set (H × VectorPath a b ι))
    (hevent : ∀ omega ∈ A, ∀ t, theta t omega = psi t omega)
    (omega : H × VectorPath a b ι) (homega : omega ∈ A) :
    brownianFieldEnergy (intervalZero theta) omega =
      brownianFieldEnergy (intervalZero psi) omega := by
  unfold brownianFieldEnergy
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by
    by_cases ht : t ∈ Icc a b
    · simp only [intervalZero, dite_eq_left ht, hevent omega homega]
    · simp only [intervalZero, dite_eq_right ht])

/-- Actual endpoint densities agree on every event of pathwise coefficient agreement.
The event itself need not be measurable. Separate bound witnesses are retained. -/
theorem brownianEndpointExponential_eq_on_event (hab : a ≤ b)
    (mu : Measure H) [IsProbabilityMeasure mu]
    (theta psi : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
    (hpsi : IsProgressive (brownianHistoryFiltration hab) psi)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbtheta : ∀ t omega, ‖theta t omega‖ ≤ K)
    (hbpsi : ∀ t omega, ‖psi t omega‖ ≤ L)
    (lambda : ℝ) (A : Set (H × VectorPath a b ι))
    (hevent : ∀ omega ∈ A, ∀ t, theta t omega = psi t omega) :
    ∀ᵐ omega ∂mu.prod (vectorPathLaw hab ι), omega ∈ A →
      brownianEndpointExponential hab mu theta htheta hK hbtheta lambda omega =
        brownianEndpointExponential hab mu psi hpsi hL hbpsi lambda omega := by
  filter_upwards [brownianEndpointIto_eq_on_event hab mu theta psi htheta hpsi
    hK hL hbtheta hbpsi A hevent] with omega hi
  intro homega
  unfold brownianEndpointExponential
  rw [hi homega, brownianFieldEnergy_eq_on_event theta psi A hevent omega homega]

/-- Eventwise exponential pasting, when the global coefficient splice is progressive.
Progressivity will be proved from strict pre-exit agreement in the stopped theorem. -/
theorem brownianEndpointExponential_eventSplice (hab : a ≤ b)
    (mu : Measure H) [IsProbabilityMeasure mu]
    (theta psi : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
    (hpsi : IsProgressive (brownianHistoryFiltration hab) psi)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbtheta : ∀ t omega, ‖theta t omega‖ ≤ K)
    (hbpsi : ∀ t omega, ‖psi t omega‖ ≤ L)
    (lambda : ℝ) (A : Set (H × VectorPath a b ι))
    (hsplice : IsProgressive (brownianHistoryFiltration hab) (eventSplice A theta psi)) :
    brownianEndpointExponential hab mu (eventSplice A theta psi) hsplice
      (hK.trans (le_max_left K L)) (norm_eventSplice_le A theta psi hbtheta hbpsi) lambda
      =ᵐ[mu.prod (vectorPathLaw hab ι)]
      (fun omega => if omega ∈ A then
        brownianEndpointExponential hab mu theta htheta hK hbtheta lambda omega else
        brownianEndpointExponential hab mu psi hpsi hL hbpsi lambda omega) := by
  classical
  have ht := brownianEndpointExponential_eq_on_event hab mu
    (eventSplice A theta psi) theta hsplice htheta
    (hK.trans (le_max_left K L)) hK
    (norm_eventSplice_le A theta psi hbtheta hbpsi) hbtheta lambda A
    (fun omega homega t => by simp [eventSplice, homega])
  have hp := brownianEndpointExponential_eq_on_event hab mu
    (eventSplice A theta psi) psi hsplice hpsi
    (hK.trans (le_max_left K L)) hL
    (norm_eventSplice_le A theta psi hbtheta hbpsi) hbpsi lambda Aᶜ
    (fun omega homega t => by
      have hn : omega ∉ A := homega
      simp only [eventSplice, ite_eq_right hn])
  filter_upwards [ht, hp] with omega htheta' hpsi'
  by_cases homega : omega ∈ A
  · simpa only [ite_eq_left homega] using htheta' homega
  · simpa only [ite_eq_right homega] using hpsi' homega

/-- Bounded progressive tilts with strict pre-exit agreement agree on F_tau.
The stopping time can be infinite, and equality on its exit graph is not assumed. -/
theorem brownianEndpointTiltedMeasure_eq_on_stopped_event (hab : a ≤ b)
    (mu : Measure H) [IsProbabilityMeasure mu]
    (theta psi : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
    (hpsi : IsProgressive (brownianHistoryFiltration hab) psi)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbtheta : ∀ t omega, ‖theta t omega‖ ≤ K)
    (hbpsi : ∀ t omega, ‖psi t omega‖ ≤ L)
    (lambda : ℝ) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau)
    (hbefore : ∀ (t : Icc a b) omega, (t : WithTop (Icc a b)) < tau omega →
      theta t omega = psi t omega)
    (A : Set (H × VectorPath a b ι)) (hA : MeasurableSet[htau.measurableSpace] A) :
    brownianEndpointTiltedMeasure hab mu theta htheta hK hbtheta lambda A =
      brownianEndpointTiltedMeasure hab mu psi hpsi hL hbpsi lambda A := by
  classical
  let P := mu.prod (vectorPathLaw hab ι)
  let chi := eventSplice A theta psi
  have hchi : IsProgressive (brownianHistoryFiltration hab) chi :=
    isProgressive_eventSplice _ tau htau A hA theta psi htheta hpsi hbefore
  have hmax : 0 ≤ max K L := hK.trans (le_max_left K L)
  have hbchi : ∀ t omega, ‖chi t omega‖ ≤ max K L :=
    norm_eventSplice_le A theta psi hbtheta hbpsi
  let Zt := brownianEndpointExponential hab mu theta htheta hK hbtheta lambda
  let Zp := brownianEndpointExponential hab mu psi hpsi hL hbpsi lambda
  let Zc := brownianEndpointExponential hab mu chi hchi hmax hbchi lambda
  have hnt := brownianEndpointExponential_normalization hab mu theta htheta hK hbtheta lambda
  have hnp := brownianEndpointExponential_normalization hab mu psi hpsi hL hbpsi lambda
  have hnc := brownianEndpointExponential_normalization hab mu chi hchi hmax hbchi lambda
  have hAm : MeasurableSet A := htau.measurableSpace_le A hA
  have hpaste : Zc =ᵐ[P] (fun omega => if omega ∈ A then Zt omega else Zp omega) :=
    brownianEndpointExponential_eventSplice hab mu theta psi htheta hpsi
      hK hL hbtheta hbpsi lambda A hchi
  have hpart : ∫ omega in A, Zc omega ∂P = ∫ omega in A, Zt omega ∂P :=
    setIntegral_congr_ae hAm (hpaste.mono fun omega he homega => by
      simpa only [ite_eq_left homega] using he)
  have hcompl : ∫ omega in Aᶜ, Zc omega ∂P = ∫ omega in Aᶜ, Zp omega ∂P :=
    setIntegral_congr_ae hAm.compl (hpaste.mono fun omega he homega => by
      simpa only [ite_eq_right homega] using he)
  have hsumc := integral_add_compl hAm hnc.1
  have hsump := integral_add_compl hAm hnp.1
  have hi : ∫ omega in A, Zt omega ∂P = ∫ omega in A, Zp omega ∂P := by
    change (∫ omega in A, Zc omega ∂P) + (∫ omega in Aᶜ, Zc omega ∂P) = _ at hsumc
    rw [hpart, hcompl, hnc.2.1] at hsumc
    rw [hnp.2.1] at hsump
    exact add_right_cancel (hsumc.trans hsump.symm)
  change P.withDensity (fun omega => ENNReal.ofReal (Zt omega)) A =
    P.withDensity (fun omega => ENNReal.ofReal (Zp omega)) A
  rw [withDensity_apply _ hAm, withDensity_apply _ hAm,
    ← ofReal_integral_eq_lintegral_ofReal hnt.1.integrableOn
      (Eventually.of_forall fun omega => (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hnp.1.integrableOn
      (Eventually.of_forall fun omega => (Real.exp_pos _).le), hi]

end SqrtDiffusion.Diffusion
